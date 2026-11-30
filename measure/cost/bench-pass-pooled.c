/* The two published cost runs of each machine, pooled as in Table 4. */
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "rounds.h"
#include "util.h"

static const struct {
	const char	*name, *arch;
} machines[] = {
	{ "AMD Zen 4, x86-64",	"x86_64" },
	{ "Apple M4, ARMv8-A",	"aarch64" },
};

/*
 * Rows of Table 4: compiler, library and target per machine. On the M4 the
 * SHA-2 rows come from the compiler that also clears vector registers
 * (simd), the others from that of patch series 1 and 2 (check).
 */
static const struct {
	const char	*label;
	const char	*tag[2], *lib, *target;
} table4[] = {
	{ "control (depth 2)",	{ "b3b90d417", "check" }, "ctl", "ctl f" },
	{ "seckey_verify",	{ "b3b90d417", "check" }, "secp", "seckey_verify" },
	{ "seckey_tweak_add",	{ "b3b90d417", "check" }, "secp", "seckey_tweak_add" },
	{ "SHA-256",		{ "b3b90d417", "simd" }, "sha2", "sha256 32B" },
	{ "SHA-512",		{ "b3b90d417", "simd" }, "sha2", "sha512 32B" },
	{ "HMAC-SHA-256",	{ "b3b90d417", "simd" }, "sha2", "hmac_sha256 32B" },
};

#define nitems(a)	(sizeof(a) / sizeof((a)[0]))

/* Pooled medians of one compiler, library and target. */
struct cell {
	const struct key *key;
	size_t		  rounds, pairs;
	double		  base, base_lo, base_hi;
	double		  d[NVARIANTS], lo[NVARIANTS], hi[NVARIANTS];
};

struct calls {
	char	*target;
	long	 min, max;
};

struct machine {
	struct data	 data;
	struct cell	*cells;
	struct calls	*calls;
	size_t		 ncalls;
};

static struct machine	 mach[nitems(machines)];

static void
pool(struct cell *c, const struct key *k)
{
	const struct variant	*v;
	double			*all, *one, m;
	size_t			 n, total = 0, r, i, nall;
	int			 x;

	for (r = 0; r < k->nrounds; r++)
		total += k->rounds[r].v[BASE].cap;
	all = xcalloc(total, sizeof(*all));
	one = xcalloc(total, sizeof(*one));
	c->key = k;
	c->rounds = k->nrounds;

	for (nall = 0, r = 0; r < k->nrounds; r++) {
		v = &k->rounds[r].v[BASE];
		for (n = 0, i = 0; i < v->cap; i++)
			if (v->has[i])
				all[nall++] = one[n++] = v->ns[i];
		m = median(one, n);
		if (r == 0 || m < c->base_lo)
			c->base_lo = m;
		if (r == 0 || m > c->base_hi)
			c->base_hi = m;
	}
	c->pairs = nall;
	c->base = median(all, nall);

	for (x = AA; x < NVARIANTS; x++) {
		for (nall = 0, r = 0; r < k->nrounds; r++) {
			if (k->rounds[r].v[x].n != k->rounds[r].v[BASE].n)
				errx(1, "%s %s round %d: %s and base differ in repetitions",
				    k->tag, k->target, k->rounds[r].no, x == AA ? "__aa" :
				    x == CR ? "__cr" : "__crf");
			n = pair_diffs(&k->rounds[r], x, BASE, 0, one);
			memcpy(all + nall, one, n * sizeof(*one));
			nall += n;
			m = median(one, n);
			if (r == 0 || m < c->lo[x])
				c->lo[x] = m;
			if (r == 0 || m > c->hi[x])
				c->hi[x] = m;
		}
		c->d[x] = median(all, nall);
	}
	free(all);
	free(one);
}

static void
read_calls(struct machine *m, const char *dir)
{
	FILE	*fp;
	char	*path, *line = NULL, *colon, *end;
	size_t	 cap = 0, len, i;
	long	 n;

	len = strlen(dir) + 11;
	path = xmalloc(len);
	snprintf(path, len, "%s/calls.txt", dir);
	if ((fp = fopen(path, "r")) == NULL)
		err(1, "%s", path);
	while (getline(&line, &cap, fp) != -1) {
		/* TARGET: N calls per batch, where TARGET may hold ": " */
		line[strcspn(line, "\n")] = '\0';
		for (colon = NULL, end = line; (end = strstr(end + 1, ": ")) != NULL; )
			colon = end;
		if (colon == NULL || colon == line || colon[2] < '0' || colon[2] > '9')
			continue;
		n = strtol(colon + 2, &end, 10);
		if (strcmp(end, " calls per batch") != 0)
			continue;
		*colon = '\0';
		for (i = 0; i < m->ncalls && strcmp(m->calls[i].target, line) != 0; i++)
			;
		if (i == m->ncalls) {
			m->calls = xreallocarray(m->calls, m->ncalls + 1, sizeof(*m->calls));
			m->calls[m->ncalls].target = xstrdup(line);
			m->calls[m->ncalls].min = m->calls[m->ncalls].max = n;
			m->ncalls++;
		}
		if (n < m->calls[i].min)
			m->calls[i].min = n;
		if (n > m->calls[i].max)
			m->calls[i].max = n;
	}
	free(line);
	free(path);
	fclose(fp);
}

static const struct calls *
calls_of(const struct machine *m, const char *target)
{
	size_t	 i;

	for (i = 0; i < m->ncalls; i++)
		if (strcmp(m->calls[i].target, target) == 0)
			return &m->calls[i];
	errx(1, "no calls per batch for %s", target);
}

static const struct cell *
cell_of(const struct machine *m, const char *tag, const char *lib, const char *target)
{
	const struct key	*k;
	size_t			 i;

	for (i = 0; i < m->data.nkeys; i++) {
		k = &m->data.keys[i];
		if (strcmp(k->tag, tag) == 0 && strcmp(k->lib, lib) == 0 &&
		    strcmp(k->kind, "short") == 0 && strcmp(k->target, target) == 0)
			return &m->cells[i];
	}
	errx(1, "no short calls of %s %s %s", tag, lib, target);
}

static void
print_ns(double x)
{
	printf(x < 1000 ? "%.2f" : "%.0f", x);
}

int
main(int argc, char *argv[])
{
	const struct cell	*c;
	const struct calls	*b;
	const struct key	*k;
	char			 dir[4096];
	size_t			 i, j, t, ncrf = 0;
	long			 lo = 0, hi = 0;
	double			 p[NVARIANTS], crf, crf_lo = 0, crf_hi = 0;
	int			 last, any = 0;

	if (argc != 2) {
		fprintf(stderr, "usage: bench-pass-pooled cost\n");
		return 1;
	}
	for (i = 0; i < nitems(machines); i++) {
		snprintf(dir, sizeof(dir), "%s/bench-pass-%s", argv[1], machines[i].arch);
		last = read_rounds(&mach[i].data, dir, 0);
		read_calls(&mach[i], dir);
		snprintf(dir, sizeof(dir), "%s/bench-pass-%s-run2", argv[1], machines[i].arch);
		read_rounds(&mach[i].data, dir, last);
		read_calls(&mach[i], dir);
		mach[i].cells = xcalloc(mach[i].data.nkeys, sizeof(*mach[i].cells));
		for (j = 0; j < mach[i].data.nkeys; j++)
			pool(&mach[i].cells[j], &mach[i].data.keys[j]);
	}

	printf("# Cost, two runs per machine pooled\n\n");
	printf("Written by measure/cost/bench-pass-pooled.c from the raw rounds of\n");
	printf("bench-pass-<arch> and bench-pass-<arch>-run2. Times are ns per call.\n");
	printf("Differences are medians of per-repetition paired differences.\n");

	printf("\n## Table 4 of the paper\n\n");
	for (i = 0; i < nitems(machines); i++) {
		printf("### %s\n\n", machines[i].name);
		printf("| export | compiler | base | A/A | +cr | +crf | round medians of"
		    " +crf | +crf, %% of base |\n");
		printf("|---|---|---|---|---|---|---|---|\n");
		for (j = 0; j < nitems(table4); j++) {
			c = cell_of(&mach[i], table4[j].tag[i], table4[j].lib, table4[j].target);
			printf("| %s | %s | ", table4[j].label, table4[j].tag[i]);
			print_ns(c->base);
			printf(" | %+.2f | %+.2f | %+.2f | %.2f to %.2f | %.1f |\n",
			    c->d[AA], c->d[CR], c->d[CRF], c->lo[CRF], c->hi[CRF],
			    100 * c->d[CRF] / c->base);
			if (c->rounds != 16 || c->pairs != 16016)
				errx(1, "%s %s: %zu rounds and %zu pairs, not 16 and 16016",
				    machines[i].arch, table4[j].label, c->rounds, c->pairs);
		}
		printf("\n16 rounds and 16016 paired repetitions per cell.\n\n");
	}

	printf("## Short calls, every compiler\n\n");
	printf("| machine | compiler | library | target | base | base, round medians |"
	    " A/A | +cr | +crf | round medians of +crf | calls per batch |\n");
	printf("|---|---|---|---|---|---|---|---|---|---|---|\n");
	for (i = 0; i < nitems(machines); i++)
		for (j = 0; j < mach[i].data.nkeys; j++) {
			c = &mach[i].cells[j];
			k = c->key;
			if (strcmp(k->kind, "short") != 0)
				continue;
			b = calls_of(&mach[i], k->target);
			printf("| %s | %s | %s | %s | ", machines[i].arch, k->tag, k->lib, k->target);
			print_ns(c->base);
			printf(" | ");
			print_ns(c->base_lo);
			printf(" to ");
			print_ns(c->base_hi);
			printf(" | %+.2f | %+.2f | %+.2f | %.2f to %.2f | %ld to %ld |\n",
			    c->d[AA], c->d[CR], c->d[CRF], c->lo[CRF], c->hi[CRF],
			    b->min, b->max);
		}
	for (i = 0; i < nitems(machines); i++)
		for (t = 0; t < mach[i].ncalls; t++) {
			for (j = 0; j < mach[i].data.nkeys; j++)
				if (strcmp(mach[i].data.keys[j].kind, "short") == 0 &&
				    strcmp(mach[i].data.keys[j].target, mach[i].calls[t].target) == 0)
					break;
			if (j == mach[i].data.nkeys)
				continue;
			if (!any || mach[i].calls[t].min < lo)
				lo = mach[i].calls[t].min;
			if (!any || mach[i].calls[t].max > hi)
				hi = mach[i].calls[t].max;
			any = 1;
		}
	printf("\nCalls per batch over all short calls: %ld to %ld.\n\n", lo, hi);

	printf("## Whole operations, percent of the pooled base median\n\n");
	printf("| machine | compiler | library | operation | base, ns | A/A, %% |"
	    " +cr, %% | +crf, %% | +crf, ns | round medians of +crf, %% |\n");
	printf("|---|---|---|---|---|---|---|---|---|---|\n");
	for (i = 0; i < nitems(machines); i++)
		for (j = 0; j < mach[i].data.nkeys; j++) {
			c = &mach[i].cells[j];
			k = c->key;
			if (strcmp(k->kind, "long") != 0)
				continue;
			for (t = AA; t < NVARIANTS; t++)
				p[t] = 100 * c->d[t] / c->base;
			crf = p[CRF];
			if (ncrf == 0 || crf < crf_lo)
				crf_lo = crf;
			if (ncrf == 0 || crf > crf_hi)
				crf_hi = crf;
			ncrf++;
			printf("| %s | %s | %s | %s | %.0f | %+.2f | %+.2f | %+.2f | %+.1f |"
			    " %+.2f to %+.2f |\n", machines[i].arch, k->tag, k->lib,
			    k->target, c->base, p[AA], p[CR], p[CRF], c->d[CRF],
			    100 * c->lo[CRF] / c->base, 100 * c->hi[CRF] / c->base);
			if (c->rounds != 16)
				errx(1, "%s %s: %zu rounds, not 16", machines[i].arch,
				    k->target, c->rounds);
		}
	printf("\n%zu combinations of machine, compiler and operation, 16 rounds each."
	    " +crf changes the pooled median by %+.2f%% to %+.2f%%.\n", ncrf, crf_lo, crf_hi);
	return 0;
}
