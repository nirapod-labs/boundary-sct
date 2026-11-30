/* Processes that the keep rule of the barrier runs keeps or drops. */
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "rounds.h"
#include "util.h"

static const struct {
	int		 copy;
	const char	*name;
} copies[] = {
	{ CRF,	"dsb sy; isb" },
	{ SB,	"sb" },
	{ ISB,	"isb" },
	{ DSB,	"dsb sy" },
};

#define NCOLS	(sizeof(copies) / sizeof(copies[0]))
#define MAXLIBS	8

enum { KEPT, CLOCK, ESH, BOTH, NODATA, NCOUNTS };

struct run {
	const char	*name;
	struct data	 data;
	struct load	 load;
	const char	*libs[MAXLIBS];
	int		 nlibs;
	int		 count[MAXLIBS][NCOUNTS];
};

static struct run	 *runs;
static int		  nruns, ne;
static struct key	**keys;		/* the targets of all runs, in table order */
static size_t		  nkeys;
static double		 *buf;
static size_t		  bufcap;

static struct key *
find_key(const struct run *run, const struct key *k)
{
	size_t	 i;

	for (i = 0; i < run->data.nkeys; i++)
		if (strcmp(run->data.keys[i].tag, k->tag) == 0 &&
		    strcmp(run->data.keys[i].lib, k->lib) == 0 &&
		    strcmp(run->data.keys[i].target, k->target) == 0)
			return &run->data.keys[i];
	return NULL;
}

static const struct round *
round_of(const struct key *k, int no)
{
	size_t	 i;

	for (i = 0; i < k->nrounds; i++)
		if (k->rounds[i]->no == no)
			return k->rounds[i];
	errx(1, "%s has no round %d", k->target, no);
}

static double *
need(size_t n)
{
	if (n > bufcap) {
		bufcap = n;
		buf = xreallocarray(buf, bufcap, sizeof(*buf));
	}
	return buf;
}

/* Median of copy - base over the given rounds, with *ok 0 if there is none. */
static double
median_cost(struct round *const *rounds, size_t n, int copy, int *ok)
{
	size_t	 i, m = 0, cap = 0;

	for (i = 0; i < n; i++)
		cap += rounds[i]->c[copy].cap;
	need(cap);
	for (i = 0; i < n; i++)
		m += pairs(rounds[i], copy, BASE, -1, buf + m);
	*ok = m > 0;
	return m > 0 ? median(buf, m) : 0;
}

static void
read_runs(int argc, char *argv[])
{
	struct key	*k;
	size_t		 i, j;
	int		 x;

	runs = xcalloc(argc, sizeof(*runs));
	for (nruns = 0; nruns < argc; nruns++) {
		runs[nruns].name = run_name(argv[nruns]);
		read_raw(&runs[nruns].data, argv[nruns], runs[nruns].name);
		read_load(&runs[nruns].load, argv[nruns]);
	}
	for (x = 0; x < nruns; x++)
		for (i = 0; i < runs[x].data.nkeys; i++) {
			k = &runs[x].data.keys[i];
			for (j = 0; j < nkeys; j++)
				if (strcmp(keys[j]->tag, k->tag) == 0 &&
				    strcmp(keys[j]->lib, k->lib) == 0 &&
				    strcmp(keys[j]->target, k->target) == 0)
					break;
			if (j < nkeys)
				continue;
			keys = xreallocarray(keys, nkeys + 1, sizeof(*keys));
			keys[nkeys] = xmalloc(sizeof(**keys));
			*keys[nkeys] = *k;
			keys[nkeys]->seq = nkeys;
			nkeys++;
		}
	sort_keys(keys, nkeys);
}

static int
cmpint(const void *a, const void *b)
{
	int	 x = *(const int *)a, y = *(const int *)b;

	return (x > y) - (x < y);
}

/* One row per process: run, library and round. */
static void
process_row(struct run *run, int li, struct key **lk, size_t nlk, int no)
{
	const struct probe	*p;
	const struct round	*rd;
	struct key		*k;
	double			 e, maxe = -1, ghz[64];
	size_t			 i;
	int			 kept = 1, good = 0, allp = 1, hasp = 0, hase = 0, n = 0;
	int			 clock = 0, eflag;

	p = probe_of(&run->load, no, run->libs[li]);
	for (i = 0; i < nlk; i++) {
		rd = round_of(lk[i], no);
		if ((e = eshare(rd, ne)) >= 0 && e > maxe)
			maxe = e;
		kept &= is_clean(lk[i], rd, &run->load, ne);
	}
	if (p != NULL) {
		good = good_samples(p, ne);
		for (n = 0; n < p->n && n < 64; n++) {
			ghz[n] = p->ghz[n];
			hasp |= p->cpu[n] >= ne;
			hase |= p->cpu[n] < ne;
			allp &= p->cpu[n] >= ne;
		}
		clock = good < 6;
	}
	eflag = maxe > ESHARE;

	if (kept)
		run->count[li][KEPT]++;
	else if (p == NULL || maxe < 0)
		run->count[li][NODATA]++;
	else if (clock && eflag)
		run->count[li][BOTH]++;
	else if (eflag)
		run->count[li][ESH]++;
	else
		run->count[li][CLOCK]++;

	printf("| %s | %s | %d | ", run->name, run->libs[li], no);
	if (p != NULL)
		printf("%.2f | %d | %s%s | ", median(ghz, n), good, hase ? "E" : "", hasp ? "P" : "");
	else
		printf("- | - | - | ");
	if (maxe < 0)
		printf("-");
	else
		printf("%.1f%%", 100 * maxe);
	printf(" | %s | ", kept ? "yes" : "no");
	if (!kept && (p == NULL || maxe < 0))
		printf("no data");
	else if (!kept) {
		if (clock)
			printf("%s", allp ? "clock" : "clock/E probe");
		if (eflag)
			printf("%sE", clock ? ", " : "");
	}
	printf(" |");
	for (i = 0; i < nkeys; i++) {
		k = find_key(run, keys[i]);
		if (k == NULL || strcmp(k->lib, run->libs[li]) != 0) {
			printf("  |");
			continue;
		}
		rd = round_of(k, no);
		need(rd->c[CRF].cap);
		printf(" %+.2f |", median(buf, pairs(rd, CRF, BASE, -1, buf)));
	}
	printf("\n");
}

static void
processes(void)
{
	struct run	*run;
	struct key	*lk[64], *k;
	size_t		 nlk, i, r;
	int		 x, li, *nos;

	printf("## Processes\n\n");
	printf("One line per process (run, library, round). probe: median GHz of the 8"
	    " samples before the process, the number of them on a performance core at"
	    " the gate clock or more, and the cores they ended on. E: largest share,"
	    " over the targets of the process, of batches that ended on an efficiency"
	    " core. crf: median of `dsb sy; isb` - base per target, in ns. Reason, for"
	    " a dropped process: clock (probe below 6 of 8), E (share above the"
	    " limit), or no data.\n\n");
	printf("| run | lib | round | probe GHz | good of 8 | cores | E | kept | reason |");
	for (i = 0; i < nkeys; i++)
		printf(" crf %s |", keys[i]->target);
	printf("\n|---|---|---|---|---|---|---|---|---|");
	for (i = 0; i < nkeys; i++)
		printf("---|");
	printf("\n");

	for (x = 0; x < nruns; x++) {
		run = &runs[x];
		for (i = 0; i < nkeys; i++) {
			if (find_key(run, keys[i]) == NULL)
				continue;
			for (li = 0; li < run->nlibs && strcmp(run->libs[li], keys[i]->lib) != 0; li++)
				;
			if (li == run->nlibs && run->nlibs < MAXLIBS)
				run->libs[run->nlibs++] = keys[i]->lib;
		}
		for (li = 1; li < run->nlibs; li++)
			if (strcmp(run->libs[li], "ctl") == 0) {
				memmove(run->libs + 1, run->libs, li * sizeof(*run->libs));
				run->libs[0] = "ctl";
			}
		for (li = 0; li < run->nlibs; li++) {
			for (nlk = 0, i = 0; i < nkeys && nlk < 64; i++)
				if ((k = find_key(run, keys[i])) != NULL &&
				    strcmp(k->lib, run->libs[li]) == 0)
					lk[nlk++] = k;
			nos = xcalloc(lk[0]->nrounds, sizeof(*nos));
			for (r = 0; r < lk[0]->nrounds; r++)
				nos[r] = lk[0]->rounds[r]->no;
			qsort(nos, lk[0]->nrounds, sizeof(*nos), cmpint);
			for (r = 0; r < lk[0]->nrounds; r++)
				process_row(run, li, lk, nlk, nos[r]);
			free(nos);
		}
	}
}

static void
counts(void)
{
	int	 x, li, c, n, total = 0, kept = 0;

	printf("\n## Counts\n\n");
	printf("| run | lib | processes | kept | dropped: probe only | dropped: E share"
	    " only | dropped: both | no CPU data |\n");
	printf("|---|---|---|---|---|---|---|---|\n");
	for (x = 0; x < nruns; x++)
		for (li = 0; li < runs[x].nlibs; li++) {
			for (n = 0, c = 0; c < NCOUNTS; c++)
				n += runs[x].count[li][c];
			total += n;
			kept += runs[x].count[li][KEPT];
			printf("| %s | %s | %d | %d | %d | %d | %d | %d |\n", runs[x].name,
			    runs[x].libs[li], n, runs[x].count[li][KEPT],
			    runs[x].count[li][CLOCK], runs[x].count[li][ESH],
			    runs[x].count[li][BOTH], runs[x].count[li][NODATA]);
		}
	printf("\nTotal: %d of %d processes kept, counting the process of each library"
	    " in each round.\n", kept, total);
}

static void
costs(void)
{
	static const char *const sets[] = {
		"all runs", "with CPU data", "kept", "dropped (with CPU data)",
	};
	struct round	**set[4];
	struct key	 *k;
	double		  m[NCOLS];
	size_t		  nset[4], i, r, j, n, total;
	int		  x, s, ok[NCOLS], cpu, clean;

	printf("\n## Cost over all processes and over kept ones\n\n");
	printf("Median of the paired differences X - base in ns, over every repetition"
	    " of the processes named, and the share of `dsb sy; isb`. \"with CPU"
	    " data\" leaves out runs without CPU numbers.\n\n");
	printf("| export | set | processes | pairs |");
	for (j = 0; j < NCOLS; j++)
		printf(" %s |", copies[j].name);
	printf(" sb share | isb share |\n|---|---|---|---|");
	for (j = 0; j < NCOLS + 2; j++)
		printf("---|");
	printf("\n");

	for (total = 0, x = 0; x < nruns; x++)
		for (i = 0; i < runs[x].data.nkeys; i++)
			total += runs[x].data.keys[i].nrounds;
	for (s = 0; s < 4; s++)
		set[s] = xcalloc(total, sizeof(**set));

	for (i = 0; i < nkeys; i++) {
		memset(nset, 0, sizeof(nset));
		for (x = 0; x < nruns; x++) {
			if ((k = find_key(&runs[x], keys[i])) == NULL)
				continue;
			for (cpu = 0, r = 0; r < k->nrounds; r++)
				cpu |= eshare(k->rounds[r], 0) >= 0;
			for (r = 0; r < k->nrounds; r++) {
				set[0][nset[0]++] = k->rounds[r];
				if (!cpu)
					continue;
				set[1][nset[1]++] = k->rounds[r];
				clean = is_clean(k, k->rounds[r], &runs[x].load, ne);
				s = clean ? 2 : 3;
				set[s][nset[s]++] = k->rounds[r];
			}
		}
		for (s = 0; s < 4; s++) {
			if (nset[s] == 0)
				continue;
			for (j = 0; j < NCOLS; j++)
				m[j] = median_cost(set[s], nset[s], copies[j].copy, &ok[j]);
			for (n = 0, r = 0; r < nset[s]; r++)
				for (j = 0; j < set[s][r]->c[BASE].cap; j++)
					n += set[s][r]->c[BASE].has[j];
			printf("| %s | %s | %zu | %zu |", keys[i]->target, sets[s], nset[s], n);
			for (j = 0; j < NCOLS; j++) {
				if (ok[j])
					printf(" %+.2f |", m[j]);
				else
					printf(" - |");
			}
			printf(" %.0f%% | %.0f%% |\n", 100 * m[1] / m[0], 100 * m[2] / m[0]);
		}
	}
}

int
main(int argc, char *argv[])
{
	if (argc < 3) {
		fprintf(stderr, "usage: barriers-selection ne raw ...\n");
		return 1;
	}
	ne = atoi(argv[1]);
	read_runs(argc - 2, argv + 2);

	printf("# Barrier runs on the M4: process selection\n\n");
	printf("Keep rule: at least 6 of 8 probe samples on a performance core (CPU %d"
	    " or above) at %g GHz or more, and at most %.0f%% of batches on an"
	    " efficiency core.\n\n", ne, GATE_GHZ, 100 * ESHARE);
	processes();
	counts();
	costs();
	return 0;
}
