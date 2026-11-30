/* Timing tables of the raw rounds of bench-pass. */
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "rounds.h"
#include "util.h"

static const struct {
	int		 a, b;
	const char	*name;
} pairs[] = {
	{ AA,	BASE,	"A/A - base" },
	{ CR,	BASE,	"cr - base" },
	{ CRF,	BASE,	"crf - base" },
	{ CRF,	CR,	"crf - cr" },
};

#define NPAIRS	(sizeof(pairs) / sizeof(pairs[0]))

static struct data	 data;
static double		*buf, *buf2;

/* p-th percentile of sorted v, interpolated linearly as numpy does. */
static double
percentile(const double *v, size_t n, int p)
{
	double	 k = (double)((n - 1) * p) / 100;
	size_t	 i = k;

	return i + 1 >= n ? v[i] : v[i] + (v[i + 1] - v[i]) * (k - i);
}

/* Paired differences a - b of all rounds of key k, sorted. */
static size_t
all_diffs(const struct key *k, int a, int b, int col)
{
	size_t	 n = 0, r;

	for (r = 0; r < k->nrounds; r++)
		n += pair_diffs(&k->rounds[r], a, b, col, buf + n);
	qsort(buf, n, sizeof(*buf), cmpdouble);
	return n;
}

static void
print_value(double x, int col)
{
	if (x >= 1000)
		printf("%.0f", x);
	else
		printf(col ? "%.1f" : "%.2f", x);
}

static void
table(const char *unit, int col)
{
	const struct key	*k = NULL;
	const struct variant	*v;
	const char		*name;
	double			 bm, m, lo = 0, hi = 0;
	size_t			 i, n, r, j, reps = 0;
	int			 kind;

	for (kind = 0; kind < 2; kind++) {
		name = kind ? "long" : "short";
		for (i = 0; i < data.nkeys && strcmp(data.keys[i].kind, name) != 0; i++)
			;
		if (i == data.nkeys)
			continue;
		printf("\n### %s (%s)\n\n", kind ? "Whole operations" : "Short calls", unit);
		printf("| compiler | library | target | base [p10..p90] | ");
		for (j = 0; j < NPAIRS; j++)
			printf("%s | ", pairs[j].name);
		printf("crf - base, per-round medians [min..max] |\n|---|---|---|---|");
		for (j = 0; j <= NPAIRS; j++)
			printf("---|");
		printf("\n");

		for (; i < data.nkeys; i++) {
			k = &data.keys[i];
			if (strcmp(k->kind, name) != 0)
				continue;
			for (n = 0, r = 0; r < k->nrounds; r++) {
				v = &k->rounds[r].v[BASE];
				for (j = 0; j < v->cap; j++)
					if (v->has[j])
						buf[n++] = col ? v->ticks[j] : v->ns[j];
			}
			reps = n;
			bm = median(buf, n);
			printf("| %s | %s | %s | ", k->tag, k->lib, k->target);
			print_value(bm, col);
			printf(" [");
			print_value(percentile(buf, n, 10), col);
			printf("..");
			print_value(percentile(buf, n, 90), col);
			printf("]");
			for (j = 0; j < NPAIRS; j++) {
				n = all_diffs(k, pairs[j].a, pairs[j].b, col);
				m = median(buf, n);
				printf(" | %+.2f [%+.2f..%+.2f] (%+.2f%%)", m,
				    percentile(buf, n, 10), percentile(buf, n, 90),
				    100 * m / bm);
			}
			for (r = 0; r < k->nrounds; r++) {
				n = pair_diffs(&k->rounds[r], CRF, BASE, col, buf2);
				m = median(buf2, n);
				if (r == 0 || m < lo)
					lo = m;
				if (r == 0 || m > hi)
					hi = m;
			}
			printf(" | [%+.2f..%+.2f] |\n", lo, hi);
		}
		/* The counts of the last target, as in the recorded tables. */
		printf("\n%zu rounds; %zu paired repetitions per target in all.\n",
		    k->nrounds, reps);
	}
}

int
main(int argc, char *argv[])
{
	const struct variant	*v;
	size_t			 i, r, j, max = 0, n;
	int			 ticks = 0, x;

	if (argc != 2) {
		fprintf(stderr, "usage: bench-pass-summarize raw\n");
		return 1;
	}
	read_rounds(&data, argv[1], 0);
	for (i = 0; i < data.nkeys; i++) {
		for (n = 0, r = 0; r < data.keys[i].nrounds; r++) {
			v = data.keys[i].rounds[r].v;
			for (x = 0; x < NVARIANTS; x++) {
				n += v[x].cap;
				for (j = 0; j < v[x].cap; j++)
					ticks |= v[x].has[j] && v[x].ticks[j] != 0;
			}
		}
		if (n > max)
			max = n;
	}
	buf = xcalloc(max, sizeof(*buf));
	buf2 = xcalloc(max, sizeof(*buf2));

	printf("## Per call, ns\n\n");
	printf("Differences are per-repetition paired differences: median"
	    " [p10..p90] (median as %% of the base median).\n");
	table("ns", 0);
	if (ticks) {
		printf("\n## Per call, TSC ticks (reference clock, not core cycles)\n\n");
		table("TSC ticks", 1);
	}
	return 0;
}
