/* Tables of the exit-barrier runs. */
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "rounds.h"
#include "util.h"

#define SLOW	1.25	/* a round's base median above SLOW times the median of all */

static const char *const labels[NCOPIES] = {
	[AA] = "A/A control (no clearing, second copy)",
	[CR] = "(0) no barrier (`-clear-regs`)",
	[CRF] = "(1) `dsb sy; isb` (as built)",
	[SB] = "(2) `sb`",
	[NSH] = "(3) `dsb nsh; isb`",
	[ISH] = "(4) `dsb ish; isb`",
	[ISB] = "(5) `isb`",
	[DSB] = "(6) `dsb sy`",
};

static double	*buf, *meds;

static double
percentile(const double *v, size_t n, int p)
{
	double	 k = (double)((n - 1) * p) / 100;
	size_t	 i = k;

	return i + 1 >= n ? v[i] : v[i] + (v[i + 1] - v[i]) * (k - i);
}

/* Paired differences a - b over all rounds of k, sorted. */
static size_t
all_pairs(const struct key *k, int a, int b, int ne)
{
	size_t	 r, n = 0;

	for (r = 0; r < k->nrounds; r++)
		n += pairs(k->rounds[r], a, b, ne, buf + n);
	qsort(buf, n, sizeof(*buf), cmpdouble);
	return n;
}

static double
median_pairs(const struct key *k, int a, int b, int ne)
{
	return median(buf, all_pairs(k, a, b, ne));
}

static int
cmpround(const struct round *a, const struct round *b)
{
	int	 d;

	if ((d = strcmp(a->run, b->run)) != 0)
		return d;
	return (a->no > b->no) - (a->no < b->no);
}

/* Prints the table of key k, or returns 0 if it has no data to print. */
static int
table(const struct key *k, int ne)
{
	const struct round	*first;
	const struct copy	*c;
	double			 bm, crf, m, lo, hi, b10, b90;
	size_t			 r, i, n, nm, np;
	int			 x;

	if (k->nrounds == 0)
		return 0;
	for (n = 0, r = 0; r < k->nrounds; r++) {
		c = &k->rounds[r]->c[BASE];
		for (i = 0; i < c->cap; i++)
			if (c->has[i] && (ne < 0 || c->cpu[i] >= ne))
				buf[n++] = c->ns[i];
	}
	if (n == 0)
		return 0;
	bm = median(buf, n);
	b10 = percentile(buf, n, 10);
	b90 = percentile(buf, n, 90);
	if ((n = all_pairs(k, CRF, BASE, ne)) == 0)
		return 0;
	crf = median(buf, n);

	printf("Base (no clearing): %.2f ns [%.2f..%.2f].\n\n", bm, b10, b90);
	printf("| copy | X - base, median | [p10..p90] | %% of base | per-round"
	    " medians [min..max] | X - cr | X - crf | X / crf | pairs |\n");
	printf("|---|---|---|---|---|---|---|---|---|\n");
	for (first = k->rounds[0], r = 1; r < k->nrounds; r++)
		if (cmpround(k->rounds[r], first) < 0)
			first = k->rounds[r];
	for (x = AA; x < NCOPIES; x++) {
		if (first->c[x].cap == 0)
			continue;
		for (nm = 0, r = 0; r < k->nrounds; r++)
			if ((n = pairs(k->rounds[r], x, BASE, ne, buf)) > 0)
				meds[nm++] = median(buf, n);
		for (lo = hi = meds[0], i = 1; i < nm; i++) {
			lo = meds[i] < lo ? meds[i] : lo;
			hi = meds[i] > hi ? meds[i] : hi;
		}
		np = n = all_pairs(k, x, BASE, ne);
		m = median(buf, n);
		printf("| %s | %+.2f | [%+.2f..%+.2f] | %+.1f%% | [%+.2f..%+.2f] | ",
		    labels[x], m, percentile(buf, n, 10), percentile(buf, n, 90),
		    100 * m / bm, lo, hi);
		if (x == AA || x == CR)
			printf("-");
		else
			printf("%+.2f", median_pairs(k, x, CR, ne));
		if (x == AA || x == CRF)
			printf(" | -");
		else
			printf(" | %+.2f", median_pairs(k, x, CRF, ne));
		if (x == AA)
			printf(" | -");
		else
			printf(" | %.0f%%", 100 * m / crf);
		printf(" | %zu |\n", np);
	}
	return 1;
}

static size_t
base_reps(const struct key *k)
{
	size_t	 r, i, n = 0;

	for (r = 0; r < k->nrounds; r++)
		for (i = 0; i < k->rounds[r]->c[BASE].cap; i++)
			n += k->rounds[r]->c[BASE].has[i];
	return n;
}

/* Key k with only its clean rounds. */
static struct key
clean_key(const struct key *k, const struct load *ld, int ne)
{
	struct key	 c = *k;
	size_t		 r;

	c.rounds = xcalloc(k->nrounds, sizeof(*c.rounds));
	for (c.nrounds = 0, r = 0; r < k->nrounds; r++)
		if (is_clean(k, k->rounds[r], ld, ne))
			c.rounds[c.nrounds++] = k->rounds[r];
	return c;
}

static int
cmpno(const void *a, const void *b)
{
	int	 x = (*(struct round *const *)a)->no, y = (*(struct round *const *)b)->no;

	return (x > y) - (x < y);
}

static void
pool(int ne, int nruns, char **runs)
{
	struct data	*data;
	struct load	*ld;
	struct key	*keys = NULL, **order, *k, c;
	size_t		 nkeys = 0, i, j, r;
	int		 run;

	data = xcalloc(nruns, sizeof(*data));
	ld = xcalloc(nruns, sizeof(*ld));
	for (run = 0; run < nruns; run++) {
		read_raw(&data[run], runs[run], run_name(runs[run]));
		read_load(&ld[run], runs[run]);
		for (i = 0; i < data[run].nkeys; i++) {
			c = clean_key(&data[run].keys[i], &ld[run], ne);
			if (c.nrounds == 0)
				continue;
			qsort(c.rounds, c.nrounds, sizeof(*c.rounds), cmpno);
			for (j = 0; j < nkeys; j++)
				if (strcmp(keys[j].tag, c.tag) == 0 && strcmp(keys[j].lib, c.lib) == 0 &&
				    strcmp(keys[j].target, c.target) == 0)
					break;
			if (j == nkeys) {
				keys = xreallocarray(keys, nkeys + 1, sizeof(*keys));
				keys[nkeys] = c;
				keys[nkeys].rounds = NULL;
				keys[nkeys].nrounds = 0;
				keys[nkeys].seq = nkeys;
				nkeys++;
			}
			k = &keys[j];
			k->rounds = xreallocarray(k->rounds, k->nrounds + c.nrounds, sizeof(*k->rounds));
			for (r = 0; r < c.nrounds; r++)
				k->rounds[k->nrounds++] = c.rounds[r];
		}
	}
	order = xcalloc(nkeys, sizeof(*order));
	for (i = 0; i < nkeys; i++)
		order[i] = &keys[i];
	sort_keys(order, nkeys);
	buf = xcalloc(max_reps(order, nkeys), sizeof(*buf));
	meds = xcalloc(max_reps(order, nkeys), sizeof(*meds));

	printf("## Per call, ns, clean processes of all runs\n\nRuns: ");
	for (run = 0; run < nruns; run++)
		printf("%s%s", run ? ", " : "", run_name(runs[run]));
	printf(". A process (one library, one round) is clean if clockprobe right"
	    " before it had at least 6 of 8 samples on a performance core at %g GHz"
	    " or more, and at most %.0f%% of its batches ended on an efficiency core."
	    " Paired differences per repetition: median [p10..p90] (median as %% of"
	    " the base median); per-process medians [min..max]; `X - cr` the barrier"
	    " alone, `X - crf` the change against `dsb sy; isb`, `X / crf` the ratio"
	    " of medians.\n", GATE_GHZ, 100 * ESHARE);
	for (i = 0; i < nkeys; i++) {
		k = order[i];
		printf("\n### %s (%s, jasminc-%s): %zu clean processes\n\n", k->target,
		    k->lib, k->tag, k->nrounds);
		if (!table(k, -1))
			printf("No data.\n");
		printf("\nProcesses: ");
		for (r = 0; r < k->nrounds; r++)
			printf("%s%s r%d", r ? ", " : "", k->rounds[r]->run, k->rounds[r]->no);
		printf(".\n");
	}
}

static void
rounds_table(struct key **keys, size_t nkeys, const struct load *ld, int orders, int ne)
{
	const struct info	*in;
	const struct probe	*p;
	const struct round	*rd;
	char			**libs = NULL, **flagged = NULL, *s;
	double			*kmed, bmr, e, ghz[64];
	size_t			 nlibs = 0, nflagged = 0, i, j, r, n;
	int			*nos = NULL, nnos = 0, no, slow, eflag, hasp, hase;
	int			 x;

	/* secp first */
	for (i = 0; i < nkeys; i++) {
		for (j = 0; j < nlibs && strcmp(libs[j], keys[i]->lib) != 0; j++)
			;
		if (j == nlibs) {
			libs = xreallocarray(libs, nlibs + 1, sizeof(*libs));
			libs[nlibs++] = keys[i]->lib;
		}
	}
	qsort(libs, nlibs, sizeof(*libs), cmpstr);
	for (i = 0; i < nlibs; i++)
		if (strcmp(libs[i], "secp") == 0) {
			s = libs[i];
			memmove(libs + 1, libs, i * sizeof(*libs));
			libs[0] = s;
		}

	printf("\n## Rounds\n\n");
	printf("Per round: 1-minute load average and power at its start; per process,"
	    " clockprobe's median GHz over 8 samples and the cores they ended on (E"
	    " below CPU %d, P from it), and the wait for the clock gate if the run had"
	    " one; per target: base median (ns), share of all batches that ended on an"
	    " efficiency core, and medians of A/A - base and crf - base. Flags: SLOW,"
	    " base median above %g x the median of all rounds' base medians; E, more"
	    " than %.0f%% of batches on efficiency cores.\n\n", ne, SLOW, 100 * ESHARE);
	printf("| round | order | load | power");
	for (i = 0; i < nlibs; i++)
		printf(" | probe %s", libs[i]);
	for (i = 0; i < nkeys; i++)
		printf(" | %s: base, E, A/A, crf", keys[i]->target);
	printf(" |\n|---|---|---|---|");
	for (i = 0; i < nlibs + nkeys; i++)
		printf("---|");
	printf("\n");

	kmed = xcalloc(nkeys, sizeof(*kmed));
	for (i = 0; i < nkeys; i++) {
		for (r = 0; r < keys[i]->nrounds; r++) {
			n = 0;
			rd = keys[i]->rounds[r];
			for (j = 0; j < rd->c[BASE].cap; j++)
				if (rd->c[BASE].has[j])
					buf[n++] = rd->c[BASE].ns[j];
			meds[r] = median(buf, n);
		}
		kmed[i] = median(meds, keys[i]->nrounds);
		for (r = 0; r < keys[i]->nrounds; r++) {
			for (x = 0; x < nnos && nos[x] != keys[i]->rounds[r]->no; x++)
				;
			if (x == nnos) {
				nos = xreallocarray(nos, nnos + 1, sizeof(*nos));
				nos[nnos++] = keys[i]->rounds[r]->no;
			}
		}
	}
	for (x = 1; x < nnos; x++)
		for (j = x; j > 0 && nos[j - 1] > nos[j]; j--) {
			no = nos[j];
			nos[j] = nos[j - 1];
			nos[j - 1] = no;
		}

	for (x = 0; x < nnos; x++) {
		no = nos[x];
		in = info_of(ld, no);
		printf("| %d | %d | %s | %s", no, (no - 1) % orders,
		    in != NULL && in->load != NULL ? in->load : "-",
		    in != NULL && in->power != NULL && *in->power != '\0' ? in->power : "-");
		for (i = 0; i < nlibs; i++) {
			if ((p = probe_of(ld, no, libs[i])) == NULL) {
				printf(" | -");
				continue;
			}
			for (hasp = hase = 0, j = 0; j < (size_t)p->n && j < 64; j++) {
				ghz[j] = p->ghz[j];
				hasp |= p->cpu[j] >= ne;
				hase |= p->cpu[j] < ne;
			}
			printf(" | %.2f %s%s", median(ghz, j), hase ? "E" : "", hasp ? "P" : "");
			if (p->gate != NULL)
				printf(", %s", p->gate);
		}
		for (i = 0; i < nkeys; i++) {
			for (rd = NULL, r = 0; r < keys[i]->nrounds; r++)
				if (keys[i]->rounds[r]->no == no)
					rd = keys[i]->rounds[r];
			if (rd == NULL) {
				printf(" | -");
				continue;
			}
			for (n = 0, j = 0; j < rd->c[BASE].cap; j++)
				if (rd->c[BASE].has[j])
					buf[n++] = rd->c[BASE].ns[j];
			bmr = median(buf, n);
			e = eshare(rd, ne);
			slow = bmr > SLOW * kmed[i];
			eflag = e >= 0 && e > ESHARE;
			printf(" | %.2f, ", bmr);
			if (e < 0)
				printf("-");
			else
				printf("%.1f%%", 100 * e);
			printf(", %+.2f", median(buf, pairs(rd, AA, BASE, -1, buf)));
			printf(", %+.2f", median(buf, pairs(rd, CRF, BASE, -1, buf)));
			if (slow || eflag) {
				printf(" %s%s%s", slow ? "SLOW" : "", slow && eflag ? " " : "",
				    eflag ? "E" : "");
				flagged = xreallocarray(flagged, nflagged + 1, sizeof(*flagged));
				n = strlen(keys[i]->target) + 32;
				flagged[nflagged] = xmalloc(n);
				snprintf(flagged[nflagged++], n, "round %d %s (%s%s%s)", no,
				    keys[i]->target, slow ? "SLOW" : "",
				    slow && eflag ? " " : "", eflag ? "E" : "");
			}
		}
		printf(" |\n");
	}
	printf("\nFlagged: ");
	for (i = 0; i < nflagged; i++)
		printf("%s%s", i ? "; " : "", flagged[i]);
	printf("%s.\n", nflagged ? "" : "none");
}

static void
usage(void)
{
	fprintf(stderr, "usage: barriers-summarize raw orders ne\n"
	    "       barriers-summarize -p ne raw ...\n");
	exit(1);
}

int
main(int argc, char *argv[])
{
	struct data	 data = { 0 };
	struct load	 ld = { 0 };
	struct key	**keys, c;
	size_t		 i, r, j;
	int		 ch, pflag = 0, orders, ne, has_cpu = 0, x;

	while ((ch = getopt(argc, argv, "p")) != -1)
		switch (ch) {
		case 'p':
			pflag = 1;
			break;
		default:
			usage();
		}
	argc -= optind;
	argv += optind;
	if (pflag) {
		if (argc < 2)
			usage();
		pool(atoi(argv[0]), argc - 1, argv + 1);
		return 0;
	}
	if (argc != 3)
		usage();
	orders = atoi(argv[1]);
	ne = atoi(argv[2]);
	read_raw(&data, argv[0], run_name(argv[0]));
	read_load(&ld, argv[0]);
	keys = xcalloc(data.nkeys, sizeof(*keys));
	for (i = 0; i < data.nkeys; i++)
		keys[i] = &data.keys[i];
	sort_keys(keys, data.nkeys);
	buf = xcalloc(max_reps(keys, data.nkeys), sizeof(*buf));
	meds = xcalloc(max_reps(keys, data.nkeys), sizeof(*meds));
	for (i = 0; i < data.nkeys; i++)
		for (r = 0; r < keys[i]->nrounds; r++)
			for (x = 0; x < NCOPIES; x++)
				for (j = 0; j < keys[i]->rounds[r]->c[x].cap; j++)
					has_cpu |= keys[i]->rounds[r]->c[x].has[j] &&
					    keys[i]->rounds[r]->c[x].cpu[j] >= 0;

	printf("## Per call, ns, all batches\n\n");
	printf("Paired differences per repetition: median [p10..p90] (median as %% of"
	    " the base median); per-round medians [min..max]. `X - cr` is the barrier"
	    " alone (clearing excluded), `X - crf` the change against `dsb sy; isb`,"
	    " `X / crf` the median of X - base over that of crf - base.\n");
	for (i = 0; i < data.nkeys; i++) {
		printf("\n### %s (%s, jasminc-%s): %zu rounds, %zu repetitions\n\n",
		    keys[i]->target, keys[i]->lib, keys[i]->tag, keys[i]->nrounds,
		    base_reps(keys[i]));
		table(keys[i], -1);
	}
	if (has_cpu) {
		printf("\n## Per call, ns, performance cores only\n\n");
		printf("Only pairs whose two batches both ended on CPU %d or above"
		    " (performance cluster).\n", ne);
		for (i = 0; i < data.nkeys; i++) {
			printf("\n### %s (%s, jasminc-%s)\n\n", keys[i]->target,
			    keys[i]->lib, keys[i]->tag);
			if (!table(keys[i], ne))
				printf("No batch on a performance core.\n");
		}
		printf("\n## Per call, ns, clean processes only\n\n");
		printf("Only rounds whose process for this target was clean: clockprobe"
		    " right before it had at least 6 of 8 samples on a performance core"
		    " at %g GHz or more, and at most %.0f%% of its batches ended on an"
		    " efficiency core. All pairs of those rounds count.\n", GATE_GHZ,
		    100 * ESHARE);
		for (i = 0; i < data.nkeys; i++) {
			c = clean_key(keys[i], &ld, ne);
			qsort(c.rounds, c.nrounds, sizeof(*c.rounds), cmpno);
			printf("\n### %s (%s, jasminc-%s): %zu clean rounds (", c.target,
			    c.lib, c.tag, c.nrounds);
			for (r = 0; r < c.nrounds; r++)
				printf("%s%d", r ? ", " : "", c.rounds[r]->no);
			printf("%s)\n\n", c.nrounds ? "" : "none");
			if (!table(&c, -1))
				printf("No clean round.\n");
			free(c.rounds);
		}
	}
	rounds_table(keys, data.nkeys, &ld, orders, ne);
	return 0;
}
