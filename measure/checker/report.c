/* boundary-check.txt from the record folder of run.sh. */
#include <ctype.h>
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "util.h"

struct run {
	char	*target, *variant, *cmd;
	int	 rc;
};

struct verdict {
	char	*name;
	int	 pass;
	long	 depth;
};

struct count {
	char	*file, *name;
	long	 depth;
	int	 indirect;
};

static const char	*out;
static struct run	*runs;
static size_t		 nruns;
static char		**sums;		/* "digest name" */
static size_t		 nsums;
static struct count	*counts;
static size_t		 ncounts;

static char *
path(const char *a, const char *b, const char *c)
{
	size_t	 n = strlen(out) + strlen(a) + strlen(b) + strlen(c) + 2;
	char	*p = xmalloc(n);

	snprintf(p, n, "%s/%s%s%s", out, a, b, c);
	return p;
}

static void
read_runs(void)
{
	char	**lines, *f[4], *s;
	size_t	  n, i, k;

	lines = readlines(path("boundary-check/runs.tsv", "", ""), &n);
	runs = xcalloc(n, sizeof(*runs));
	for (i = 0; i < n; i++) {
		for (k = 0, s = lines[i]; k < 4 && s != NULL; k++) {
			f[k] = s;
			if ((s = strchr(s, '\t')) != NULL)
				*s++ = '\0';
		}
		if (k != 4 || s != NULL)
			errx(1, "runs.tsv line %zu: not four fields", i + 1);
		runs[nruns++] = (struct run){ f[0], f[1], f[3], atoi(f[2]) };
	}
}

static void
read_sums(void)
{
	char	**lines, digest[128], name[1024];
	size_t	  n, i;

	lines = readlines(path("boundary-check.env", "", ""), &n);
	sums = xcalloc(n, sizeof(*sums));
	for (i = 0; i < n; i++)
		if (sscanf(lines[i], "asm: %127s %1023s", digest, name) == 2) {
			sums[nsums] = xmalloc(strlen(digest) + strlen(name) + 2);
			sprintf(sums[nsums++], "%s %s", digest, name);
		}
}

static const char *
digest_of(const char *name)
{
	size_t	 i, n;

	for (i = 0; i < nsums; i++) {
		n = strcspn(sums[i], " ");
		if (strcmp(sums[i] + n + 1, name) == 0)
			return xstrndup(sums[i], n);
	}
	errx(1, "no asm sha256 for %s", name);
}

/* calldepth output: "# FILE", then "  EXPORT depth D[  INDIRECT]". */
static void
read_counts(const char *file)
{
	char	**lines, name[1024], rest[64], *cur = NULL, *s;
	size_t	  n, i;
	long	  d;
	int	  k;

	lines = readlines(file, &n);
	for (i = 0; i < n; i++) {
		if (strncmp(lines[i], "# ", 2) == 0) {
			for (s = lines[i] + 2; isspace((unsigned char)*s); s++)
				;
			cur = s;
			s += strlen(s);
			while (s > cur && isspace((unsigned char)s[-1]))
				*--s = '\0';
			continue;
		}
		if (cur == NULL || !isspace((unsigned char)lines[i][0]))
			continue;
		rest[0] = '\0';
		k = sscanf(lines[i], " %1023s depth %ld %63s", name, &d, rest);
		if (k < 2 || (k == 3 && strcmp(rest, "INDIRECT") != 0))
			continue;
		counts = xreallocarray(counts, ncounts + 1, sizeof(*counts));
		counts[ncounts++] = (struct count){ cur, xstrdup(name), d, k == 3 };
	}
}

static const struct count *
count_of(const char *file, const char *name)
{
	const struct count	*c = NULL;
	size_t			 i;

	/* The last line counts, and a Mach-O name drops its underscore. */
	for (i = 0; i < ncounts; i++)
		if (strcmp(counts[i].file, file) == 0 && (strcmp(counts[i].name, name) == 0 ||
		    (counts[i].name[0] == '_' && strcmp(counts[i].name + 1, name) == 0)))
			c = &counts[i];
	return c;
}

static char *
seconds(const char *file)
{
	char	**lines, t[64];
	size_t	  n, i;

	lines = readlines(file, &n);
	for (i = 0; i < n; i++)
		if (sscanf(lines[i], "real %63s", t) == 1)
			return xstrdup(t);
	errx(1, "%s: no real time", file);
}

/* "check-boundary: NAME PASS|FAIL (depth D, cap C)", with :: in NAME as __. */
static int
parse_verdict(const char *line, struct verdict *v)
{
	char	 name[1024], result[8], *s;
	long	 cap;

	if (sscanf(line, "check-boundary: %1023s %7s (depth %ld, cap %ld)", name,
	    result, &v->depth, &cap) != 4)
		return 0;
	if (strcmp(result, "PASS") != 0 && strcmp(result, "FAIL") != 0)
		return 0;
	while ((s = strstr(name, "::")) != NULL)
		s[0] = s[1] = '_';
	v->name = xstrdup(name);
	v->pass = result[0] == 'P';
	return 1;
}

static char *
file_of(const char *target, const char *variant, const char *suffix)
{
	size_t	 n = strlen(target) + strlen(variant) + strlen(suffix) + 2;
	char	*f = xmalloc(n);

	snprintf(f, n, "%s.%s%s", target, variant, suffix);
	return f;
}

/* Prints one build and returns its verdicts. */
static struct verdict *
build(const struct run *r, size_t *nv)
{
	struct verdict	*v = NULL, x;
	char		**lines, *secs;
	size_t		  n, i, j, other = 0;
	int		  pass = 0, fail = 0;

	printf("### %s %s: %s\n", r->target, r->variant, r->cmd);
	lines = readlines(path("boundary-check/", file_of(r->target, r->variant, ".log"), ""), &n);
	for (i = 0; i < n; i++)
		if (strncmp(lines[i], "check-boundary:", 15) != 0 && other++ < 20)
			printf("  jasminc: %s\n", lines[i]);
	*nv = 0;
	for (i = 0; i < n; i++) {
		if (strncmp(lines[i], "check-boundary:", 15) != 0)
			continue;
		printf("%s\n", lines[i]);
		if (!parse_verdict(lines[i], &x))
			continue;
		for (j = 0; j < *nv && strcmp(v[j].name, x.name) != 0; j++)
			;
		if (j == *nv)
			v = xreallocarray(v, ++*nv, sizeof(*v));
		v[j] = x;
	}
	for (i = 0; i < *nv; i++) {
		pass += v[i].pass;
		fail += !v[i].pass;
	}
	secs = seconds(path("boundary-check/", file_of(r->target, r->variant, ".time"), ""));
	printf("  exit %d, %s s, PASS %d, FAIL %d", r->rc, secs, pass, fail);
	if (strcmp(r->variant, "crf16") != 0)
		printf(", assembly %s crf16",
		    strcmp(digest_of(file_of(r->target, r->variant, ".s")),
		    digest_of(file_of(r->target, "crf16", ".s"))) == 0 ?
		    "identical to" : "DIFFERS from");
	printf("\nSUMMARY\t%s\t%s\t%d\t%d\t%d\t%s\n", r->target, r->variant,
	    r->rc, pass, fail, secs);
	return v;
}

/* Prints the depth cross-check of one target and returns its mismatches. */
static int
depth(const char *target, const struct verdict *v, size_t nv)
{
	const struct count	*c;
	char			*file;
	size_t			 i;
	int			 bad = 0, same;

	printf("### depth cross-check %s (calldepth on the crf16 assembly)\n", target);
	file = file_of(target, "crf16", ".s");
	for (i = 0; i < nv; i++) {
		if ((c = count_of(file, v[i].name)) == NULL) {
			printf("  %-60s checker %ld  calldepth: missing\n", v[i].name, v[i].depth);
			bad++;
			continue;
		}
		same = c->depth == v[i].depth && !c->indirect;
		bad += !same;
		printf("  %-60s checker %ld  calldepth %ld%s  %s\n", v[i].name, v[i].depth,
		    c->depth, c->indirect ? "  INDIRECT" : "", same ? "same" : "DIFFERENT");
	}
	printf("  exports %zu, depth mismatches %d\n", nv, bad);
	return bad;
}

static int
is_control(const char *target)
{
	return strncmp(target, "control-", 8) == 0;
}

int
main(int argc, char *argv[])
{
	static const char *const arches[] = { "x86_64", "aarch64", NULL };
	struct verdict	 *v, *crf16;
	const char	**targets, **variants;
	size_t		  ntargets = 0, nvariants = 0, nv, ncrf16, i, j, k;
	long		  worst = 0;
	int		  a, mismatches = 0, pass, fail;
	int		(*total)[3][2];

	if (argc != 2) {
		fprintf(stderr, "usage: checker-report out\n");
		return 1;
	}
	out = argv[1];
	read_runs();
	read_sums();
	read_counts(path("calldepth.txt", "", ""));
	read_counts(path("boundary-check/calldepth-control.txt", "", ""));

	targets = xcalloc(nruns, sizeof(*targets));
	variants = xcalloc(nruns, sizeof(*variants));
	total = xcalloc(nruns, sizeof(*total));
	for (i = 0; i < nruns; i++) {
		for (j = 0; j < ntargets && strcmp(targets[j], runs[i].target) != 0; j++)
			;
		if (j == ntargets)
			targets[ntargets++] = runs[i].target;
	}
	for (i = 0; i < ntargets; i++) {
		crf16 = NULL;
		ncrf16 = 0;
		for (j = 0; j < nruns; j++) {
			if (strcmp(runs[j].target, targets[i]) != 0)
				continue;
			v = build(&runs[j], &nv);
			if (strcmp(runs[j].variant, "crf16") == 0) {
				crf16 = v;
				ncrf16 = nv;
			}
			for (k = 0; k < nvariants && strcmp(variants[k], runs[j].variant) != 0; k++)
				;
			if (k == nvariants)
				variants[nvariants++] = runs[j].variant;
			if (is_control(targets[i]))
				continue;
			a = strstr(targets[i], "aarch64") != NULL;
			for (nv--; nv != (size_t)-1; nv--)
				total[k][a][!v[nv].pass]++;
		}
		k = depth(targets[i], crf16, ncrf16);
		if (!is_control(targets[i])) {
			mismatches += k;
			for (j = 0; j < ncrf16; j++)
				if (crf16[j].depth > worst)
					worst = crf16[j].depth;
		}
		printf("\n");
	}

	printf("### totals over the library targets, controls excluded\n");
	for (k = 0; k < nvariants; k++) {
		printf("  %-7s ", variants[k]);
		for (a = 0; a < 3; a++) {
			pass = a < 2 ? total[k][a][0] : total[k][0][0] + total[k][1][0];
			fail = a < 2 ? total[k][a][1] : total[k][0][1] + total[k][1][1];
			printf("%s%s PASS %d FAIL %d", a ? "; " : "",
			    arches[a] != NULL ? arches[a] : "all", pass, fail);
		}
		printf("\n");
	}
	printf("  max depth %ld; depth mismatches %d\n", worst, mismatches);
	return 0;
}
