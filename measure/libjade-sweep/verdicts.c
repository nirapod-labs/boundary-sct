/* Checker verdicts of the sweep against boundary-check.txt. */
#include <ctype.h>
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "util.h"

struct verdict {
	char	*lib, *variant, *name, *result, *depth, *cap, *reason;
};

static struct verdict	*recs;
static size_t		 nrecs;

static char *
digits(char **s)
{
	char	*p = *s;

	while (isdigit((unsigned char)**s))
		(*s)++;
	return *s > p ? xstrndup(p, *s - p) : NULL;
}

/* "check-boundary: NAME PASS|FAIL (depth D, cap C)[: REASON]", trimmed */
static int
parse(char *line, struct verdict *v)
{
	char	*s, *e;
	size_t	 n;

	for (s = line; isspace((unsigned char)*s); s++)
		;
	for (n = strlen(s); n > 0 && isspace((unsigned char)s[n - 1]); )
		s[--n] = '\0';
	if (strncmp(s, "check-boundary: ", 16) != 0 || (e = strchr(s += 16, ' ')) == NULL)
		return 0;
	v->name = xstrndup(s, e - s);
	s = e + 1;
	if (strncmp(s, "PASS (depth ", 12) != 0 && strncmp(s, "FAIL (depth ", 12) != 0)
		return 0;
	v->result = xstrndup(s, 4);
	s += 12;
	if ((v->depth = digits(&s)) == NULL || strncmp(s, ", cap ", 6) != 0)
		return 0;
	s += 6;
	if ((v->cap = digits(&s)) == NULL || *s++ != ')')
		return 0;
	if (*s == '\0')
		v->reason = NULL;
	else if (strncmp(s, ": ", 2) == 0)
		v->reason = xstrdup(s + 2);
	else
		return 0;
	return 1;
}

static void
read_record(const char *path)
{
	struct verdict	 v;
	char		**lines, lib[16], variant[64];
	size_t		  n, i;
	int		  on = 0;

	lines = readlines(path, &n);
	for (i = 0; i < n; i++) {
		if (sscanf(lines[i], "### %15[a-z0-9] %63[A-Za-z0-9_]:", lib, variant) == 2 &&
		    (strcmp(lib, "mlkem768") == 0 || strcmp(lib, "mldsa65") == 0)) {
			on = 1;
			continue;
		}
		if (strncmp(lines[i], "### ", 4) == 0)
			on = 0;
		if (!on || !parse(lines[i], &v))
			continue;
		v.lib = xstrdup(lib);
		v.variant = xstrdup(variant);
		recs = xreallocarray(recs, nrecs + 1, sizeof(*recs));
		recs[nrecs++] = v;
	}
}

static const struct verdict *
record_of(const struct verdict *v)
{
	const struct verdict	*r = NULL;
	size_t			 i;

	for (i = 0; i < nrecs; i++)
		if (strcmp(recs[i].lib, v->lib) == 0 && strcmp(recs[i].variant, v->variant) == 0 &&
		    strcmp(recs[i].name, v->name) == 0)
			r = &recs[i];
	return r;
}

static int
same_reason(const char *a, const char *b)
{
	return a == NULL ? b == NULL : b != NULL && strcmp(a, b) == 0;
}

int
main(int argc, char *argv[])
{
	static const char *const libs[] = { "mlkem768", "mldsa65" };
	static const char *const variants[] = { "none16", "crf16", "crf8", "cr16" };
	const struct verdict	*r;
	struct verdict		 v;
	char			**lines, path[4096];
	size_t			  n, i, l, k;
	int			  count = 0, bad = 0, same;

	if (argc != 3) {
		fprintf(stderr, "usage: crosscheck-verdicts sweep-out boundary-check.txt\n");
		return 1;
	}
	read_record(argv[2]);
	for (l = 0; l < 2; l++)
		for (k = 0; k < 4; k++) {
			snprintf(path, sizeof(path), "%s/builds/%s.%s.log", argv[1], libs[l], variants[k]);
			lines = readlines(path, &n);
			for (i = 0; i < n; i++) {
				if (!parse(lines[i], &v))
					continue;
				v.lib = (char *)libs[l];
				v.variant = (char *)variants[k];
				r = record_of(&v);
				same = r != NULL && strcmp(r->result, v.result) == 0 &&
				    strcmp(r->depth, v.depth) == 0 && strcmp(r->cap, v.cap) == 0;
				count++;
				bad += !same;
				printf("  %-8s %-6s %-50s sweep %s %s  record ", libs[l], variants[k],
				    v.name, v.result, v.depth);
				if (r != NULL)
					printf("%s %s", r->result, r->depth);
				else
					printf("missing");
				printf("  %s", same ? "same" : "DIFFERENT");
				if (r != NULL && !same_reason(r->reason, v.reason))
					printf("  (reason: sweep %s, record %s)",
					    v.reason ? v.reason : "none", r->reason ? r->reason : "none");
				printf("\n");
			}
		}
	printf("  verdicts %d, differences in verdict, depth or cap %d\n", count, bad);
	return 0;
}
