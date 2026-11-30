/* Longest chain of nested direct calls below each export. */
#include <ctype.h>
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "util.h"

#define CYCLE	(-1)

struct label {
	char	 *name;
	char	**calls;
	size_t	  ncalls;
	int	  indirect;
	int	  start;     	/* an export or a call target */
	long	  func;		/* index of the function it belongs to */
};

struct func {
	struct label	*head;
	char		**calls;
	size_t		  ncalls;
	int		  visiting, done;
	long		  depth;
};

static struct label	*labels;
static size_t		 nlabels;
static struct func	*funcs;
static size_t		 nfuncs;

static long
find_label(const char *name)
{
	size_t	 i;

	for (i = 0; i < nlabels; i++)
		if (strcmp(labels[i].name, name) == 0)
			return i;
	return -1;
}

static void
add_call(char ***calls, size_t *n, const char *name)
{
	size_t	 i;

	for (i = 0; i < *n; i++)
		if (strcmp((*calls)[i], name) == 0)
			return;
	*calls = xreallocarray(*calls, *n + 1, sizeof(**calls));
	(*calls)[(*n)++] = xstrdup(name);
}

/*
 * Target of a direct call, `call L`, `callq L` or `bl L`, or NULL. Sets
 * *indirect for `call *...` and `blr`.
 */
static char *
call(const char *line, int *indirect)
{
	const char	*s, *e, *name_end;
	int		 x86 = 1;

	*indirect = 0;
	if (!isspace((unsigned char)*line))
		return NULL;
	for (s = line; isspace((unsigned char)*s); s++)
		;
	if (strncmp(s, "blr", 3) == 0 && isspace((unsigned char)s[3])) {
		*indirect = 1;
		return NULL;
	}
	if (strncmp(s, "callq", 5) == 0)
		s += 5;
	else if (strncmp(s, "call", 4) == 0)
		s += 4;
	else if (strncmp(s, "bl", 2) == 0) {
		s += 2;
		x86 = 0;
	} else
		return NULL;
	if (!isspace((unsigned char)*s))
		return NULL;
	while (isspace((unsigned char)*s))
		s++;
	if (x86 && *s == '*') {
		*indirect = 1;
		return NULL;
	}
	if (!symchar((unsigned char)*s) || isdigit((unsigned char)*s))
		return NULL;
	for (e = s; symchar((unsigned char)*e); e++)
		;
	name_end = e;
	while (isspace((unsigned char)*e))
		e++;
	return *e == '\0' ? xstrndup(s, name_end - s) : NULL;
}

static long
depth(struct func *f)
{
	long	 d, max = 0, l;
	size_t	 i;

	if (f->done)
		return f->depth;
	if (f->visiting)
		return CYCLE;
	f->visiting = 1;
	for (i = 0; i < f->ncalls; i++) {
		l = find_label(f->calls[i]);
		d = l < 0 ? 1 : depth(&funcs[labels[l].func]);
		if (d == CYCLE)
			break;
		if (d > max)
			max = d;
	}
	f->visiting = 0;
	f->done = 1;
	f->depth = i < f->ncalls ? CYCLE : 1 + max;
	return f->depth;
}

static void
analyse(const char *path)
{
	char	**lines, **exports = NULL, *name;
	size_t	  n, nexports = 0, i, j;
	long	  cur = -1, l, d, worst = 0;
	int	  ind;

	lines = readlines(path, &n);
	nlabels = 0;
	for (i = 0; i < n; i++) {
		if ((name = globl(lines[i])) != NULL) {
			exports = xreallocarray(exports, nexports + 1, sizeof(*exports));
			exports[nexports++] = name;
			continue;
		}
		if ((name = label(lines[i])) != NULL) {
			if ((cur = find_label(name)) < 0) {
				labels = xreallocarray(labels, nlabels + 1, sizeof(*labels));
				memset(&labels[nlabels], 0, sizeof(*labels));
				labels[nlabels].name = name;
				cur = nlabels++;
			} else
				free(name);
			continue;
		}
		if (cur < 0)
			continue;
		if ((name = call(lines[i], &ind)) != NULL) {
			add_call(&labels[cur].calls, &labels[cur].ncalls, name);
			free(name);
		}
		labels[cur].indirect |= ind;
	}

	for (i = 0; i < nexports; i++)
		if ((l = find_label(exports[i])) >= 0)
			labels[l].start = 1;
	for (i = 0; i < nlabels; i++)
		for (j = 0; j < labels[i].ncalls; j++)
			if ((l = find_label(labels[i].calls[j])) >= 0)
				labels[l].start = 1;

	/*
	 * A function starts at an export or a call target. Any other label,
	 * such as Jasmin's L<fn>$<n> block labels, belongs to the function
	 * before it.
	 */
	funcs = xcalloc(nlabels, sizeof(*funcs));
	nfuncs = 0;
	for (i = 0; i < nlabels; i++) {
		if (labels[i].start || nfuncs == 0) {
			labels[i].start = 1;
			funcs[nfuncs++].head = &labels[i];
		}
		labels[i].func = nfuncs - 1;
		for (j = 0; j < labels[i].ncalls; j++)
			add_call(&funcs[nfuncs - 1].calls, &funcs[nfuncs - 1].ncalls,
			    labels[i].calls[j]);
		if (labels[i].indirect)
			funcs[nfuncs - 1].head->indirect = 1;
	}

	printf("# %s\n", path);
	for (i = 0; i < nexports; i++) {
		l = find_label(exports[i]);
		d = l < 0 ? 1 : depth(&funcs[labels[l].func]);
		if (d != CYCLE)
			d--;
		if (worst != CYCLE && (d == CYCLE || d > worst))
			worst = d;
		printf("  %-60s depth ", exports[i]);
		if (d == CYCLE)
			printf("inf");
		else
			printf("%ld", d);
		printf("%s\n", l >= 0 && labels[l].indirect ? "  INDIRECT" : "");
	}
	if (worst == CYCLE)
		printf("  max internal call depth: inf; functions: %zu\n", nfuncs);
	else
		printf("  max internal call depth: %ld; functions: %zu\n", worst, nfuncs);
}

int
main(int argc, char *argv[])
{
	int	 i;

	for (i = 1; i < argc; i++)
		analyse(argv[i]);
	return 0;
}
