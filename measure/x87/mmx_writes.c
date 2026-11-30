/* MMX registers that each export writes, itself or through its callees. */
#include <ctype.h>
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "util.h"

struct func {
	char	*name;
	size_t	 first, last;	/* its lines, [first, last) */
};

static char	**starts;
static size_t	  nstarts;
static struct func *funcs;
static size_t	  nfuncs;

static long
find(char **v, size_t n, const char *s)
{
	size_t	 i;

	for (i = 0; i < n; i++)
		if (strcmp(v[i], s) == 0)
			return i;
	return -1;
}

static void
add(char ***v, size_t *n, char *s)
{
	if (find(*v, *n, s) >= 0) {
		free(s);
		return;
	}
	*v = xreallocarray(*v, *n + 1, sizeof(**v));
	(*v)[(*n)++] = s;
}

/* Target of `call L` or `callq L`, or with jmp set also of `jmp L`. */
static char *
branch(const char *s, int jmp)
{
	const char	*e;

	if (!isspace((unsigned char)*s))
		return NULL;
	while (isspace((unsigned char)*s))
		s++;
	if (strncmp(s, "call", 4) == 0)
		s += s[4] == 'q' ? 5 : 4;
	else if (jmp && strncmp(s, "jmp", 3) == 0)
		s += 3;
	else
		return NULL;
	if (!isspace((unsigned char)*s))
		return NULL;
	while (isspace((unsigned char)*s))
		s++;
	for (e = s; *e != '\0' && !isspace((unsigned char)*e); e++)
		;
	return e > s && *e == '\0' ? xstrndup(s, e - s) : NULL;
}

/* Register N of `op src, %mmN`, or -1. */
static int
written(const char *line)
{
	const char	*s, *e;

	e = line + strlen(line);
	while (e > line && isspace((unsigned char)e[-1]))
		e--;
	if (e - line < 4 || !isdigit((unsigned char)e[-1]) || strncmp(e - 4, "%mm", 3) != 0)
		return -1;
	for (s = e - 4; s > line && isspace((unsigned char)s[-1]); s--)
		;
	if (s == line || s[-1] != ',')
		return -1;
	/* The mnemonic and a space must come before the comma. */
	if (!isspace((unsigned char)*line))
		return -1;
	while (isspace((unsigned char)*line))
		line++;
	if (!isalnum((unsigned char)*line) && *line != '_')
		return -1;
	while (isalnum((unsigned char)*line) || *line == '_')
		line++;
	if (line >= s - 1 || !isspace((unsigned char)*line))
		return -1;
	return e[-1] - '0';
}

int
main(int argc, char *argv[])
{
	char	**src, **exports = NULL, **seen, *name;
	size_t	  n, nexports = 0, nseen, top, i, j, x;
	long	  f;
	int	  r, regs, any;

	if (argc != 2) {
		fprintf(stderr, "usage: mmx-writes file.s\n");
		return 1;
	}
	src = readlines(argv[1], &n);
	for (i = 0; i < n; i++)
		if ((name = globl(src[i])) != NULL) {
			exports = xreallocarray(exports, nexports + 1, sizeof(*exports));
			exports[nexports++] = name;
			add(&starts, &nstarts, xstrdup(name));
		}
	for (i = 0; i < n; i++)
		if ((name = branch(src[i], 0)) != NULL)
			add(&starts, &nstarts, name);

	for (i = 0; i < n; i++) {
		if ((name = label(src[i])) == NULL)
			continue;
		if (find(starts, nstarts, name) >= 0) {
			if (nfuncs > 0)
				funcs[nfuncs - 1].last = i;
			funcs = xreallocarray(funcs, nfuncs + 1, sizeof(*funcs));
			funcs[nfuncs].name = name;
			funcs[nfuncs++].first = i;
		} else
			free(name);
	}
	if (nfuncs > 0)
		funcs[nfuncs - 1].last = n;

	seen = xcalloc(nstarts + 1, sizeof(*seen));
	for (x = 0; x < nexports; x++) {
		regs = 0;
		seen[0] = exports[x];
		nseen = 1;
		for (top = 0; top < nseen; top++) {
			for (f = 0; f < (long)nfuncs; f++) {
				if (strcmp(funcs[f].name, seen[top]) != 0)
					continue;
				for (j = funcs[f].first; j < funcs[f].last; j++) {
					if ((r = written(src[j])) >= 0)
						regs |= 1 << r;
					if ((name = branch(src[j], 1)) == NULL)
						continue;
					if (find(starts, nstarts, name) >= 0 &&
					    find(seen, nseen, name) < 0)
						seen[nseen++] = name;
					else
						free(name);
				}
			}
		}
		printf("%s: writes", exports[x]);
		for (any = 0, r = 0; r < 10; r++)
			if (regs & 1 << r) {
				printf(" %%mm%d", r);
				any = 1;
			}
		printf("%s (%zu functions)\n", any ? "" : " none", nseen);
	}
	return 0;
}
