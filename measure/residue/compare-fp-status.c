/* Status words after each export across the runs with secrets A, B, A. */
#include <ctype.h>
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "util.h"

enum { SAME, CHANGED, RESIDUE, NONDET, NVERDICTS };

static const char *verdicts[] = { "same", "changed", "RESIDUE", "nondet" };

/* The values that the probe sets before every call. */
static struct reg {
	const char	*name;
	unsigned long	 entry;
	int		 seen;
	int		 targets, controls;
	int		 count[NVERDICTS];
} regs[] = {
	{ .name = "fpsr",	.entry = 0 },
	{ .name = "mxcsr",	.entry = 0x1f80 },
	{ .name = "fcw",	.entry = 0x037f },
	{ .name = "fsw",	.entry = 0 },
	{ .name = "ftw",	.entry = 0 },
};

#define NREGS	(sizeof(regs) / sizeof(regs[0]))

static int	 order[NREGS], norder;

static char *
trim(char *s)
{
	char	*e;

	while (isspace((unsigned char)*s))
		s++;
	for (e = s + strlen(s); e > s && isspace((unsigned char)e[-1]); e--)
		;
	*e = '\0';
	return s;
}

static struct reg *
lookup(const char *name)
{
	size_t	 i;

	for (i = 0; i < NREGS; i++)
		if (strcmp(regs[i].name, name) == 0) {
			if (!regs[i].seen) {
				regs[i].seen = 1;
				order[norder++] = i;
			}
			return &regs[i];
		}
	errx(1, "unknown register %s", name);
}

static void
compare(const char *name, char *word, int first)
{
	struct reg	*r;
	char		 rname[16], extra;
	unsigned long	 a, b, a2;
	int		 v;

	if (sscanf(word, "%15s %lx %lx %lx %c", rname, &a, &b, &a2, &extra) != 4)
		errx(1, "bad word '%s' of %s", word, name);
	r = lookup(rname);
	if (a != a2)
		v = NONDET;
	else if (a != b)
		v = RESIDUE;
	else if (a != r->entry)
		v = CHANGED;
	else
		v = SAME;
	if (strncmp(name, "ctl_", 4) == 0)
		r->controls++;
	else {
		r->targets++;
		r->count[v]++;
	}
	printf("%s%s %lx %lx %lx %s", first ? "" : "  ", rname, a, b, a2, verdicts[v]);
}

int
main(int argc, char *argv[])
{
	FILE		*fp;
	struct reg	*r;
	const char	*base;
	char		*line = NULL, *s, *name, *word;
	size_t		 cap = 0;
	int		 i, first, bad = 0;

	for (i = 1; i < argc; i++) {
		if ((fp = fopen(argv[i], "r")) == NULL)
			err(1, "%s", argv[i]);
		base = strrchr(argv[i], '/') != NULL ? strrchr(argv[i], '/') + 1 : argv[i];
		while (getline(&line, &cap, fp) != -1) {
			if (strncmp(line, "# ", 2) == 0) {
				line[strcspn(line, ";\n")] = '\0';
				printf("\n## %s: %s\n", base, trim(line + 2));
				continue;
			}
			if (strncmp(line, "fpstatus ", 9) != 0)
				continue;
			name = line + 9;
			if ((s = strchr(name, '|')) != NULL)
				*s++ = '\0';
			name = trim(name);
			printf("%-26s ", name);
			for (first = 1; (word = s) != NULL; first = 0) {
				if ((s = strchr(word, '|')) != NULL)
					*s++ = '\0';
				compare(name, trim(word), first);
			}
			printf("\n");
		}
		fclose(fp);
	}

	printf("\n## Totals over targets (controls left out)\n");
	for (i = 0; i < norder; i++) {
		r = &regs[order[i]];
		printf("%-5s targets %3d  same as at the call %3d  changed, equal in"
		    " all runs %3d  residue %3d  nondet %3d   (controls: %d)\n",
		    r->name, r->targets, r->count[SAME], r->count[CHANGED],
		    r->count[RESIDUE], r->count[NONDET], r->controls);
		bad |= r->count[RESIDUE] || r->count[NONDET];
	}
	return bad;
}
