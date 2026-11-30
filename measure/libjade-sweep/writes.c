/* MMX registers written per export against the record of mmx-writes. */
#include <ctype.h>
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "util.h"

struct rec {
	char	*export, *regs;
};

static struct rec	*recs;
static size_t		 nrecs;

/* The "EXPORT: writes ..." lines of the record's cross-check section. */
static void
read_record(const char *path)
{
	char	**lines, *s, *c, *e, *regs;
	size_t	  n, i, k;
	int	  on = 0;

	lines = readlines(path, &n);
	for (i = 0; i < n; i++) {
		if (strncmp(lines[i], "## cross-check", 14) == 0) {
			on = 1;
			continue;
		}
		if (strncmp(lines[i], "## ", 3) == 0 && on)
			break;
		for (s = lines[i]; isspace((unsigned char)*s); s++)
			;
		if (!on || (c = strstr(s, ": writes ")) == NULL || strchr(s, ' ') < c ||
		    (e = strrchr(c, '(')) == NULL || strstr(e, " functions)") == NULL)
			continue;
		*c = '\0';
		regs = xcalloc(1, strlen(c + 1) + 2);
		for (k = 0, e = c + 1; (e = strstr(e, "%mm")) != NULL; e++)
			if (isdigit((unsigned char)e[3]))
				k += sprintf(regs + k, "%smm%c", k ? "," : "", e[3]);
		recs = xreallocarray(recs, nrecs + 1, sizeof(*recs));
		recs[nrecs].export = s;
		recs[nrecs++].regs = k ? regs : "-";
	}
}

int
main(int argc, char *argv[])
{
	char	*line = NULL, *f[12], *s;
	size_t	 cap = 0, nf, i;
	long	 lineno = 0;
	int	 bad = 0, same;
	const char *r;

	if (argc != 2) {
		fprintf(stderr, "usage: mmx-mode file.s ... | crosscheck-writes record\n");
		return 1;
	}
	read_record(argv[1]);
	while (getline(&line, &cap, stdin) != -1) {
		if (lineno++ == 0)
			continue;
		line[strcspn(line, "\n")] = '\0';
		for (nf = 0, s = line; s != NULL && nf < 12; nf++) {
			f[nf] = s;
			if ((s = strchr(s, '\t')) != NULL)
				*s++ = '\0';
		}
		if (nf < 5)
			errx(1, "line %ld: not mmx-mode output", lineno);
		for (r = NULL, i = 0; i < nrecs; i++)
			if (strcmp(recs[i].export, f[1]) == 0)
				r = recs[i].regs;
		same = r != NULL && strcmp(r, f[4]) == 0;
		bad += !same;
		printf("  %-52s mmx-mode %-28s record %s  %s\n", f[1], f[4],
		    r != NULL ? r : "missing", same ? "same" : "DIFFERENT");
	}
	printf("  exports %zu, differences %d\n", nrecs, bad);
	return 0;
}
