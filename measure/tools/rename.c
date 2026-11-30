/* Appends a suffix to every exported symbol of an assembly file. */
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "util.h"

static char	**exports;
static size_t	  nexports;

static int
exported(const char *s, size_t len)
{
	size_t	 i;

	for (i = 0; i < nexports; i++)
		if (strlen(exports[i]) == len && strncmp(exports[i], s, len) == 0)
			return 1;
	return 0;
}

int
main(int argc, char *argv[])
{
	FILE	*in, *out;
	char	*line = NULL, *name, *p, *e;
	size_t	 cap = 0;

	if (argc != 4) {
		fprintf(stderr, "usage: rename-exports in.s out.s suffix\n");
		return 1;
	}
	if ((in = fopen(argv[1], "r")) == NULL)
		err(1, "%s", argv[1]);
	while (getline(&line, &cap, in) != -1) {
		if ((name = globl(line)) == NULL)
			continue;
		if (exported(name, strlen(name))) {
			free(name);
			continue;
		}
		exports = xreallocarray(exports, nexports + 1, sizeof(*exports));
		exports[nexports++] = name;
	}
	if (nexports == 0)
		errx(1, "%s: no exported symbol", argv[1]);

	rewind(in);
	if ((out = fopen(argv[2], "w")) == NULL)
		err(1, "%s", argv[2]);
	while (getline(&line, &cap, in) != -1) {
		for (p = line; *p != '\0'; p = e) {
			for (e = p; symchar((unsigned char)*e); e++)
				;
			if (e == p) {
				putc(*e++, out);
				continue;
			}
			fwrite(p, 1, e - p, out);
			if (exported(p, e - p))
				fputs(argv[3], out);
		}
	}
	if (ferror(in))
		err(1, "%s", argv[1]);
	if (fclose(out) == EOF)
		err(1, "%s", argv[2]);
	printf("%s: %zu exports renamed with %s\n", argv[2], nexports, argv[3]);
	return 0;
}
