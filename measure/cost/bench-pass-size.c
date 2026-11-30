/* Code that the exit protocol adds to each export. */
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "util.h"

struct object {
	char	 *name;
	long	  text;		/* size of the text section, or -1 */
	char	**sym;		/* global text symbols in address order */
	long	 *addr;
	size_t	  nsyms;
};

static struct object	*objects;
static size_t		 nobjects;

static struct object *
find(const char *name)
{
	size_t	 i;

	for (i = 0; i < nobjects; i++)
		if (strcmp(objects[i].name, name) == 0)
			return &objects[i];
	return NULL;
}

static void
read_objects(const char *path)
{
	struct object	*o = NULL;
	FILE		*fp;
	char		*line = NULL, *sp, f[3][256];
	size_t		 cap = 0;
	int		 nm = 0, n;
	char		 rest;

	if ((fp = fopen(path, "r")) == NULL)
		err(1, "%s", path);
	while (getline(&line, &cap, fp) != -1) {
		line[strcspn(line, "\n")] = '\0';
		if (strncmp(line, "== ", 3) == 0) {
			if ((sp = strrchr(line + 3, ' ')) == NULL)
				errx(1, "%s: no object in '%s'", path, line);
			*sp++ = '\0';
			nm = strcmp(line + 3, "nm -n") == 0;
			if ((o = find(sp)) == NULL) {
				objects = xreallocarray(objects, nobjects + 1, sizeof(*objects));
				o = &objects[nobjects++];
				memset(o, 0, sizeof(*o));
				o->name = xstrdup(sp);
				o->text = -1;
			}
			continue;
		}
		if (o == NULL)
			continue;
		n = sscanf(line, "%255s %255s %255s %c", f[0], f[1], f[2], &rest);
		if (nm && n == 3 && strcmp(f[1], "T") == 0) {
			o->sym = xreallocarray(o->sym, o->nsyms + 1, sizeof(*o->sym));
			o->addr = xreallocarray(o->addr, o->nsyms + 1, sizeof(*o->addr));
			o->addr[o->nsyms] = strtol(f[0], NULL, 16);
			o->sym[o->nsyms++] = xstrdup(f[2]);
		} else if (!nm && n >= 3 && o->text < 0 &&
		    (strcmp(f[1], ".text") == 0 || strcmp(f[1], "__text") == 0))
			o->text = strtol(f[2], NULL, 16);
	}
	free(line);
	fclose(fp);
}

static long
span(const struct object *o, size_t i)
{
	return (i + 1 < o->nsyms ? o->addr[i + 1] : o->text) - o->addr[i];
}

/* Prints the added code per export and the text total of one mode. */
static void
added(const struct object *none, const char *mode)
{
	struct object	*o;
	char		*name;
	double		*d;
	size_t		 i, j, n;
	long		 lo = 0, hi = 0;

	n = strlen(none->name) - strlen(".none.o");
	name = xmalloc(n + strlen(mode) + 4);
	snprintf(name, n + strlen(mode) + 4, "%.*s.%s.o", (int)n, none->name, mode);
	if ((o = find(name)) == NULL || o->text < 0)
		errx(1, "no text section in %s", name);
	if (o->nsyms != none->nsyms)
		errx(1, "%s and %s export different symbols", none->name, name);

	d = xcalloc(none->nsyms, sizeof(*d));
	for (i = 0; i < none->nsyms; i++) {
		for (j = 0; j < o->nsyms && strcmp(o->sym[j], none->sym[i]) != 0; j++)
			;
		if (j == o->nsyms)
			errx(1, "%s: no symbol %s", name, none->sym[i]);
		d[i] = span(o, j) - span(none, i);
		if (i == 0 || d[i] < lo)
			lo = d[i];
		if (i == 0 || d[i] > hi)
			hi = d[i];
	}
	printf(" | %ld / %g / %ld", lo, median(d, none->nsyms), hi);
	printf(" | %ld (+%ld, +%.2f%%)", o->text, o->text - none->text,
	    100.0 * (o->text - none->text) / none->text);
	free(d);
	free(name);
}

static int
cmpname(const void *a, const void *b)
{
	return strcmp(((const struct object *)a)->name, ((const struct object *)b)->name);
}

int
main(int argc, char *argv[])
{
	struct object	*o;
	const char	*slash;
	size_t		 i, n;

	if (argc != 3) {
		fprintf(stderr, "usage: bench-pass-size arch objects.txt\n");
		return 1;
	}
	read_objects(argv[2]);
	qsort(objects, nobjects, sizeof(*objects), cmpname);

	printf("## Code size added per export (%s), bytes\n\n", argv[1]);
	printf("| compiler | library | exports | text none | cr: added per export"
	    " min / median / max | cr: text total | crf: added per export min /"
	    " median / max | crf: text total |\n");
	printf("|---|---|---|---|---|---|---|---|\n");
	for (i = 0; i < nobjects; i++) {
		o = &objects[i];
		n = strlen(o->name);
		if (n < 7 || strcmp(o->name + n - 7, ".none.o") != 0)
			continue;
		if ((slash = strchr(o->name, '/')) == NULL || strchr(slash + 1, '/') != NULL)
			errx(1, "%s: not COMPILER/LIB.none.o", o->name);
		if (o->text < 0)
			errx(1, "no text section in %s", o->name);
		printf("| %.*s | %.*s | %zu | %ld", (int)(slash - o->name), o->name,
		    (int)(n - 7 - (slash + 1 - o->name)), slash + 1, o->nsyms, o->text);
		added(o, "clear-regs");
		added(o, "clear-regs-fence");
		printf(" |\n");
	}
	return 0;
}
