/* Tier A rows of entries.tsv, from the jasminc commands of libjade. */
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "util.h"

struct cmd {
	char	*entry, *cwd, *jp, *flags, *src;
};

/* Reads a log of jasminc-log: directory, JASMINPATH and the arguments. */
static struct cmd *
read_log(const char *path, const char *lib, size_t *np)
{
	struct cmd	*v;
	char		**lines, *f[256], *s, *b;
	size_t		  n, i, k, nf, o, len, j;

	lines = readlines(path, &n);
	v = xcalloc(n, sizeof(*v));
	for (*np = 0, i = 0; i < n; i++) {
		for (nf = 0, s = lines[i]; s != NULL && nf < 256; nf++) {
			f[nf] = s;
			if ((s = strchr(s, '\t')) != NULL)
				*s++ = '\0';
		}
		for (o = 2; o + 1 < nf && strcmp(f[o], "-o") != 0; o++)
			;
		if (o + 2 >= nf)
			errx(1, "%s line %zu: no -o OUT SRC", path, i + 1);

		for (k = 0; k < *np && strcmp(v[k].src, f[nf - 1]) != 0; k++)
			;
		if (k == *np)
			(*np)++;
		b = strrchr(f[o + 1], '/') != NULL ? strrchr(f[o + 1], '/') + 1 : f[o + 1];
		v[k].entry = xstrndup(b, strcspn(b, "_"));
		len = strlen(f[0]) + strlen(lib);
		v[k].cwd = xcalloc(1, len + 1);
		if (strncmp(f[0], "$LIBJADE", 8) == 0)
			snprintf(v[k].cwd, len + 1, "%s%s", lib, f[0] + 8);
		else
			strcpy(v[k].cwd, f[0]);
		v[k].jp = f[1];
		v[k].src = f[nf - 1];
		for (len = 1, j = 2; j < nf - 1; j++)
			len += strlen(f[j]) + 1;
		v[k].flags = xcalloc(1, len);
		for (j = 2; j < nf - 1; j++) {
			if (j == o || j == o + 1)
				continue;
			if (*v[k].flags != '\0')
				strcat(v[k].flags, " ");
			strcat(v[k].flags, f[j]);
		}
	}
	return v;
}

int
main(int argc, char *argv[])
{
	struct cmd	*extract, *host, *a, *h;
	char		 path[4096];
	size_t		 na, nh, i, j, k, *order;

	if (argc != 3) {
		fprintf(stderr, "usage: sweep-entries flags libjade\n");
		return 1;
	}
	snprintf(path, sizeof(path), "%s/make-extract-asm.tsv", argv[1]);
	extract = read_log(path, argv[2], &na);
	snprintf(path, sizeof(path), "%s/make-all.tsv", argv[1]);
	host = read_log(path, argv[2], &nh);

	/* By entry, and in first-seen order within one entry. */
	order = xcalloc(na, sizeof(*order));
	for (i = 0; i < na; i++) {
		for (j = i; j > 0 && strcmp(extract[order[j - 1]].entry, extract[i].entry) > 0; j--)
			order[j] = order[j - 1];
		order[j] = i;
	}
	for (i = 0; i < na; i++) {
		a = &extract[order[i]];
		for (k = 0; k < nh && strcmp(host[k].src, a->src) != 0; k++)
			;
		if (k == nh)
			errx(1, "%s: not in make-all.tsv", a->src);
		h = &host[k];
		if (strcmp(h->cwd, a->cwd) != 0 || strcmp(h->jp, a->jp) != 0)
			errx(1, "%s: make all runs jasminc elsewhere", a->src);
		printf("A\t%s\t%s\t%s\t%s\t%s\t%s\n", a->entry, a->cwd, a->jp, a->flags,
		    a->src, h->flags);
	}
	return 0;
}
