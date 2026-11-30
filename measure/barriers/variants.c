/* Barrier variants of a -clear-regs-fence build, each checked against it. */
#include <sys/types.h>
#include <sys/wait.h>

#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "util.h"

#define nitems(a)	(sizeof(a) / sizeof((a)[0]))

static const char *const pair[] = { "\tdsb sy", "\tisb" };
static const char before[] = "\tcmp \tx1, x1";
static const char *const after[] = { "\tldr \tx30, [sp], #16", "\tret" };

static const struct {
	const char	*name;
	const char	*lines[2];
} variants[] = {
	{ "sb",		{ "\tsb" } },
	{ "nsh",	{ "\tdsb nsh", "\tisb" } },
	{ "ish",	{ "\tdsb ish", "\tisb" } },
	{ "isb",	{ "\tisb" } },
	{ "dsb",	{ "\tdsb sy" } },
};

struct text {
	char	**line;
	size_t	  n;
};

/* The lines of a file. A final newline leaves an empty last line. */
static struct text
split(char *buf)
{
	struct text	 t = { NULL, 0 };
	char		*nl;

	for (;;) {
		t.line = xreallocarray(t.line, t.n + 1, sizeof(*t.line));
		t.line[t.n++] = buf;
		if ((nl = strchr(buf, '\n')) == NULL)
			break;
		*nl = '\0';
		buf = nl + 1;
	}
	return t;
}

static char *
slurp(const char *path)
{
	FILE	*fp;
	char	*buf = NULL;
	size_t	 n = 0, cap = 0, r;

	if ((fp = fopen(path, "r")) == NULL)
		err(1, "%s", path);
	do {
		if (n + 4096 + 1 > cap) {
			cap = 2 * cap + 4096 + 1;
			buf = xreallocarray(buf, cap, 1);
		}
		n += r = fread(buf + n, 1, 4096, fp);
	} while (r > 0);
	if (ferror(fp))
		err(1, "%s", path);
	fclose(fp);
	buf[n] = '\0';
	return buf;
}

static int
is_barrier(const char *s)
{
	size_t	 i, j;

	if (strcmp(s, pair[0]) == 0 || strcmp(s, pair[1]) == 0)
		return 1;
	for (i = 0; i < nitems(variants); i++)
		for (j = 0; j < 2 && variants[i].lines[j] != NULL; j++)
			if (strcmp(s, variants[i].lines[j]) == 0)
				return 1;
	return 0;
}

static int
exit_pair_at(const struct text *t, size_t j)
{
	return j >= 1 && j + 4 <= t->n &&
	    strcmp(t->line[j], pair[0]) == 0 && strcmp(t->line[j + 1], pair[1]) == 0 &&
	    strcmp(t->line[j - 1], before) == 0 &&
	    strcmp(t->line[j + 2], after[0]) == 0 && strcmp(t->line[j + 3], after[1]) == 0;
}

/* Indices in crf of the inserted exit pairs. */
static size_t *
exit_pairs(const struct text *cr, const struct text *crf, size_t *np)
{
	size_t	*pos = NULL, i = 0, j = 0;

	*np = 0;
	while (i < cr->n || j < crf->n) {
		if (i < cr->n && j < crf->n && strcmp(cr->line[i], crf->line[j]) == 0) {
			i++;
			j++;
		} else if (exit_pair_at(crf, j)) {
			pos = xreallocarray(pos, *np + 1, sizeof(*pos));
			pos[(*np)++] = j;
			j += 2;
		} else
			errx(1, "CR line %zu and CRF line %zu differ outside an exit pair",
			    i + 1, j + 1);
	}
	return pos;
}

static char	**exports;
static size_t	  nexports;

/* A line "NAME:" for an exported NAME. */
static int
is_export_label(const char *line)
{
	size_t	 n = strlen(line), i;

	if (n == 0 || line[n - 1] != ':')
		return 0;
	for (i = 0; i < nexports; i++)
		if (strlen(exports[i]) == n - 1 && strncmp(exports[i], line, n - 1) == 0)
			return 1;
	return 0;
}

static char *
names(char **v, size_t n)
{
	size_t	 i, len = 1;
	char	*s;

	for (i = 0; i < n; i++)
		len += strlen(v[i]) + 1;
	s = xcalloc(1, len);
	for (i = 0; i < n; i++) {
		if (i > 0)
			strcat(s, " ");
		strcat(s, v[i]);
	}
	return s;
}

/* The export whose body holds each exit pair: the last export label above it. */
static char **
owners(const struct text *crf, const size_t *pos, size_t np)
{
	char	**own, **a, **b;
	char	 *name;
	size_t	  i, k;

	for (i = 0; i < crf->n; i++)
		if ((name = globl(crf->line[i])) != NULL) {
			exports = xreallocarray(exports, nexports + 1, sizeof(*exports));
			exports[nexports++] = name;
		}
	own = xcalloc(np + 1, sizeof(*own));
	for (k = 0; k < np; k++) {
		for (i = pos[k]; i > 0 && !is_export_label(crf->line[i - 1]); i--)
			;
		if (i == 0)
			errx(1, "exit pair at line %zu lies before every export", pos[k] + 1);
		own[k] = xstrndup(crf->line[i - 1], strlen(crf->line[i - 1]) - 1);
	}

	a = xcalloc(np + 1, sizeof(*a));
	b = xcalloc(nexports + 1, sizeof(*b));
	memcpy(a, own, np * sizeof(*a));
	memcpy(b, exports, nexports * sizeof(*b));
	qsort(a, np, sizeof(*a), cmpstr);
	qsort(b, nexports, sizeof(*b), cmpstr);
	for (k = 0; k < np && k < nexports && strcmp(a[k], b[k]) == 0; k++)
		;
	if (np != nexports || k != np)
		errx(1, "exit pairs %s do not match exports %s one to one",
		    names(a, np), names(b, nexports));
	free(a);
	free(b);
	return own;
}

/* Output of `diff a b`, which must exit 0 or 1. */
static char *
run_diff(const char *a, const char *b)
{
	FILE	*fp;
	pid_t	 pid;
	char	*buf = NULL;
	size_t	 n = 0, cap = 0, r;
	int	 fd[2], status;

	if (pipe(fd) == -1)
		err(1, "pipe");
	switch (pid = fork()) {
	case -1:
		err(1, "fork");
	case 0:
		if (dup2(fd[1], STDOUT_FILENO) == -1)
			err(1, "dup2");
		close(fd[0]);
		close(fd[1]);
		execlp("diff", "diff", a, b, (char *)NULL);
		err(1, "diff");
	}
	close(fd[1]);
	if ((fp = fdopen(fd[0], "r")) == NULL)
		err(1, "fdopen");
	do {
		if (n + 4096 + 1 > cap) {
			cap = 2 * cap + 4096 + 1;
			buf = xreallocarray(buf, cap, 1);
		}
		n += r = fread(buf + n, 1, 4096, fp);
	} while (r > 0);
	fclose(fp);
	buf[n] = '\0';
	if (waitpid(pid, &status, 0) == -1)
		err(1, "waitpid");
	if (!WIFEXITED(status) || WEXITSTATUS(status) > 1)
		errx(1, "diff %s %s failed", a, b);
	return buf;
}

/*
 * Checks `diff CRF VAR`: one hunk per exit pair, each inside its pair, and
 * every line it removes or adds a barrier. Counts the hunks of each kind
 * (a, c, d) in kinds.
 */
static void
check_diff(const char *diff, const char *name, size_t ncrf, const size_t *pos,
    size_t np, int kinds[3])
{
	struct text	 t;
	const char	*l;
	long		*pair_of, owner, o;
	size_t		 i, k, a1, a2, b1;
	char		 op, *touched, *copy;
	int		 n;

	pair_of = xcalloc(ncrf + 2, sizeof(*pair_of));
	for (i = 0; i < ncrf + 2; i++)
		pair_of[i] = -1;
	for (k = 0; k < np; k++)
		pair_of[pos[k] + 1] = pair_of[pos[k] + 2] = k;
	touched = xcalloc(np, 1);
	copy = xstrdup(diff);
	t = split(copy);
	for (i = 0; i < t.n; i++) {
		l = t.line[i];
		if (l[0] >= '0' && l[0] <= '9') {
			a2 = 0;
			if (sscanf(l, "%zu,%zu%c%zu%n", &a1, &a2, &op, &b1, &n) < 4 &&
			    sscanf(l, "%zu%c%zu%n", &a1, &op, &b1, &n) < 3)
				errx(1, "%s: unexpected diff line %s", name, l);
			if (a2 == 0)
				a2 = a1;
			if (op == 'a')
				owner = a1 + 1 < ncrf + 2 && pair_of[a1] == pair_of[a1 + 1] ?
				    pair_of[a1] : -1;
			else
				for (owner = a1 < ncrf + 2 ? pair_of[a1] : -1, k = a1; k <= a2; k++) {
					o = k < ncrf + 2 ? pair_of[k] : -1;
					if (o != owner)
						owner = -1;
				}
			if (owner < 0 || touched[owner])
				errx(1, "%s: hunk %s touches lines outside an exit pair", name, l);
			touched[owner] = 1;
			kinds[op == 'a' ? 0 : op == 'c' ? 1 : 2]++;
		} else if ((l[0] == '<' || l[0] == '>') && l[1] == ' ') {
			if (!is_barrier(l + 2))
				errx(1, "%s: changed line '%s' is not a barrier", name, l + 2);
		} else if (strcmp(l, "---") != 0 && *l != '\0')
			errx(1, "%s: unexpected diff line %s", name, l);
	}
	for (k = 0; k < np; k++)
		if (!touched[k])
			errx(1, "%s: no hunk for exit pair %zu", name, k + 1);
	free(copy);
	free(t.line);
	free(touched);
	free(pair_of);
}

int
main(int argc, char *argv[])
{
	static const char kindname[] = "acd";
	struct text	 cr, crf;
	FILE		*fp;
	char		**own, *path, *diff, *stem;
	const char	*b;
	size_t		 np, *pos, last, i, k, v, n;
	int		 kinds[3], first;

	if (argc != 4) {
		fprintf(stderr, "usage: barriers-variants cr.s crf.s outdir\n");
		return 1;
	}
	b = strrchr(argv[2], '/') != NULL ? strrchr(argv[2], '/') + 1 : argv[2];
	n = strlen(b);
	if (n < 19 || strcmp(b + n - 19, ".clear-regs-fence.s") != 0)
		errx(1, "CRF must be named <stem>.clear-regs-fence.s");
	stem = xstrndup(b, n - 19);
	cr = split(slurp(argv[1]));
	crf = split(slurp(argv[2]));
	pos = exit_pairs(&cr, &crf, &np);
	own = owners(&crf, pos, np);
	printf("%s: %zu exit pairs, one per export; CR equals CRF without them\n",
	    argv[2], np);

	for (v = 0; v < nitems(variants); v++) {
		n = strlen(argv[3]) + strlen(stem) + strlen(variants[v].name) + 9;
		path = xmalloc(n);
		snprintf(path, n, "%s/%s.%s.s", argv[3], stem, variants[v].name);
		if ((fp = fopen(path, "w")) == NULL)
			err(1, "%s", path);
		for (last = 0, i = 0; i < crf.n; i++) {
			if (last < np && i == pos[last]) {
				for (k = 0; k < 2 && variants[v].lines[k] != NULL; k++)
					fprintf(fp, "%s%s", k ? "\n" : "", variants[v].lines[k]);
				i++;
				last++;
			} else
				fputs(crf.line[i], fp);
			if (i + 1 < crf.n)
				putc('\n', fp);
		}
		if (fclose(fp) == EOF)
			err(1, "%s", path);

		diff = run_diff(argv[2], path);
		memset(kinds, 0, sizeof(kinds));
		check_diff(diff, path, crf.n, pos, np, kinds);
		snprintf(path + strlen(path), 6, ".diff");
		if ((fp = fopen(path, "w")) == NULL)
			err(1, "%s", path);
		fputs(diff, fp);
		if (fclose(fp) == EOF)
			err(1, "%s", path);
		path[strlen(path) - 5] = '\0';

		printf("%s: exit pairs replaced by ", path);
		for (k = 0; k < 2 && variants[v].lines[k] != NULL; k++)
			printf("%s%s", k ? " / " : "", variants[v].lines[k] + 1);
		printf("; diff against CRF: ");
		for (first = 1, k = 0; k < 3; k++)
			if (kinds[k]) {
				printf("%s%d %c", first ? "" : ", ", kinds[k], kindname[k]);
				first = 0;
			}
		printf(" hunks, one per exit pair, barrier lines only\n");
		free(path);
		free(diff);
	}
	printf("exports in file order: %s\n", names(own, np));
	return 0;
}
