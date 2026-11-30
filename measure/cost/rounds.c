/* Raw rounds of bench-pass. */
#include <err.h>
#include <glob.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "rounds.h"
#include "util.h"

static const char *const variants[NVARIANTS] = { "base", "__aa", "__cr", "__crf" };

/* Splits NAME into compiler, library, kind and round, or returns 0. */
static int
parse_name(const char *path, char **tag, char **lib, char **kind, int *no)
{
	const char	*name, *e, *d, *k, *dash;
	size_t		 n;

	name = (name = strrchr(path, '/')) != NULL ? name + 1 : path;
	n = strlen(name);
	if (n > 3 && strcmp(name + n - 3, ".gz") == 0)
		n -= 3;
	if (n < 4 || strncmp(name + n - 4, ".tsv", 4) != 0)
		return 0;
	e = name + n - 4;
	for (d = e; d > name && d[-1] >= '0' && d[-1] <= '9'; d--)
		;
	if (d == e || d - name < 2 || strncmp(d - 2, "-r", 2) != 0)
		return 0;
	k = d - 2;
	if (k - name > 6 && strncmp(k - 6, "-short", 6) == 0)
		*kind = xstrdup("short");
	else if (k - name > 5 && strncmp(k - 5, "-long", 5) == 0)
		*kind = xstrdup("long");
	else
		return 0;
	k -= strlen(*kind) + 1;
	if ((dash = memchr(name + 1, '-', k - name - 1)) == NULL || dash + 1 >= k) {
		free(*kind);
		return 0;
	}
	*tag = xstrndup(name, dash - name);
	*lib = xstrndup(dash + 1, k - dash - 1);
	*no = atoi(d);
	return 1;
}

static struct round *
find_round(struct data *data, const char *tag, const char *lib,
    const char *kind, const char *target, int no)
{
	struct key	*k;
	size_t		 i;

	for (i = 0; i < data->nkeys; i++) {
		k = &data->keys[i];
		if (strcmp(k->tag, tag) == 0 && strcmp(k->lib, lib) == 0 &&
		    strcmp(k->kind, kind) == 0 && strcmp(k->target, target) == 0)
			break;
	}
	if (i == data->nkeys) {
		data->keys = xreallocarray(data->keys, data->nkeys + 1, sizeof(*data->keys));
		k = &data->keys[data->nkeys++];
		memset(k, 0, sizeof(*k));
		k->tag = xstrdup(tag);
		k->lib = xstrdup(lib);
		k->kind = xstrdup(kind);
		k->target = xstrdup(target);
	}
	for (i = 0; i < k->nrounds; i++)
		if (k->rounds[i].no == no)
			return &k->rounds[i];
	k->rounds = xreallocarray(k->rounds, k->nrounds + 1, sizeof(*k->rounds));
	memset(&k->rounds[k->nrounds], 0, sizeof(*k->rounds));
	k->rounds[k->nrounds].no = no;
	return &k->rounds[k->nrounds++];
}

static void
store(struct variant *v, size_t rep, double ns, double ticks)
{
	size_t	 cap;

	if (rep >= v->cap) {
		cap = v->cap ? v->cap : 1024;
		while (cap <= rep)
			cap *= 2;
		v->ns = xreallocarray(v->ns, cap, sizeof(*v->ns));
		v->ticks = xreallocarray(v->ticks, cap, sizeof(*v->ticks));
		v->has = xreallocarray(v->has, cap, 1);
		memset(v->has + v->cap, 0, cap - v->cap);
		v->cap = cap;
	}
	v->n += !v->has[rep];
	v->has[rep] = 1;
	v->ns[rep] = ns;
	v->ticks[rep] = ticks;
}

/*
 * Adds the rounds of folder raw to data, numbered from first + 1, and returns
 * the largest round number read.
 */
int
read_rounds(struct data *data, const char *raw, int first)
{
	struct round	*r;
	glob_t		 g;
	FILE		*fp;
	pid_t		 pid;
	char		*pattern, *line = NULL, *f[6], *s, *tag, *lib, *kind;
	size_t		 cap = 0, i, n, len;
	int		 no, last = first, v;

	len = strlen(raw) + 8;
	pattern = xmalloc(len);
	snprintf(pattern, len, "%s/*.tsv*", raw);
	switch (glob(pattern, 0, NULL, &g)) {
	case 0:
	case GLOB_NOMATCH:
		break;
	default:
		errx(1, "glob %s failed", pattern);
	}
	for (i = 0; i < g.gl_pathc; i++) {
		if (!parse_name(g.gl_pathv[i], &tag, &lib, &kind, &no))
			errx(1, "%s: not COMPILER-LIB-KIND-rN.tsv", g.gl_pathv[i]);
		no += first;
		if (no > last)
			last = no;
		fp = zopen(g.gl_pathv[i], &pid);
		while (getline(&line, &cap, fp) != -1) {
			line[strcspn(line, "\n")] = '\0';
			for (n = 0, s = line; n < 6 && s != NULL; n++) {
				f[n] = s;
				if ((s = strchr(s, '\t')) != NULL)
					*s++ = '\0';
			}
			if (n != 5 || s != NULL)
				errx(1, "%s: not five fields: %s", g.gl_pathv[i], line);
			for (v = 0; v < NVARIANTS && strcmp(f[1], variants[v]) != 0; v++)
				;
			if (v == NVARIANTS)
				errx(1, "%s: unknown variant %s", g.gl_pathv[i], f[1]);
			r = find_round(data, tag, lib, kind, f[0], no);
			store(&r->v[v], strtoul(f[2], NULL, 10), strtod(f[3], NULL),
			    strtod(f[4], NULL));
		}
		zclose(fp, pid);
		free(tag);
		free(lib);
		free(kind);
	}
	globfree(&g);
	free(pattern);
	free(line);
	return last;
}

/*
 * Paired differences a - b of one round, over the repetitions of a, of ns
 * (col 0) or ticks (col 1). Returns their number.
 */
size_t
pair_diffs(const struct round *r, int a, int b, int col, double *out)
{
	const struct variant	*va = &r->v[a], *vb = &r->v[b];
	size_t			 i, n = 0;

	for (i = 0; i < va->cap; i++) {
		if (!va->has[i])
			continue;
		if (i >= vb->cap || !vb->has[i])
			errx(1, "repetition %zu of round %d has no pair", i, r->no);
		out[n++] = col ? va->ticks[i] - vb->ticks[i] : va->ns[i] - vb->ns[i];
	}
	return n;
}
