/* Raw rounds and load.txt of bench-barriers. */
#include <ctype.h>
#include <err.h>
#include <glob.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "rounds.h"
#include "util.h"

const char *const copy_name[NCOPIES] = {
	"base", "__aa", "__cr", "__crf", "__sb", "__nsh", "__ish", "__isb", "__dsb",
};

/* Last component of a folder path, without a trailing slash. */
const char *
run_name(const char *dir)
{
	char	*s = xstrdup(dir), *slash;

	while (strlen(s) > 1 && s[strlen(s) - 1] == '/')
		s[strlen(s) - 1] = '\0';
	return (slash = strrchr(s, '/')) != NULL ? slash + 1 : s;
}

static int
parse_name(const char *path, char **tag, char **lib, int *no)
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
	for (d = e; d > name && isdigit((unsigned char)d[-1]); d--)
		;
	if (d == e || d - name < 9 || strncmp(d - 8, "-short-r", 8) != 0)
		return 0;
	k = d - 8;
	if ((dash = memchr(name + 1, '-', k - name - 1)) == NULL || dash + 1 >= k)
		return 0;
	*tag = xstrndup(name, dash - name);
	*lib = xstrndup(dash + 1, k - dash - 1);
	*no = atoi(d);
	return 1;
}

static struct round *
find_round(struct data *data, const char *run, const char *tag,
    const char *lib, const char *target, int no)
{
	struct key	*k;
	size_t		 i;

	for (i = 0; i < data->nkeys; i++) {
		k = &data->keys[i];
		if (strcmp(k->tag, tag) == 0 && strcmp(k->lib, lib) == 0 &&
		    strcmp(k->target, target) == 0)
			break;
	}
	if (i == data->nkeys) {
		data->keys = xreallocarray(data->keys, data->nkeys + 1, sizeof(*data->keys));
		k = &data->keys[data->nkeys];
		memset(k, 0, sizeof(*k));
		k->tag = xstrdup(tag);
		k->lib = xstrdup(lib);
		k->target = xstrdup(target);
		k->seq = data->nkeys++;
	}
	for (i = 0; i < k->nrounds; i++)
		if (k->rounds[i]->no == no)
			return k->rounds[i];
	k->rounds = xreallocarray(k->rounds, k->nrounds + 1, sizeof(*k->rounds));
	k->rounds[k->nrounds] = xcalloc(1, sizeof(struct round));
	k->rounds[k->nrounds]->run = run;
	k->rounds[k->nrounds]->no = no;
	return k->rounds[k->nrounds++];
}

static void
store(struct copy *c, size_t rep, double ns, int cpu)
{
	size_t	 cap;

	if (rep >= c->cap) {
		for (cap = c->cap ? c->cap : 1024; cap <= rep; cap *= 2)
			;
		c->ns = xreallocarray(c->ns, cap, sizeof(*c->ns));
		c->cpu = xreallocarray(c->cpu, cap, sizeof(*c->cpu));
		c->has = xreallocarray(c->has, cap, 1);
		memset(c->has + c->cap, 0, cap - c->cap);
		c->cap = cap;
	}
	c->has[rep] = 1;
	c->ns[rep] = ns;
	c->cpu[rep] = cpu;
}

void
read_raw(struct data *data, const char *dir, const char *run)
{
	glob_t	 g;
	FILE	*fp;
	pid_t	 pid;
	char	*pattern, *line = NULL, *f[7], *s, *tag, *lib;
	size_t	 cap = 0, i, n, len;
	int	 no, c;

	len = strlen(dir) + 8;
	pattern = xmalloc(len);
	snprintf(pattern, len, "%s/*.tsv*", dir);
	switch (glob(pattern, 0, NULL, &g)) {
	case 0:
	case GLOB_NOMATCH:
		break;
	default:
		errx(1, "glob %s failed", pattern);
	}
	for (i = 0; i < g.gl_pathc; i++) {
		if (!parse_name(g.gl_pathv[i], &tag, &lib, &no))
			continue;
		fp = zopen(g.gl_pathv[i], &pid);
		while (getline(&line, &cap, fp) != -1) {
			line[strcspn(line, "\n")] = '\0';
			for (n = 0, s = line; n < 7 && s != NULL; n++) {
				f[n] = s;
				if ((s = strchr(s, '\t')) != NULL)
					*s++ = '\0';
			}
			if (n < 4)
				errx(1, "%s: short line", g.gl_pathv[i]);
			for (c = 0; c < NCOPIES && strcmp(f[1], copy_name[c]) != 0; c++)
				;
			if (c == NCOPIES)
				errx(1, "%s: unknown copy %s", g.gl_pathv[i], f[1]);
			store(&find_round(data, run, tag, lib, f[0], no)->c[c],
			    strtoul(f[2], NULL, 10), strtod(f[3], NULL),
			    n > 5 ? atoi(f[5]) : -1);
		}
		zclose(fp, pid);
		free(tag);
		free(lib);
	}
	globfree(&g);
	free(pattern);
	free(line);
}

static struct info *
add_info(struct load *ld, int no)
{
	size_t	 i;

	for (i = 0; i < ld->n; i++)
		if (ld->rounds[i].no == no)
			return &ld->rounds[i];
	ld->rounds = xreallocarray(ld->rounds, ld->n + 1, sizeof(*ld->rounds));
	memset(&ld->rounds[ld->n], 0, sizeof(*ld->rounds));
	ld->rounds[ld->n].no = no;
	return &ld->rounds[ld->n++];
}

static struct probe *
add_probe(struct info *in, const char *lib)
{
	size_t	 i;

	for (i = 0; i < in->nprobes; i++)
		if (strcmp(in->probes[i].lib, lib) == 0)
			return &in->probes[i];
	in->probes = xreallocarray(in->probes, in->nprobes + 1, sizeof(*in->probes));
	memset(&in->probes[in->nprobes], 0, sizeof(*in->probes));
	in->probes[in->nprobes].lib = xstrdup(lib);
	return &in->probes[in->nprobes++];
}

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

/*
 * The lines of load.txt that count:
 *	round N start T order K loadavg { L1 L5 L15 } [power P...]
 *	probe round N LIB: CPU:GHZ ...	(the last one before the process)
 *	gate round N LIB: passed after S s | NOT MET
 */
void
read_load(struct load *ld, const char *dir)
{
	struct probe	*p;
	struct info	*in;
	FILE		*fp;
	char		*path, *line = NULL, *s, word[64], lib[64], load[64], power[256];
	size_t		 cap = 0, len;
	int		 no, n, secs, cpu;
	double		 ghz;

	len = strlen(dir) + 10;
	path = xmalloc(len);
	snprintf(path, len, "%s/load.txt", dir);
	if ((fp = fopen(path, "r")) == NULL) {
		free(path);
		return;
	}
	while (getline(&line, &cap, fp) != -1) {
		s = trim(line);
		if (sscanf(s, "round %d start %63s order %*d loadavg { %63s %*s %*s }%n",
		    &no, word, load, &n) == 3 && (s[n] == '\0' || strncmp(s + n, " power ", 7) == 0)) {
			in = add_info(ld, no);
			in->load = xstrdup(load);
			power[0] = '\0';
			if (s[n] != '\0') {
				s += n + 7;
				s[strcspn(s, ";")] = '\0';
				snprintf(power, sizeof(power), "%s", trim(s));
			}
			in->power = xstrdup(power);
		} else if (sscanf(s, "probe round %d %63[A-Za-z0-9_]: %n", &no, lib, &n) == 2) {
			p = add_probe(add_info(ld, no), lib);
			free(p->cpu);
			free(p->ghz);
			p->cpu = NULL;
			p->ghz = NULL;
			p->n = 0;
			for (s += n; sscanf(s, "%d:%lf%n", &cpu, &ghz, &n) == 2; s += n) {
				p->cpu = xreallocarray(p->cpu, p->n + 1, sizeof(*p->cpu));
				p->ghz = xreallocarray(p->ghz, p->n + 1, sizeof(*p->ghz));
				p->cpu[p->n] = cpu;
				p->ghz[p->n++] = ghz;
			}
		} else if (sscanf(s, "gate round %d %63[A-Za-z0-9_]: %n", &no, lib, &n) == 2) {
			p = add_probe(add_info(ld, no), lib);
			if (sscanf(s + n, "passed after %d s", &secs) == 1) {
				snprintf(word, sizeof(word), "gate %d s", secs);
				p->gate = xstrdup(word);
			} else if (strncmp(s + n, "NOT MET", 7) == 0)
				p->gate = xstrdup("gate NOT MET");
		}
	}
	free(line);
	free(path);
	fclose(fp);
}

const struct info *
info_of(const struct load *ld, int no)
{
	size_t	 i;

	for (i = 0; i < ld->n; i++)
		if (ld->rounds[i].no == no)
			return &ld->rounds[i];
	return NULL;
}

/* The probe of lib before round no, or NULL if it has no samples. */
const struct probe *
probe_of(const struct load *ld, int no, const char *lib)
{
	const struct info	*in;
	size_t			 i;

	if ((in = info_of(ld, no)) == NULL)
		return NULL;
	for (i = 0; i < in->nprobes; i++)
		if (strcmp(in->probes[i].lib, lib) == 0)
			return in->probes[i].n > 0 ? &in->probes[i] : NULL;
	return NULL;
}

/*
 * Paired differences a - b per repetition of one round. With ne >= 0, only
 * pairs whose two batches both ended on a performance core, CPU ne or up.
 */
size_t
pairs(const struct round *r, int a, int b, int ne, double *out)
{
	const struct copy	*ca = &r->c[a], *cb = &r->c[b];
	size_t			 i, n = 0;

	for (i = 0; i < ca->cap; i++) {
		if (!ca->has[i])
			continue;
		if (i >= cb->cap || !cb->has[i])
			errx(1, "%s round %d: repetition %zu of %s has no %s",
			    r->run, r->no, i, copy_name[a], copy_name[b]);
		if (ne < 0 || (ca->cpu[i] >= ne && cb->cpu[i] >= ne))
			out[n++] = ca->ns[i] - cb->ns[i];
	}
	return n;
}

/* Share of the batches of a round that ended below CPU ne, or -1 without CPU numbers. */
double
eshare(const struct round *r, int ne)
{
	size_t	 i, all = 0, e = 0;
	int	 c;

	for (c = 0; c < NCOPIES; c++)
		for (i = 0; i < r->c[c].cap; i++)
			if (r->c[c].has[i] && r->c[c].cpu[i] >= 0) {
				all++;
				e += r->c[c].cpu[i] < ne;
			}
	return all ? (double)e / all : -1;
}

int
good_samples(const struct probe *p, int ne)
{
	int	 i, good = 0;

	for (i = 0; i < p->n; i++)
		good += p->cpu[i] >= ne && p->ghz[i] >= GATE_GHZ;
	return good;
}

int
is_clean(const struct key *k, const struct round *r, const struct load *ld, int ne)
{
	const struct probe	*p;
	double			 e;

	if ((p = probe_of(ld, r->no, k->lib)) == NULL || (e = eshare(r, ne)) < 0)
		return 0;
	return good_samples(p, ne) >= 6 && e <= ESHARE;
}

/* Control first, then seckey_verify, then the rest in the order read. */
static int
cmpkey(const void *x, const void *y)
{
	const struct key	*a = *(struct key *const *)x, *b = *(struct key *const *)y;
	int			 d;

	if ((d = (strcmp(a->lib, "ctl") != 0) - (strcmp(b->lib, "ctl") != 0)) != 0)
		return d;
	if ((d = (strcmp(a->target, "seckey_verify") != 0) -
	    (strcmp(b->target, "seckey_verify") != 0)) != 0)
		return d;
	return (a->seq > b->seq) - (a->seq < b->seq);
}

void
sort_keys(struct key **v, size_t n)
{
	qsort(v, n, sizeof(*v), cmpkey);
}

/* An upper bound on the values of one copy of one key, over all its rounds. */
size_t
max_reps(struct key *const *keys, size_t nkeys)
{
	size_t	 i, r, n, max = 0;
	int	 c;

	for (i = 0; i < nkeys; i++) {
		for (n = 0, r = 0; r < keys[i]->nrounds; r++)
			for (c = 0; c < NCOPIES; c++)
				n += keys[i]->rounds[r]->c[c].cap;
		if (n > max)
			max = n;
	}
	return max;
}
