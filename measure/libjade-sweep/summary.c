/* exports.tsv and summary.txt of a libjade sweep. */
#define _XOPEN_SOURCE 700	/* nftw */

#include <sys/stat.h>

#include <ctype.h>
#include <err.h>
#include <errno.h>
#include <ftw.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "util.h"

#define nitems(a)	(sizeof(a) / sizeof((a)[0]))

static const char *const checked[] = { "none16", "none8", "crf16", "crf8", "cr16" };
#define NCHECKED	nitems(checked)

static const struct {
	const char	*tier, *title;
} tiers[] = {
	{ "A", "implementations (src/<scheme>/avx2/sct/<set>, built by src/Makefile)" },
	{ "B", "test and building-block harnesses under src/ (no build file compiles them)" },
	{ "C", "EasyCrypt extraction harnesses under proofs/ (only jasmin2ec reads them)" },
	{ "control", "checker control program (boundary-control.jazz)" },
};

enum {
	TIER, ENTRY, EXPORT, MODE_BASE, WRITTEN_BASE, MMX_FUNCTIONS, EMMS_BASE,
	MODE_CRF16, EMMS_CRF16, MODE_SHIPPED, DEPTH_CHECKER, DEPTH_CALLDEPTH,
	DEPTH_BASE, DEPTH_SHIPPED, VERDICT,
	REASON = VERDICT + NCHECKED,
	EXTERNAL = REASON + NCHECKED,
	ZERO_DECLARED, ZERO_BASE, ZERO_SIZE, ZERO_BYTES, LAST_BASE, LAST_CRF16,
	ZERO_SHIPPED, NCOLS
};

static const char *const colnames[NCOLS] = {
	"tier", "entry", "export", "mode_base", "written_base", "mmx_functions",
	"emms_base", "mode_crf16", "emms_crf16", "mode_shipped", "depth_checker",
	"depth_calldepth", "depth_base", "depth_shipped",
	"none16", "none8", "crf16", "crf8", "cr16",
	"none16_reason", "none8_reason", "crf16_reason", "crf8_reason", "cr16_reason",
	"external", "zero_declared", "zero_base", "zero_size", "zero_bytes",
	"last_base", "last_crf16", "zero_shipped",
};

/* String keys in first-seen order, each with a value; a later put replaces it. */
struct map {
	char	**key;
	void	**val;
	size_t	  n;
};

struct entry {
	char	*tier, *name, *dir;
};

struct run {
	char	*rc, *sha, *n;
};

struct verdict {
	char	*result, *depth, *reason;	/* depth "None" if not printed */
};

struct mmx {
	char	*mode, *written, *functions, *emms, *external;
};

struct zero {
	char	*kind, *size, *bytes, *last;
};

struct native {
	char	*lib, *func, *input, *ret, *mode;
	int	 unexpected;
};

struct build {
	const char	*name;
	struct native	*v;
	size_t		 n;
	int		 present;
};

static const char	*out;
static struct entry	*entries;
static size_t		 nentries;
static struct map	 runs, verdicts, depths, mmx, zeros, writes, annot;
static struct build	 builds[] = {
	{ .name = "shipped" }, { .name = "base" }, { .name = "crf16" },
};
static char		***rows;
static size_t		 nrows;

static void *
get(const struct map *m, const char *key)
{
	size_t	 i;

	for (i = 0; i < m->n; i++)
		if (strcmp(m->key[i], key) == 0)
			return m->val[i];
	return NULL;
}

static void
put(struct map *m, const char *key, void *val)
{
	size_t	 i;

	for (i = 0; i < m->n; i++)
		if (strcmp(m->key[i], key) == 0) {
			m->val[i] = val;
			return;
		}
	m->key = xreallocarray(m->key, m->n + 1, sizeof(*m->key));
	m->val = xreallocarray(m->val, m->n + 1, sizeof(*m->val));
	m->key[m->n] = xstrdup(key);
	m->val[m->n++] = val;
}

/* "a\tb", or "a\tb\tc" if c is not NULL */
static char *
join(const char *a, const char *b, const char *c)
{
	size_t	 n = strlen(a) + strlen(b) + (c ? strlen(c) : 0) + 3;
	char	*s = xmalloc(n);

	if (c != NULL)
		snprintf(s, n, "%s\t%s\t%s", a, b, c);
	else
		snprintf(s, n, "%s\t%s", a, b);
	return s;
}

static char *
path(const char *dir, const char *file)
{
	size_t	 n = strlen(out) + strlen(dir) + strlen(file) + 3;
	char	*s = xmalloc(n);

	snprintf(s, n, "%s/%s/%s", out, dir, file);
	return s;
}

/* Splits s at tabs into f; returns the number of fields, or max + 1 if more. */
static size_t
fields(char *s, char **f, size_t max)
{
	size_t	 n;

	for (n = 0; s != NULL; n++) {
		if (n == max)
			return max + 1;
		f[n] = s;
		if ((s = strchr(s, '\t')) != NULL)
			*s++ = '\0';
	}
	return n;
}

static const char *
base(const char *f)
{
	const char	*s = strrchr(f, '/');

	return s != NULL ? s + 1 : f;
}

/* "entry\tvariant" of an assembly file entry.variant.s */
static char *
entry_variant(const char *f)
{
	char	*s = xstrdup(base(f)), *dot;

	if ((dot = strrchr(s, '.')) == NULL)
		errx(1, "%s: not entry.variant.s", f);
	*dot = '\0';
	if ((dot = strrchr(s, '.')) == NULL)
		errx(1, "%s: not entry.variant.s", f);
	*dot = '\t';
	return s;
}

/* Map key of an export: "entry\tvariant\texport". */
static char *
key(const char *file, int shipped, const char *export)
{
	const char	*b = base(file);
	char		*ev, *k;

	if (shipped)
		ev = join(xstrndup(b, strcspn(b, "_")), "shipped", NULL);
	else
		ev = entry_variant(file);
	k = join(ev, export, NULL);
	free(ev);
	return k;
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

static int
is_checked(const char *variant)
{
	size_t	 i;

	for (i = 0; i < NCHECKED; i++)
		if (strcmp(checked[i], variant) == 0)
			return 1;
	return 0;
}

static void
read_entries(void)
{
	char	**lines, *f[16];
	size_t	  n, i;

	lines = readlines(path(".", "entries.tsv"), &n);
	entries = xcalloc(n, sizeof(*entries));
	for (i = 0; i < n; i++) {
		if (fields(lines[i], f, nitems(f)) < 3)
			errx(1, "entries.tsv line %zu: too few fields", i + 1);
		entries[nentries++] = (struct entry){ f[0], f[1], f[2] };
	}
}

static const char *
tier_of(const char *entry)
{
	const char	*t = "";
	size_t		 i;

	for (i = 0; i < nentries; i++)
		if (strcmp(entries[i].name, entry) == 0)
			t = entries[i].tier;
	return t;
}

/* runs.tsv: entry, variant, exit status, seconds, sha256 or -, exports, command */
static void
read_runs(void)
{
	struct run	*r;
	char		**lines, *f[8];
	size_t		  n, i;

	lines = readlines(path("builds", "runs.tsv"), &n);
	for (i = 0; i < n; i++) {
		if (fields(lines[i], f, nitems(f)) != 7)
			errx(1, "runs.tsv line %zu: not 7 fields", i + 1);
		r = xmalloc(sizeof(*r));
		*r = (struct run){ f[2], f[4], f[5] };
		put(&runs, join(f[0], f[1], NULL), r);
	}
}

static const struct run *
run_of(const char *entry, const char *variant)
{
	return get(&runs, join(entry, variant, NULL));
}

static int
has_asm(const char *entry)
{
	const struct run	*r = run_of(entry, "base");

	return r != NULL && strcmp(r->sha, "-") != 0;
}

/* check-boundary: NAME PASS|FAIL[ (depth D, cap C)][: REASON] */
static int
parse_verdict(const char *line, char **name, struct verdict *v)
{
	const char	*s, *e;
	char		*p;

	if (strncmp(line, "check-boundary: ", 16) != 0)
		return 0;
	s = line + 16;
	if ((e = strchr(s, ' ')) == NULL || e == s)
		return 0;
	if (strncmp(e + 1, "PASS", 4) != 0 && strncmp(e + 1, "FAIL", 4) != 0)
		return 0;
	*name = xstrndup(s, e - s);
	v->result = xstrndup(e + 1, 4);
	v->depth = "None";
	v->reason = "";
	s = e + 5;
	if (strncmp(s, " (depth ", 8) == 0) {
		for (e = s + 8; isdigit((unsigned char)*e); e++)
			;
		if (e == s + 8 || strncmp(e, ", cap ", 6) != 0)
			return 0;
		v->depth = xstrndup(s + 8, e - s - 8);
		for (s = e + 6, e = s; isdigit((unsigned char)*e); e++)
			;
		if (e == s || *e != ')')
			return 0;
		s = e + 1;
	}
	if (strncmp(s, ": ", 2) == 0)
		v->reason = xstrdup(s + 2);
	else if (*s != '\0')
		return 0;
	while ((p = strstr(*name, "::")) != NULL)
		p[0] = p[1] = '_';
	return 1;
}

static void
read_verdicts(void)
{
	struct verdict	 v, *vp;
	char		**lines, *entry, *variant, *name, file[1024];
	size_t		  n, i, r;

	for (r = 0; r < runs.n; r++) {
		entry = xstrdup(runs.key[r]);
		variant = strchr(entry, '\t');
		*variant++ = '\0';
		if (!is_checked(variant))
			continue;
		snprintf(file, sizeof(file), "%s.%s.log", entry, variant);
		lines = readlines(path("builds", file), &n);
		for (i = 0; i < n; i++) {
			if (!parse_verdict(lines[i], &name, &v))
				continue;
			vp = xmalloc(sizeof(*vp));
			*vp = v;
			put(&verdicts, join(entry, variant, name), vp);
		}
	}
}

static const struct verdict *
verdict_of(const char *entry, const char *variant, const char *export)
{
	return get(&verdicts, join(entry, variant, export));
}

/* calldepth output: "# FILE", then "  EXPORT depth D[  INDIRECT]" */
static void
read_depths(const char *file, int shipped)
{
	char	**lines, *cur = NULL, name[1024], d[32], rest[64];
	size_t	  n, i;
	int	  k;

	lines = readlines(path("analysis", file), &n);
	for (i = 0; i < n; i++) {
		if (strncmp(lines[i], "# ", 2) == 0) {
			cur = trim(lines[i] + 2);
			continue;
		}
		if (cur == NULL || *cur == '\0' || !isspace((unsigned char)lines[i][0]))
			continue;
		k = sscanf(lines[i], " %1023s depth %31[0-9] %63s", name, d, rest);
		if (k < 2 || (k == 3 && strcmp(rest, "INDIRECT") != 0))
			continue;
		put(&depths, key(cur, shipped, name), xstrdup(d));
	}
}

static const char *
depth_of(const char *entry, const char *variant, const char *export)
{
	const char	*d = get(&depths, join(entry, variant, export));

	return d != NULL ? d : "-";
}

/* mmx-mode output, a header and 12 columns. */
static void
read_mmx(const char *file, int shipped)
{
	struct mmx	*m;
	char		**lines, *f[16];
	size_t		  n, i;

	lines = readlines(path("analysis", file), &n);
	for (i = 1; i < n; i++) {
		if (fields(lines[i], f, nitems(f)) != 12)
			errx(1, "%s line %zu: not 12 fields", file, i + 1);
		m = xmalloc(sizeof(*m));
		*m = (struct mmx){ f[2], f[4], f[11], f[6], f[7] };
		put(&mmx, key(f[0], shipped, f[1]), m);
	}
}

/* sweep-exits output, a header and 6 columns. */
static void
read_zeros(const char *file, int shipped)
{
	struct zero	*z;
	char		**lines, *f[8];
	size_t		  n, i;

	lines = readlines(path("analysis", file), &n);
	for (i = 1; i < n; i++) {
		if (fields(lines[i], f, nitems(f)) != 6)
			errx(1, "%s line %zu: not 6 fields", file, i + 1);
		z = xmalloc(sizeof(*z));
		*z = (struct zero){ f[2], f[3], f[4], f[5] };
		put(&zeros, key(f[0], shipped, f[1]), z);
	}
}

/* mmx-writes output after a "### FILE" line per file: "EXPORT: writes ..." */
static void
read_writes(void)
{
	char	**lines, *cur = NULL, *s, *colon, *regs;
	size_t	  n, i, k;
	int	  r, set;

	lines = readlines(path("analysis", "mmx_writes.base.txt"), &n);
	for (i = 0; i < n; i++) {
		if (strncmp(lines[i], "### ", 4) == 0) {
			cur = entry_variant(trim(lines[i] + 4));
			*strchr(cur, '\t') = '\0';
			continue;
		}
		s = trim(lines[i]);
		if (cur == NULL || (colon = strstr(s, ": writes ")) == NULL ||
		    strstr(colon, " functions)") == NULL)
			continue;
		*colon = '\0';
		for (set = 0, colon++; (colon = strstr(colon, "%mm")) != NULL; colon++)
			if (isdigit((unsigned char)colon[3]))
				set |= 1 << (colon[3] - '0');
		regs = xcalloc(1, 64);
		for (k = 0, r = 0; r < 10; r++)
			if (set & 1 << r)
				k += snprintf(regs + k, 64 - k, "%smm%d", k ? "," : "", r);
		put(&writes, join(cur, s, NULL), set ? regs : "-");
	}
}

/*
 * A line of x87_all: LIB FUNC INPUT ret=R [UNEXPECTED] FTW=XXXX abridged=XX
 * 1.5L*3.0L=V mm0-7 M (x87|MMX) mode
 */
static int
parse_native(char *line, struct native *nv)
{
	char	*s, *ret, *e;
	size_t	 n;

	for (n = strlen(line); n > 0 && isspace((unsigned char)line[n - 1]); )
		line[--n] = '\0';
	if (n < 8 || (strcmp(line + n - 8, "x87 mode") != 0 &&
	    strcmp(line + n - 8, "MMX mode") != 0))
		return 0;
	if ((ret = strstr(line, " ret=")) == NULL || strstr(ret, "FTW=") == NULL)
		return 0;
	nv->mode = xstrdup(line + n - 8);
	s = line;
	nv->lib = xstrndup(s, strcspn(s, " \t"));
	s += strcspn(s, " \t");
	s += strspn(s, " \t");
	nv->func = xstrndup(s, strcspn(s, " \t"));
	s += strcspn(s, " \t");
	s += strspn(s, " \t");
	for (e = ret; e > s && isspace((unsigned char)e[-1]); e--)
		;
	nv->input = xstrndup(s, e - s);
	ret += 5;
	nv->ret = xstrndup(ret, strcspn(ret, " \t"));
	nv->unexpected = strstr(ret, "UNEXPECTED") != NULL;
	return 1;
}

static void
read_native(void)
{
	struct build	*b;
	struct native	 nv;
	struct stat	 sb;
	char		**lines, file[32], *p;
	size_t		  n, i, k;

	for (k = 0; k < nitems(builds); k++) {
		b = &builds[k];
		snprintf(file, sizeof(file), "x87.%s.txt", b->name);
		if (stat(p = path("native", file), &sb) == -1)
			continue;
		lines = readlines(p, &n);
		for (i = 0; i < n; i++) {
			if (!parse_native(lines[i], &nv))
				continue;
			b->v = xreallocarray(b->v, b->n + 1, sizeof(*b->v));
			b->v[b->n++] = nv;
			b->present = 1;
		}
	}
}

static void
add_attribute(const char *export, const char *attr)
{
	struct map	*set;

	if ((set = get(&annot, export)) == NULL) {
		set = xcalloc(1, sizeof(*set));
		put(&annot, export, set);
	}
	put(set, attr, NULL);
}

/* Value of the first `name = "word` in s, or NULL. */
static char *
attribute(const char *s, const char *name)
{
	const char	*p, *e;
	size_t		 n = strlen(name);

	for (; (s = strstr(s, name)) != NULL; s++) {
		for (p = s + n; isspace((unsigned char)*p); p++)
			;
		if (*p++ != '=')
			continue;
		while (isspace((unsigned char)*p))
			p++;
		if (*p == '"')
			p++;
		for (e = p; isalnum((unsigned char)*e) || *e == '_'; e++)
			;
		if (e > p)
			return xstrndup(p, e - p);
	}
	return NULL;
}

static char *
slurp(const char *file)
{
	FILE	*fp;
	char	*buf;
	long	 n;

	if ((fp = fopen(file, "rb")) == NULL)
		err(1, "%s", file);
	if (fseek(fp, 0, SEEK_END) == -1 || (n = ftell(fp)) == -1)
		err(1, "%s", file);
	rewind(fp);
	buf = xmalloc(n + 1);
	if (fread(buf, 1, n, fp) != (size_t)n)
		err(1, "%s", file);
	buf[n] = '\0';
	fclose(fp);
	return buf;
}

/*
 * For each "export fn NAME" of a .jazz or .jinc file: the stackzero and
 * stackzerosize attributes between it and the end of the function before.
 */
static int
scan(const char *file, const struct stat *sb, int flag, struct FTW *ftw)
{
	const char	*s, *m, *start;
	char		*text, *head, *name, *z, *zs, *dir, attr[512];
	size_t		 n = strlen(file), i;

	(void)sb;
	(void)ftw;
	if (flag != FTW_F || n < 5 || (strcmp(file + n - 5, ".jazz") != 0 &&
	    strcmp(file + n - 5, ".jinc") != 0))
		return 0;
	dir = xstrndup(file, base(file) - file);
	if (strstr(dir, "/.git") != NULL)
		return 0;
	text = slurp(file);
	for (start = s = text; (s = strstr(s, "export")) != NULL; s++) {
		if (s > text && (isalnum((unsigned char)s[-1]) || s[-1] == '_'))
			continue;
		for (m = s + 6; isspace((unsigned char)*m); m++)
			;
		if (m == s + 6 || strncmp(m, "fn", 2) != 0 || !isspace((unsigned char)m[2]))
			continue;
		for (m += 2; isspace((unsigned char)*m); m++)
			;
		for (i = 0; isalnum((unsigned char)m[i]) || m[i] == '_'; i++)
			;
		if (i == 0)
			continue;
		name = xstrndup(m, i);
		head = xstrndup(start, s - start);
		for (i = strlen(head); i > 1 && !(head[i - 2] == '\n' && head[i - 1] == '}'); i--)
			;
		z = attribute(i > 1 ? head + i - 2 : head, "stackzero");
		zs = attribute(i > 1 ? head + i - 2 : head, "stackzerosize");
		if (z == NULL)
			snprintf(attr, sizeof(attr), "none");
		else
			snprintf(attr, sizeof(attr), "%s %s", z, zs ? zs : "default");
		add_attribute(name, attr);
		start = m + strlen(name);
		s = start - 1;
	}
	free(text);
	free(dir);
	return 0;
}

static const char *
declared(const char *export)
{
	struct map	*set = get(&annot, export);
	char		**v, *s;
	size_t		  i, len = 1;

	if (set == NULL)
		return "?";
	v = xcalloc(set->n, sizeof(*v));
	for (i = 0; i < set->n; i++) {
		v[i] = set->key[i];
		len += strlen(v[i]) + 1;
	}
	qsort(v, set->n, sizeof(*v), cmpstr);
	s = xcalloc(1, len);
	for (i = 0; i < set->n; i++) {
		if (i > 0)
			strcat(s, "/");
		strcat(s, v[i]);
	}
	return s;
}

static void
make_rows(void)
{
	const struct mmx	*m, *c, *sh;
	const struct zero	*z, *zc, *zs;
	const struct verdict	*v;
	char			**r, *k, *export;
	size_t			  e, i, j;

	rows = xcalloc(mmx.n + 1, sizeof(*rows));
	for (e = 0; e < nentries; e++) {
		if (!has_asm(entries[e].name))
			continue;
		k = join(entries[e].name, "base", NULL);
		for (i = 0; i < mmx.n; i++) {
			if (strncmp(mmx.key[i], k, strlen(k)) != 0 || mmx.key[i][strlen(k)] != '\t')
				continue;
			export = mmx.key[i] + strlen(k) + 1;
			m = mmx.val[i];
			c = get(&mmx, join(entries[e].name, "crf16", export));
			sh = get(&mmx, join(entries[e].name, "shipped", export));
			if ((z = get(&zeros, mmx.key[i])) == NULL)
				errx(1, "no zeroization row for %s", mmx.key[i]);
			zc = get(&zeros, join(entries[e].name, "crf16", export));
			zs = get(&zeros, join(entries[e].name, "shipped", export));
			v = verdict_of(entries[e].name, "crf16", export);

			r = xcalloc(NCOLS, sizeof(*r));
			r[TIER] = (char *)tier_of(entries[e].name);
			r[ENTRY] = entries[e].name;
			r[EXPORT] = export;
			r[MODE_BASE] = m->mode;
			r[WRITTEN_BASE] = m->written;
			r[MMX_FUNCTIONS] = m->functions;
			r[EMMS_BASE] = m->emms;
			r[MODE_CRF16] = c ? c->mode : "-";
			r[EMMS_CRF16] = c ? c->emms : "-";
			r[MODE_SHIPPED] = sh ? sh->mode : "-";
			r[DEPTH_CHECKER] = v ? v->depth : "-";
			r[DEPTH_CALLDEPTH] = (char *)depth_of(entries[e].name, "crf16", export);
			r[DEPTH_BASE] = (char *)depth_of(entries[e].name, "base", export);
			r[DEPTH_SHIPPED] = (char *)depth_of(entries[e].name, "shipped", export);
			for (j = 0; j < NCHECKED; j++) {
				v = verdict_of(entries[e].name, checked[j], export);
				r[VERDICT + j] = v ? v->result : "-";
				r[REASON + j] = v && *v->reason ? v->reason : "-";
			}
			r[EXTERNAL] = m->external;
			r[ZERO_DECLARED] = (char *)declared(export);
			r[ZERO_BASE] = z->kind;
			r[ZERO_SIZE] = z->size;
			r[ZERO_BYTES] = z->bytes;
			r[LAST_BASE] = z->last;
			r[LAST_CRF16] = zc ? zc->last : "-";
			r[ZERO_SHIPPED] = zs ? zs->kind : "-";
			rows[nrows++] = r;
		}
	}
}

static void
write_exports(void)
{
	FILE	*fp;
	size_t	 i, j;

	if ((fp = fopen(path(".", "exports.tsv"), "w")) == NULL)
		err(1, "exports.tsv");
	for (j = 0; j < NCOLS; j++)
		fprintf(fp, "%s%s", j ? "\t" : "", colnames[j]);
	fputc('\n', fp);
	for (i = 0; i < nrows; i++) {
		for (j = 0; j < NCOLS; j++)
			fprintf(fp, "%s%s", j ? "\t" : "", rows[i][j]);
		fputc('\n', fp);
	}
	if (fclose(fp) == EOF)
		err(1, "exports.tsv");
}

static int
is_number(const char *s)
{
	if (*s == '\0')
		return 0;
	for (; *s != '\0'; s++)
		if (!isdigit((unsigned char)*s))
			return 0;
	return 1;
}

static int
same_asm(const char *entry, const char *a, const char *b)
{
	const struct run	*x = run_of(entry, a), *y = run_of(entry, b);

	return x != NULL && y != NULL && strcmp(x->sha, "-") != 0 &&
	    strcmp(x->sha, y->sha) == 0;
}

/* Counts of distinct strings, printed sorted as "S x N" or "S: N". */
static void
print_counts(FILE *fp, struct map *m, const char *fmt)
{
	char	**v;
	size_t	  i, j;

	v = xcalloc(m->n, sizeof(*v));
	for (i = 0; i < m->n; i++)
		v[i] = m->key[i];
	qsort(v, m->n, sizeof(*v), cmpstr);
	for (i = 0; i < m->n; i++) {
		for (j = 0; strcmp(m->key[j], v[i]) != 0; j++)
			;
		fprintf(fp, fmt, i ? ", " : "", v[i], (int)(size_t)m->val[j]);
	}
}

static void
count(struct map *m, const char *s)
{
	put(m, s, (void *)((size_t)get(m, s) + 1));
}

/* "KIND SIZE" without the " -" of an unknown size or kind. */
static void
zero_label(char *buf, size_t len, const char *kind, const char *size)
{
	char	 t[1024], *s, *d;

	snprintf(t, sizeof(t), "%s %s", kind, size);
	for (s = t, d = buf; *s != '\0' && d < buf + len - 1; )
		if (s[0] == ' ' && s[1] == '-')
			s += 2;
		else
			*d++ = *s++;
	*d = '\0';
}

static int
mode_in(const char *mode, int some)
{
	return strcmp(mode, "MMX") == 0 || (some && strcmp(mode, "both") == 0);
}

/* "  FAIL VARIANT: N x REASON", sorted by variant and reason. */
static void
print_reasons(FILE *fp, struct map *m)
{
	char	**v, *tab;
	size_t	  i;

	v = xcalloc(m->n, sizeof(*v));
	for (i = 0; i < m->n; i++)
		v[i] = m->key[i];
	qsort(v, m->n, sizeof(*v), cmpstr);
	for (i = 0; i < m->n; i++) {
		tab = strchr(v[i], '\t');
		fprintf(fp, "  FAIL %.*s: %d x %s\n", (int)(tab - v[i]), v[i],
		    (int)(size_t)get(m, v[i]), tab + 1);
	}
}

static void
summary_builds(FILE *fp)
{
	struct map	 noexp = { 0 };
	const struct run *r;
	char		**lines, **bad, *ev, *v, file[1024], *last;
	size_t		  n, nbad = 0, i, j;

	bad = xcalloc(runs.n + 1, sizeof(*bad));
	for (i = 0; i < runs.n; i++)
		if (strcmp(((struct run *)runs.val[i])->sha, "-") == 0)
			bad[nbad++] = runs.key[i];
	qsort(bad, nbad, sizeof(*bad), cmpstr);
	fprintf(fp, "## builds\n");
	fprintf(fp, "%zu jasminc runs, %zu wrote assembly, %zu did not\n", runs.n,
	    runs.n - nbad, nbad);
	for (i = 0; i < nbad; i++) {
		ev = xstrdup(bad[i]);
		v = strchr(ev, '\t');
		*v++ = '\0';
		r = run_of(ev, v);
		snprintf(file, sizeof(file), "%s.%s.log", ev, v);
		lines = readlines(path("builds", file), &n);
		for (last = "", j = 0; j < n; j++)
			if (*trim(lines[j]) != '\0')
				last = trim(lines[j]);
		fprintf(fp, "  no assembly: %s %s exit %s: %.160s\n", ev, v, r->rc, last);
	}
	for (i = 0; i < runs.n; i++)
		if (strcmp(((struct run *)runs.val[i])->n, "0") == 0) {
			ev = xstrdup(runs.key[i]);
			*strchr(ev, '\t') = '\0';
			put(&noexp, ev, NULL);
		}
	qsort(noexp.key, noexp.n, sizeof(*noexp.key), cmpstr);
	for (i = 0; i < noexp.n; i++)
		fprintf(fp, "  no export in the assembly of %s\n", noexp.key[i]);
	fprintf(fp, "\n");
}

static void
summary_tier(FILE *fp, const char *t, const char *title)
{
	static const struct {
		const char	*name;
		const char	*modes[2];
	} sel[] = {
		{ "MMX on every path", { "MMX" } },
		{ "MMX on some path", { "MMX", "both" } },
		{ "x87 on every path", { "x87" } },
		{ "unknown", { "unknown" } },
	};
	struct map	 ext, zs, reasons, dd, withasm;
	char		**r, buf[1024], *ds, *p;
	size_t		  e, i, j, k, nes = 0, ntrs = 0, ner;
	int		  must, may, crf, dmax, np, nf, nn, nb, nc;

	for (e = 0; e < nentries; e++)
		nes += strcmp(entries[e].tier, t) == 0;
	if (nes == 0)
		return;
	fprintf(fp, "## tier %s: %s\n", t, title);
	fprintf(fp, "entry | exports | MMX at ret (base): every path / some path | MMX at"
	    " ret (crf16) | depth max (per export) | none16 | none8 | crf16 | crf8 |"
	    " cr16 | external calls | zeroization (base)\n");
	memset(&withasm, 0, sizeof(withasm));
	for (e = 0; e < nentries; e++) {
		if (strcmp(entries[e].tier, t) != 0)
			continue;
		memset(&ext, 0, sizeof(ext));
		memset(&zs, 0, sizeof(zs));
		must = may = crf = 0;
		dmax = -1;
		ds = xcalloc(1, 1);
		for (ner = 0, i = 0; i < nrows; i++) {
			r = rows[i];
			if (strcmp(r[ENTRY], entries[e].name) != 0)
				continue;
			ner++;
			must += strcmp(r[MODE_BASE], "MMX") == 0;
			may += mode_in(r[MODE_BASE], 1);
			crf += mode_in(r[MODE_CRF16], 1);
			if (is_number(r[DEPTH_CALLDEPTH]) && atoi(r[DEPTH_CALLDEPTH]) > dmax)
				dmax = atoi(r[DEPTH_CALLDEPTH]);
			p = xmalloc(strlen(ds) + strlen(r[DEPTH_CALLDEPTH]) + 2);
			sprintf(p, "%s%s%s", ds, *ds ? "," : "", r[DEPTH_CALLDEPTH]);
			ds = p;
			if (strcmp(r[EXTERNAL], "-") != 0)
				put(&ext, r[EXTERNAL], NULL);
			zero_label(buf, sizeof(buf), r[ZERO_BASE], r[ZERO_SIZE]);
			count(&zs, buf);
		}
		if (ner == 0) {
			fprintf(fp, "%s | no assembly or no export\n", entries[e].name);
			continue;
		}
		if (dmax < 0)
			fprintf(fp, "%s | %zu | %d / %d | %d | - (%s)", entries[e].name, ner,
			    must, may, crf, ds);
		else
			fprintf(fp, "%s | %zu | %d / %d | %d | %d (%s)", entries[e].name, ner,
			    must, may, crf, dmax, ds);
		for (j = 0; j < NCHECKED; j++) {
			for (np = nf = 0, i = 0; i < nrows; i++)
				if (strcmp(rows[i][ENTRY], entries[e].name) == 0) {
					np += strcmp(rows[i][VERDICT + j], "PASS") == 0;
					nf += strcmp(rows[i][VERDICT + j], "FAIL") == 0;
				}
			fprintf(fp, " | %dP/%dF", np, nf);
		}
		qsort(ext.key, ext.n, sizeof(*ext.key), cmpstr);
		fprintf(fp, " | ");
		for (i = 0; i < ext.n; i++)
			fprintf(fp, "%s%s", i ? "," : "", ext.key[i]);
		fprintf(fp, "%s | ", ext.n ? "" : "none");
		print_counts(fp, &zs, "%s%s x%d");
		fprintf(fp, "\n");
	}

	memset(&reasons, 0, sizeof(reasons));
	memset(&dd, 0, sizeof(dd));
	for (i = 0; i < nrows; i++) {
		r = rows[i];
		if (strcmp(r[TIER], t) != 0)
			continue;
		ntrs++;
		put(&withasm, r[ENTRY], NULL);
		count(&dd, r[DEPTH_CALLDEPTH]);
		for (j = 0; j < NCHECKED; j++)
			if (strcmp(r[VERDICT + j], "FAIL") == 0)
				count(&reasons, join(checked[j], r[REASON + j], NULL));
	}
	fprintf(fp, "\n### tier %s totals\n", t);
	fprintf(fp, "  entry points %zu, with assembly %zu, export builds %zu\n", nes,
	    withasm.n, ntrs);
	for (k = 0; k < nitems(sel); k++) {
		for (nb = nc = 0, i = 0; i < nrows; i++) {
			if (strcmp(rows[i][TIER], t) != 0)
				continue;
			for (j = 0; j < 2 && sel[k].modes[j] != NULL; j++) {
				nb += strcmp(rows[i][MODE_BASE], sel[k].modes[j]) == 0;
				nc += strcmp(rows[i][MODE_CRF16], sel[k].modes[j]) == 0;
			}
		}
		fprintf(fp, "  base: %s: %d; crf16: %d\n", sel[k].name, nb, nc);
	}
	for (j = 0; j < NCHECKED; j++) {
		for (np = nf = nn = 0, i = 0; i < nrows; i++) {
			if (strcmp(rows[i][TIER], t) != 0)
				continue;
			np += strcmp(rows[i][VERDICT + j], "PASS") == 0;
			nf += strcmp(rows[i][VERDICT + j], "FAIL") == 0;
			nn += strcmp(rows[i][VERDICT + j], "-") == 0;
		}
		fprintf(fp, "  %-6s PASS %d FAIL %d none %d\n", checked[j], np, nf, nn);
	}
	print_reasons(fp, &reasons);
	fprintf(fp, "  depth (calldepth, crf16): ");
	print_counts(fp, &dd, "%s%s: %d");
	fprintf(fp, "\n\n");
}

static char	*notes[64];
static size_t	 nnotes;

static void
note(const char *fmt, ...)
{
	va_list	 ap;
	char	 buf[2048];

	va_start(ap, fmt);
	vsnprintf(buf, sizeof(buf), fmt, ap);
	va_end(ap);
	if (nnotes < nitems(notes))
		notes[nnotes++] = xstrdup(buf);
}

/* A verdict key "entry\tvariant\texport" of this entry and variant. */
static int
key_has(const char *k, const char *entry, const char *variant)
{
	size_t	 ne = strlen(entry), nv = strlen(variant);

	return strncmp(k, entry, ne) == 0 && k[ne] == '\t' &&
	    strncmp(k + ne + 1, variant, nv) == 0 && k[ne + 1 + nv] == '\t';
}

static void
summary_consistency(FILE *fp)
{
	static const char *const pairs[][2] = {
		{ "none16", "base" }, { "none8", "base" }, { "crf8", "crf16" }, { "host", "base" },
	};
	const char	 *w, *e;
	char		**r, zb[1024];
	size_t		  i, k, j, ner, nv;

	fprintf(fp, "## consistency\n");
	for (i = 0; i < nentries; i++) {
		e = entries[i].name;
		if (!has_asm(e))
			continue;
		nnotes = 0;
		for (k = 0; k < nitems(pairs); k++) {
			if (k == 3 && strcmp(entries[i].tier, "A") != 0)
				continue;
			if (!same_asm(e, pairs[k][0], pairs[k][1]))
				note("%s != %s", pairs[k][0], pairs[k][1]);
		}
		for (ner = 0, j = 0; j < nrows; j++) {
			r = rows[j];
			if (strcmp(r[ENTRY], e) != 0)
				continue;
			ner++;
			if (strcmp(r[DEPTH_CHECKER], r[DEPTH_CALLDEPTH]) != 0)
				note("depth %s: checker %s calldepth %s", r[EXPORT],
				    r[DEPTH_CHECKER], r[DEPTH_CALLDEPTH]);
			if (strcmp(r[DEPTH_BASE], r[DEPTH_CALLDEPTH]) != 0)
				note("depth %s: base %s crf16 %s", r[EXPORT], r[DEPTH_BASE],
				    r[DEPTH_CALLDEPTH]);
			w = get(&writes, join(e, r[EXPORT], NULL));
			if (w == NULL || strcmp(w, r[WRITTEN_BASE]) != 0)
				note("written %s: mmx-mode %s mmx-writes %s", r[EXPORT],
				    r[WRITTEN_BASE], w ? w : "none");
			snprintf(zb, sizeof(zb), "%s %s", r[ZERO_BASE], r[ZERO_SIZE]);
			if (strcmp(r[ZERO_DECLARED], "none") != 0 && strcmp(r[ZERO_DECLARED], zb) != 0)
				note("zeroization %s: declared %s emitted %s", r[EXPORT],
				    r[ZERO_DECLARED], zb);
			if (strcmp(r[ZERO_DECLARED], "none") == 0 && strcmp(r[ZERO_BASE], "none") != 0)
				note("zeroization %s: none declared, %s emitted", r[EXPORT],
				    r[ZERO_BASE]);
		}
		for (k = 0; k < NCHECKED; k++) {
			for (nv = 0, j = 0; j < verdicts.n; j++)
				nv += key_has(verdicts.key[j], e, checked[k]);
			if (nv != ner)
				note("%s: %zu verdicts for %zu exports", checked[k], nv, ner);
		}
		fprintf(fp, "  %s: ", e);
		for (j = 0; j < nnotes; j++)
			fprintf(fp, "%s%s", j ? "; " : "", notes[j]);
		fprintf(fp, "%s\n", nnotes ? "" : "ok");
	}
	fprintf(fp, "  (ok: base, none16 and none8 assembly equal; crf16 and crf8 equal;"
	    " for tier A host equals base; checker and calldepth depths equal, base and"
	    " crf16 depths equal; mmx-mode and mmx-writes find the same written MMX"
	    " registers; zeroization emitted as declared; one verdict per export)\n\n");
}

static void
summary_native(FILE *fp)
{
	const struct native	*v;
	size_t			 k, i, real, mreal, valid, mvalid, unexp, nx;

	for (k = 0; k < nitems(builds) && !builds[k].present; k++)
		;
	if (k == nitems(builds))
		return;
	fprintf(fp, "## native x87 test (x87_all)\n");
	for (k = 0; k < nitems(builds); k++) {
		if (!builds[k].present)
			continue;
		real = mreal = valid = mvalid = unexp = 0;
		for (i = 0; i < builds[k].n; i++) {
			v = &builds[k].v[i];
			if (strcmp(v->lib, "control") == 0)
				continue;
			real++;
			mreal += strcmp(v->mode, "MMX mode") == 0;
			unexp += v->unexpected;
			if (strcmp(v->input, "valid") == 0) {
				valid++;
				mvalid += strcmp(v->mode, "MMX mode") == 0;
			}
		}
		fprintf(fp, "  %s: %zu calls, %zu in MMX mode; valid inputs: %zu calls, %zu"
		    " in MMX mode; unexpected results %zu\n", builds[k].name, real, mreal,
		    valid, mvalid, unexp);
		for (i = 0; i < builds[k].n; i++) {
			v = &builds[k].v[i];
			if (strcmp(v->lib, "control") == 0)
				fprintf(fp, "    control %s (%s): %s\n", v->func, v->input, v->mode);
		}
		for (i = 0; i < builds[k].n; i++) {
			v = &builds[k].v[i];
			if (strcmp(v->lib, "control") != 0 && strcmp(v->input, "valid") != 0)
				fprintf(fp, "    %s %s (%s): ret %s, %s\n", v->lib, v->func,
				    v->input, v->ret, v->mode);
		}
		fprintf(fp, "    valid inputs, x87 mode: ");
		for (nx = 0, i = 0; i < builds[k].n; i++) {
			v = &builds[k].v[i];
			if (strcmp(v->lib, "control") != 0 && strcmp(v->input, "valid") == 0 &&
			    strcmp(v->mode, "x87 mode") == 0)
				fprintf(fp, "%s%s %s", nx++ ? ", " : "", v->lib, v->func);
		}
		fprintf(fp, "%s\n", nx ? "" : "none");
	}
}

int
main(int argc, char *argv[])
{
	FILE		*fp;
	char		*text, *roots[256], *t;
	size_t		 len, i, j, nroots = 0, n;

	if (argc != 3) {
		fprintf(stderr, "usage: sweep-summary out libjade\n");
		return 1;
	}
	out = argv[1];
	read_entries();
	read_runs();
	read_verdicts();
	read_depths("calldepth.base.txt", 0);
	read_depths("calldepth.crf16.txt", 0);
	read_mmx("mmx.base.tsv", 0);
	read_mmx("mmx.crf16.tsv", 0);
	read_zeros("exits.base.tsv", 0);
	read_zeros("exits.crf16.tsv", 0);
	read_mmx("mmx.shipped.tsv", 1);
	read_zeros("exits.shipped.tsv", 1);
	read_depths("calldepth.shipped.txt", 1);
	read_writes();
	read_native();

	/* LIBJADE, and the folder of each entry point outside it. */
	roots[nroots++] = argv[2];
	n = strlen(argv[2]);
	for (i = 0; i < nentries && nroots < nitems(roots); i++) {
		if (strncmp(entries[i].dir, argv[2], n) == 0)
			continue;
		for (j = 0; j < nroots && strcmp(roots[j], entries[i].dir) != 0; j++)
			;
		if (j == nroots)
			roots[nroots++] = entries[i].dir;
	}
	for (i = 0; i < nroots; i++)
		if (nftw(roots[i], scan, 16, FTW_PHYS) == -1 && errno != ENOENT)
			err(1, "%s", roots[i]);

	make_rows();
	write_exports();

	if ((fp = open_memstream(&text, &len)) == NULL)
		err(1, "open_memstream");
	fprintf(fp, "# formosa-libjade 408898d7 sweep: summary (from sweep-summary;"
	    " per-export rows in exports.tsv)\n\n");
	summary_builds(fp);
	for (i = 0; i < nitems(tiers); i++)
		summary_tier(fp, tiers[i].tier, tiers[i].title);
	summary_consistency(fp);
	summary_native(fp);
	fclose(fp);

	if ((fp = fopen(t = path(".", "summary.txt"), "w")) == NULL)
		err(1, "%s", t);
	fwrite(text, 1, len, fp);
	if (fclose(fp) == EOF)
		err(1, "%s", t);
	fwrite(text, 1, len, stdout);
	return 0;
}
