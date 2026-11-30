/* Stack zeroization and last instruction at the exit of each export. */
#include <ctype.h>
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "util.h"

struct line {
	char	 *label;	/* or NULL for an instruction */
	char	 *mn;
	char	**ops;
	size_t	  nops;
	char	 *text;
};

static char	**starts;
static size_t	  nstarts;

static int
is_start(const char *name)
{
	size_t	 i;

	for (i = 0; i < nstarts; i++)
		if (strcmp(starts[i], name) == 0)
			return 1;
	return 0;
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

/* Splits text into mnemonic and operands, at commas outside parentheses. */
static void
parse(char *text, struct line *l)
{
	char	*s, *op, *copy;
	int	 depth = 0;

	l->label = NULL;
	l->text = xstrdup(text);
	for (s = text; *s != '\0' && !isspace((unsigned char)*s); s++)
		;
	l->mn = xstrndup(text, s - text);
	l->ops = NULL;
	l->nops = 0;
	while (isspace((unsigned char)*s))
		s++;
	for (op = s; ; s++) {
		if (*s == '(')
			depth++;
		else if (*s == ')')
			depth--;
		if (*s != '\0' && (*s != ',' || depth != 0))
			continue;
		copy = trim(xstrndup(op, s - op));
		if (*s == ',' || *copy != '\0') {
			l->ops = xreallocarray(l->ops, l->nops + 1, sizeof(*l->ops));
			l->ops[l->nops++] = copy;
		}
		if (*s == '\0')
			break;
		op = s + 1;
	}
}

static int
is_size_of(const char *line, const char *name)
{
	size_t	 n = strlen(name);

	while (isspace((unsigned char)*line))
		line++;
	if (strncmp(line, ".size", 5) != 0 || !isspace((unsigned char)line[5]))
		return 0;
	for (line += 5; isspace((unsigned char)*line); line++)
		;
	return strncmp(line, name, n) == 0 &&
	    !isalnum((unsigned char)line[n]) && line[n] != '_';
}

/* Labels and instructions of an export, without directives. */
static struct line *
body(char **src, size_t n, const char *export, size_t *np)
{
	struct line	*b = NULL;
	char		*line, *name, *s;
	size_t		 i, nb = 0;
	int		 on = 0;

	for (i = 0; i < n; i++) {
		line = xstrdup(src[i]);
		if ((s = strstr(line, "//")) != NULL)
			*s = '\0';
		for (s = line + strlen(line); s > line && isspace((unsigned char)s[-1]); s--)
			;
		*s = '\0';
		if (!on) {
			on = strncmp(line, export, strlen(export)) == 0 &&
			    strcmp(line + strlen(export), ":") == 0;
			continue;
		}
		if (is_size_of(line, export))
			break;
		name = label(line);
		if (name != NULL && is_start(name))
			break;
		b = xreallocarray(b, nb + 1, sizeof(*b));
		if (name != NULL) {
			memset(&b[nb], 0, sizeof(*b));
			b[nb++].label = name;
			continue;
		}
		s = trim(line);
		if (*s != '\0' && *s != '.')
			parse(s, &b[nb++]);
	}
	*np = nb;
	return b;
}

static int
is_mov(const struct line *l)
{
	return l->mn != NULL && (strncmp(l->mn, "mov", 3) == 0 ||
	    strncmp(l->mn, "vmov", 4) == 0) && l->nops == 2;
}

/* (%rsp,%r<word>) */
static int
indexed(const char *op)
{
	const char	*s;

	if (strncmp(op, "(%rsp,%r", 8) != 0)
		return 0;
	for (s = op + 8; isalnum((unsigned char)*s) || *s == '_'; s++)
		;
	return s > op + 8 && strcmp(s, ")") == 0;
}

/* [-][digits](%rsp) */
static int
offset(const char *op)
{
	if (*op == '-')
		op++;
	while (isdigit((unsigned char)*op))
		op++;
	return strcmp(op, "(%rsp)") == 0;
}

static const char *
store_size(const struct line *l)
{
	const char	*src = l->ops[0];
	size_t		 n = strlen(l->mn);

	if (strncmp(src, "%ymm", 4) == 0)
		return "u256";
	if (strncmp(src, "%xmm", 4) == 0)
		return "u128";
	if (*src == '$' && strncmp(l->mn, "mov", 3) == 0)
		switch (l->mn[n - 1]) {
		case 'b':
			return "u8";
		case 'w':
			return "u16";
		case 'l':
			return "u32";
		case 'q':
			return "u64";
		}
	return "?";
}

static int
width(const char *size)
{
	return strcmp(size, "u8") == 0 ? 1 : strcmp(size, "u16") == 0 ? 2 :
	    strcmp(size, "u32") == 0 ? 4 : strcmp(size, "u64") == 0 ? 8 :
	    strcmp(size, "u128") == 0 ? 16 : strcmp(size, "u256") == 0 ? 32 : 0;
}

/* s with each run of blanks made one space, and no blank at either end. */
static char *
squeeze(const char *s)
{
	char	*t, *p;

	p = t = xstrdup(s);
	for (; *s != '\0'; s++)
		if (!isspace((unsigned char)*s))
			*p++ = *s;
		else if (p > t && p[-1] != ' ')
			*p++ = ' ';
	if (p > t && p[-1] == ' ')
		p--;
	*p = '\0';
	return t;
}

static int
is_insn(const struct line *l)
{
	return l->mn != NULL;
}

static void
classify(const char *path, const char *export, struct line *b, size_t nb)
{
	const char	*sz, *count = "-", *last;
	char		 buf[32];
	size_t		 i, j, k = 0, r = 0, head = 0, run, first;
	int		 found, fence;

	for (found = 0, i = 0; i < nb; i++)
		if (is_insn(&b[i]) && (strcmp(b[i].mn, "ret") == 0 || strcmp(b[i].mn, "retq") == 0)) {
			r = i;
			found = 1;
		}
	if (!found) {
		printf("%s\t%s\tnoret\t-\t-\t-\n", path, export);
		return;
	}

	last = "-";
	for (i = r; i-- > 0; )
		if (is_insn(&b[i])) {
			last = squeeze(b[i].text);
			break;
		}

	for (found = 0, i = 0; i < r; i++)
		if (is_insn(&b[i]) && strcmp(b[i].mn, "movq") == 0 && b[i].nops == 2 &&
		    strcmp(b[i].ops[1], "%rsp") == 0 && strncmp(b[i].ops[0], "%r", 2) == 0) {
			k = i;
			found = 1;
		}
	if (!found) {
		printf("%s\t%s\tnone\t-\t-\t%s\n", path, export, last);
		return;
	}
	for (i = k + 1; i < r && !is_insn(&b[i]); i++)
		;
	fence = i < r && strcmp(b[i].mn, "lfence") == 0;

	for (found = 0, j = k; !found && j-- > 0; )
		found = is_insn(&b[j]);
	if (found && b[j].mn[0] == 'j' && strcmp(b[j].mn, "jmp") != 0) {
		if (b[j].nops == 0)
			errx(1, "%s: %s without a target", path, b[j].mn);
		for (found = 0, i = 0; i < j; i++)
			if (b[i].label != NULL && strcmp(b[i].label, b[j].ops[0]) == 0) {
				head = i;
				found = 1;
			}
		for (i = found ? head + 1 : j; i < j; i++)
			if (is_insn(&b[i]) && is_mov(&b[i]) && indexed(b[i].ops[1]))
				break;
		if (found && i < j) {
			sz = store_size(&b[i]);
			for (i = head; i-- > 0; )
				if (is_insn(&b[i]) && strcmp(b[i].mn, "movq") == 0 &&
				    b[i].nops == 2 && strcmp(b[i].ops[1], "%rdi") == 0 && b[i].ops[0][0] == '$') {
					count = b[i].ops[0] + 1;
					break;
				}
			printf("%s\t%s\t%s\t%s\t%s\t%s\n", path, export,
			    fence ? "loopSCT" : "loop", sz, count, last);
			return;
		}
	}

	/* A run of stores to N(%rsp) right before the restore. */
	for (run = 0, first = k, i = k; i-- > 0; ) {
		if (!is_insn(&b[i]))
			continue;
		if (!is_mov(&b[i]) || !offset(b[i].ops[1]))
			break;
		if (run++ == 0)
			first = i;
	}
	if (run > 0) {
		sz = store_size(&b[first]);
		if (width(sz) > 0) {
			snprintf(buf, sizeof(buf), "%zu", run * width(sz));
			count = buf;
		}
		printf("%s\t%s\t%s\t%s\t%s\t%s\n", path, export,
		    fence ? "unrolled+lfence" : "unrolled", sz, count, last);
		return;
	}
	printf("%s\t%s\tnone\t-\t-\t%s\n", path, export, last);
}

/* Target of `call L` or `callq L`. */
static char *
call(const char *s)
{
	const char	*e, *end;

	if (!isspace((unsigned char)*s))
		return NULL;
	while (isspace((unsigned char)*s))
		s++;
	if (strncmp(s, "callq", 5) == 0)
		s += 5;
	else if (strncmp(s, "call", 4) == 0)
		s += 4;
	else
		return NULL;
	if (!isspace((unsigned char)*s))
		return NULL;
	while (isspace((unsigned char)*s))
		s++;
	if (!symchar((unsigned char)*s) || isdigit((unsigned char)*s))
		return NULL;
	for (end = s; symchar((unsigned char)*end); end++)
		;
	for (e = end; isspace((unsigned char)*e); e++)
		;
	return *e == '\0' ? xstrndup(s, end - s) : NULL;
}

int
main(int argc, char *argv[])
{
	struct line	 *b;
	char		**src, **exports, *name;
	size_t		  n, nb, nexports, i;
	int		  a;

	if (argc < 2) {
		fprintf(stderr, "usage: sweep-exits file.s ...\n");
		return 1;
	}
	printf("file\texport\tzeroization\tsize\tbytes\tlast\n");
	for (a = 1; a < argc; a++) {
		src = readlines(argv[a], &n);
		exports = NULL;
		nexports = nstarts = 0;
		for (i = 0; i < n; i++)
			if ((name = globl(src[i])) != NULL) {
				exports = xreallocarray(exports, nexports + 1, sizeof(*exports));
				exports[nexports++] = name;
				starts = xreallocarray(starts, nstarts + 1, sizeof(*starts));
				starts[nstarts++] = name;
			}
		for (i = 0; i < n; i++)
			if ((name = call(src[i])) != NULL) {
				starts = xreallocarray(starts, nstarts + 1, sizeof(*starts));
				starts[nstarts++] = name;
			}
		for (i = 0; i < nexports; i++) {
			b = body(src, n, exports[i], &nb);
			classify(argv[a], exports[i], b, nb);
		}
	}
	return 0;
}
