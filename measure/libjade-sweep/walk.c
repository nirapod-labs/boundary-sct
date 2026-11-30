/* Control flow of x86-64 assembly text, in x87 or MMX mode. */
#include <ctype.h>
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "util.h"
#include "walk.h"

const char *const mode_name[NMODES] = { "MMX", "unknown", "x87" };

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

/* Operands of an AT&T instruction, split at commas outside parentheses. */
static void
operands(char *s, struct insn *in)
{
	char	*op, *copy;
	int	 depth = 0;

	for (op = s; ; s++) {
		if (*s == '(')
			depth++;
		else if (*s == ')')
			depth--;
		if (*s != '\0' && (*s != ',' || depth != 0))
			continue;
		copy = trim(xstrndup(op, s - op));
		if (*s == ',' || *copy != '\0') {
			in->ops = xreallocarray(in->ops, in->nops + 1, sizeof(*in->ops));
			in->ops[in->nops++] = copy;
		}
		if (*s == '\0')
			break;
		op = s + 1;
	}
}

long
asm_label(const struct prog *a, const char *name)
{
	size_t	 i;

	for (i = 0; i < a->nlabels; i++)
		if (strcmp(a->labels[i].name, name) == 0)
			return i;
	return -1;
}

void
asm_read(struct prog *a, const char *path)
{
	struct insn	*in;
	char		**lines, *line, *s, *name;
	size_t		 n, i, m;
	long		 l;

	memset(a, 0, sizeof(*a));
	a->path = path;
	lines = readlines(path, &n);
	for (i = 0; i < n; i++) {
		line = lines[i];
		if ((s = strstr(line, "//")) != NULL)	/* Jasmin prints // comments */
			*s = '\0';
		if ((name = globl(line)) != NULL) {
			a->exports = xreallocarray(a->exports, a->nexports + 1,
			    sizeof(*a->exports));
			a->exports[a->nexports++] = name;
			continue;
		}
		if ((name = label(line)) != NULL) {
			line += strlen(name) + 1;
			if ((l = asm_label(a, name)) < 0) {
				a->labels = xreallocarray(a->labels, a->nlabels + 1,
				    sizeof(*a->labels));
				memset(&a->labels[a->nlabels], 0, sizeof(*a->labels));
				a->labels[a->nlabels].name = name;
				for (m = 0; m < NMODES; m++)
					a->labels[a->nlabels].memo[m] = -1;
				l = a->nlabels++;
			}
			a->labels[l].pos = a->ninsns;
		}
		s = trim(line);
		if (*s == '\0' || *s == '.')
			continue;
		a->insns = xreallocarray(a->insns, a->ninsns + 1, sizeof(*a->insns));
		in = &a->insns[a->ninsns++];
		memset(in, 0, sizeof(*in));
		in->line = i + 1;
		for (line = s; *s != '\0' && !isspace((unsigned char)*s); s++)
			;
		in->mn = xstrndup(line, s - line);
		while (isspace((unsigned char)*s))
			s++;
		if (*s != '\0')
			operands(s, in);
	}
}

/* A conditional jump: j and one to four lowercase letters, other than jmp. */
static int
is_jcc(const char *mn)
{
	size_t	 n;

	if (mn[0] != 'j' || strncmp(mn + 1, "mp", 2) == 0)
		return 0;
	for (n = 1; islower((unsigned char)mn[n]); n++)
		;
	return mn[n] == '\0' && n >= 2 && n <= 5;
}

static const char *
target(struct prog *a, size_t p)
{
	if (a->insns[p].nops == 0)
		errx(1, "%s: line %ld: %s without a target", a->path,
		    a->insns[p].line, a->insns[p].mn);
	return a->insns[p].ops[0];
}

static enum kind
plain_kind(struct prog *a, size_t p, const char **t)
{
	const char	*mn = a->insns[p].mn;

	*t = NULL;
	if (strcmp(mn, "ret") == 0 || strcmp(mn, "retq") == 0)
		return RET;
	if (strcmp(mn, "jmp") == 0 || strcmp(mn, "jmpq") == 0) {
		*t = target(a, p);
		if (**t == '*')
			return IJMP;
		return asm_label(a, *t) >= 0 ? JMP : XJMP;
	}
	if (is_jcc(mn)) {
		*t = target(a, p);
		return asm_label(a, *t) >= 0 ? JCC : XJMP;
	}
	if (strcmp(mn, "call") == 0 || strcmp(mn, "callq") == 0) {
		*t = target(a, p);
		if (**t == '*')
			return ICALL;
		return asm_label(a, *t) >= 0 ? CALL : XCALL;
	}
	if (strcmp(mn, "ud2") == 0 || strcmp(mn, "hlt") == 0)
		return HALT;
	return SEQ;
}

/* Control-flow kind of instruction p and its target, if any. */
enum kind
asm_kind(struct prog *a, size_t p, const char **t)
{
	struct insn	*in = &a->insns[p];
	enum kind	 k;

	k = plain_kind(a, p, t);
	if (in->force == NOFORCE)
		return k;
	if (k != JCC)
		errx(1, "%s: line %ld: %s on %s", a->path, in->line,
		    in->force == TAKEN ? "taken" : "fall", in->mn);
	in->forced = 1;
	if (in->force == TAKEN)
		return JMP;
	*t = NULL;
	return SEQ;
}

/* An operand names %mm0 to %mm7. */
int
asm_mmx(const struct insn *in)
{
	const char	*s;
	size_t		 i;

	for (i = 0; i < in->nops; i++)
		for (s = in->ops[i]; (s = strstr(s, "%mm")) != NULL; s++)
			if (s[3] >= '0' && s[3] <= '7' && !isdigit((unsigned char)s[4]))
				return 1;
	return 0;
}

/*
 * Modes, as a bit set, in which the walk from label l, entered in mode,
 * reaches a ret. A call goes on after the call in each mode in which the
 * callee's own walk returns.
 */
int
asm_walk(struct prog *a, long l, enum mode mode)
{
	struct label	*lb = &a->labels[l];
	unsigned char	*seen;
	size_t		*todo, ntodo = 0, p;
	const char	*t;
	enum mode	 m;
	int		 exits = 0, sub, m2;

	if (lb->memo[mode] >= 0)
		return lb->memo[mode];
	if (lb->active[mode])
		errx(1, "%s: recursive call through %s", a->path, lb->name);
	lb->active[mode] = 1;
	seen = xcalloc(a->ninsns + 1, NMODES);
	/* Each node pushes at most NMODES successors. */
	todo = xmalloc((NMODES * NMODES * (a->ninsns + 1) + 1) * sizeof(*todo));
	todo[ntodo++] = lb->pos * NMODES + mode;
	while (ntodo > 0) {
		p = todo[--ntodo];
		if (seen[p])
			continue;
		seen[p] = 1;
		m = p % NMODES;
		p /= NMODES;
		if (p >= a->ninsns)
			errx(1, "%s: the walk from %s runs off the end", a->path, lb->name);
		if (strcmp(a->insns[p].mn, "emms") == 0)
			m = X87;
		else if (asm_mmx(&a->insns[p]))
			m = MMX;
		switch (asm_kind(a, p, &t)) {
		case RET:
			exits |= 1 << m;
			break;
		case JMP:
			todo[ntodo++] = a->labels[asm_label(a, t)].pos * NMODES + m;
			break;
		case JCC:
			todo[ntodo++] = a->labels[asm_label(a, t)].pos * NMODES + m;
			todo[ntodo++] = (p + 1) * NMODES + m;
			break;
		case CALL:
			sub = asm_walk(a, asm_label(a, t), m);
			for (m2 = 0; m2 < NMODES; m2++)
				if (sub & 1 << m2)
					todo[ntodo++] = (p + 1) * NMODES + m2;
			break;
		case IJMP:
		case XJMP:
			exits |= 1 << UNKNOWN;
			break;
		case HALT:
			break;
		default:	/* SEQ, XCALL, ICALL */
			todo[ntodo++] = (p + 1) * NMODES + m;
			break;
		}
	}
	lb->active[mode] = 0;
	lb->memo[mode] = exits;
	if (lb->reach == NULL)
		lb->reach = xcalloc(a->ninsns + 1, 1);
	for (p = 0; p < NMODES * (a->ninsns + 1); p++)
		if (seen[p])
			lb->reach[p / NMODES] = 1;
	free(seen);
	free(todo);
	return exits;
}
