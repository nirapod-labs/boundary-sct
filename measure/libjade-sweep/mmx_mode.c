/* x87 or MMX mode at the return of each export. */
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "util.h"
#include "walk.h"

struct step {
	long		 parent;	/* node before, -1 for the start */
	int		 how;		/* 0, or a conditional jump, or a call */
	enum mode	 in, out;	/* of a call */
};

enum { NONE, TAKEN_JUMP, NOT_TAKEN, CALLED };

static int
nmodes(int set)
{
	int	 m, n = 0;

	for (m = 0; m < NMODES; m++)
		n += (set >> m) & 1;
	return n;
}

static const char *
mode_of(int set)
{
	if (set == 0 || set & 1 << UNKNOWN)
		return "unknown";
	if (set == 1 << X87)
		return "x87";
	if (set == 1 << MMX)
		return "MMX";
	return "both";
}

static void
print_regs(int set)
{
	const char	*sep = "";
	int		 r;

	if (set == 0)
		printf("-");
	for (r = 0; r < 8; r++)
		if (set & 1 << r) {
			printf("%smm%d", sep, r);
			sep = ",";
		}
}

/* Records how node reaches next, unless next was reached before. */
static void
visit(struct step *steps, long *queue, size_t *tail, long node, long next,
    int how, enum mode in, enum mode out)
{
	if (steps[next].parent != -2)
		return;
	steps[next].parent = node;
	steps[next].how = how;
	steps[next].in = in;
	steps[next].out = out;
	queue[(*tail)++] = next;
}

static void
row(struct prog *a, const char *export)
{
	struct insn	 *in;
	const char	 *t;
	char		**ext = NULL;
	long		 *funcs, l, f;
	size_t		  nfuncs, next = 0, i, j, k, p;
	int		  modes, written = 0, read = 0, nmmx = 0, emms = 0, ind = 0;
	int		  x87 = 0, kind, r, any;

	if ((l = asm_label(a, export)) < 0)
		errx(1, "%s: no label %s", a->path, export);
	modes = asm_walk(a, l, X87);

	/* Functions reached from the export by calls, the export included. */
	funcs = xcalloc(a->nlabels, sizeof(*funcs));
	funcs[0] = l;
	nfuncs = 1;
	for (i = 0; i < nfuncs; i++) {
		if (a->labels[funcs[i]].reach == NULL)
			continue;
		for (p = 0; p < a->ninsns; p++) {
			if (!a->labels[funcs[i]].reach[p] || asm_kind(a, p, &t) != CALL)
				continue;
			f = asm_label(a, t);
			for (j = 0; j < nfuncs && funcs[j] != f; j++)
				;
			if (j == nfuncs)
				funcs[nfuncs++] = f;
		}
	}
	/* In file order: by the position of their labels. */
	for (i = 1; i < nfuncs; i++)
		for (j = i; j > 0 && a->labels[funcs[j - 1]].pos > a->labels[funcs[j]].pos; j--) {
			f = funcs[j];
			funcs[j] = funcs[j - 1];
			funcs[j - 1] = f;
		}

	printf("%s\t%s\t%s\t", a->path, export, mode_of(modes));
	for (i = 0; i < nfuncs; i++) {
		if (a->labels[funcs[i]].reach == NULL)
			continue;
		for (p = 0; p < a->ninsns; p++) {
			if (!a->labels[funcs[i]].reach[p])
				continue;
			in = &a->insns[p];
			kind = asm_kind(a, p, &t);
			if (strcmp(in->mn, "emms") == 0)
				emms++;
			if (kind == XCALL || kind == XJMP) {
				for (k = 0; k < next && strcmp(ext[k], t) != 0; k++)
					;
				if (k == next) {
					ext = xreallocarray(ext, next + 1, sizeof(*ext));
					ext[next++] = xstrdup(t);
				}
			}
			if (kind == ICALL || kind == IJMP)
				ind++;
			if (in->mn[0] == 'f' && strcmp(in->mn, "fxsave") != 0 &&
			    strcmp(in->mn, "fxsave64") != 0 && strcmp(in->mn, "fxrstor") != 0 &&
			    strcmp(in->mn, "fxrstor64") != 0)
				x87++;
			if (!asm_mmx(in))
				continue;
			nmmx++;
			for (j = 0; j < in->nops; j++)
				for (t = in->ops[j]; (t = strstr(t, "%mm")) != NULL; t++) {
					if (t[3] < '0' || t[3] > '7' || (t[4] >= '0' && t[4] <= '9'))
						continue;
					r = t[3] - '0';
					if (j == in->nops - 1 && strlen(in->ops[j]) == 4 && t == in->ops[j])
						written |= 1 << r;
					else
						read |= 1 << r;
				}
		}
	}
	printf("%d\t", nmmx);
	print_regs(written);
	printf("\t");
	print_regs(read & ~written);
	printf("\t%d\t", emms);
	qsort(ext, next, sizeof(*ext), cmpstr);
	for (k = 0; k < next; k++)
		printf("%s%s", k ? "," : "", ext[k]);
	printf("%s\t%d\t%d\t%zu\t", next ? "" : "-", ind, x87, nfuncs);

	/* Functions with an MMX instruction, in file order. */
	for (any = 0, i = 0; i < nfuncs; i++) {
		if (a->labels[funcs[i]].reach == NULL)
			continue;
		for (p = 0; p < a->ninsns; p++)
			if (a->labels[funcs[i]].reach[p] && asm_mmx(&a->insns[p]))
				break;
		if (p < a->ninsns) {
			printf("%s%s", any ? "," : "", a->labels[funcs[i]].name);
			any = 1;
		}
	}
	printf("%s\n", any ? "" : "-");
	free(funcs);
}

/* Prints a shortest path from label l, entered in mode, to a ret in want. */
static void
witness(struct prog *a, long l, enum mode mode, enum mode want, int indent)
{
	struct step	*steps;
	struct insn	*in;
	const char	*t;
	long		*queue, *path, node, end = -1, start;
	size_t		 head = 0, tail = 0, nnodes, npath = 0, p;
	enum mode	 m, m2;
	int		 sub;

	nnodes = NMODES * (a->ninsns + 1);
	steps = xcalloc(nnodes, sizeof(*steps));
	for (p = 0; p < nnodes; p++)
		steps[p].parent = -2;
	queue = xmalloc(nnodes * sizeof(*queue));
	start = a->labels[l].pos * NMODES + mode;
	steps[start].parent = -1;
	queue[tail++] = start;

	while (head < tail && end < 0) {
		node = queue[head++];
		p = node / NMODES;
		m = node % NMODES;
		if (p >= a->ninsns)
			errx(1, "%s: the walk from %s runs off the end", a->path,
			    a->labels[l].name);
		if (strcmp(a->insns[p].mn, "emms") == 0)
			m = X87;
		else if (asm_mmx(&a->insns[p]))
			m = MMX;

		switch (asm_kind(a, p, &t)) {
		case RET:
			if (m == want)
				end = node;
			break;
		case JMP:
			visit(steps, queue, &tail, node,
			    a->labels[asm_label(a, t)].pos * NMODES + m, NONE, 0, 0);
			break;
		case JCC:
			visit(steps, queue, &tail, node,
			    a->labels[asm_label(a, t)].pos * NMODES + m, TAKEN_JUMP, 0, 0);
			visit(steps, queue, &tail, node, (p + 1) * NMODES + m,
			    NOT_TAKEN, 0, 0);
			break;
		case CALL:
			sub = asm_walk(a, asm_label(a, t), m);
			for (m2 = 0; m2 < NMODES; m2++)
				if (sub & 1 << m2)
					visit(steps, queue, &tail, node,
					    (p + 1) * NMODES + m2, CALLED, m, m2);
			break;
		case IJMP:
		case XJMP:
		case HALT:
			break;
		default:
			visit(steps, queue, &tail, node, (p + 1) * NMODES + m,
			    NONE, 0, 0);
			break;
		}
	}
	if (end < 0) {
		printf("%*sno path\n", indent, "");
		goto out;
	}

	path = xmalloc(nnodes * sizeof(*path));
	for (node = end; steps[node].parent >= 0; node = steps[node].parent)
		if (steps[node].how != NONE)
			path[npath++] = node;
	while (npath-- > 0) {
		node = path[npath];
		in = &a->insns[steps[node].parent / NMODES];
		printf("%*sline %ld: ", indent, "", in->line);
		if (steps[node].how != CALLED) {
			printf("%s ", in->mn);
			for (p = 0; p < in->nops; p++)
				printf("%s%s", p ? ", " : "", in->ops[p]);
			printf(": %s\n", steps[node].how == TAKEN_JUMP ? "taken" : "not taken");
			continue;
		}
		l = asm_label(a, in->ops[0]);
		printf("call %s, entered in %s, returns in %s\n", in->ops[0],
		    mode_name[steps[node].in], mode_name[steps[node].out]);
		if (nmodes(asm_walk(a, l, steps[node].in)) > 1)
			witness(a, l, steps[node].in, steps[node].out, indent + 2);
	}
	printf("%*sline %ld: ret in %s\n", indent, "",
	    a->insns[end / NMODES].line, mode_name[want]);
	free(path);
out:
	free(steps);
	free(queue);
}

int
main(int argc, char *argv[])
{
	struct prog	 a;
	size_t		 i;
	long		 l;
	int		 ch, wflag = 0, f;

	while ((ch = getopt(argc, argv, "w")) != -1)
		switch (ch) {
		case 'w':
			wflag = 1;
			break;
		default:
			goto usage;
		}
	argc -= optind;
	argv += optind;
	if (argc == 0)
		goto usage;

	if (!wflag)
		printf("file\texport\tmode\tmmx_insns\twritten\tread_only\temms\t"
		    "external\tindirect\tx87\tfunctions\tmmx_functions\n");
	for (f = 0; f < argc; f++) {
		asm_read(&a, argv[f]);
		for (i = 0; i < a.nexports; i++) {
			if (!wflag) {
				row(&a, a.exports[i]);
				continue;
			}
			if ((l = asm_label(&a, a.exports[i])) < 0)
				errx(1, "%s: no label %s", a.path, a.exports[i]);
			if (strcmp(mode_of(asm_walk(&a, l, X87)), "both") != 0)
				continue;
			printf("# %s %s: path to ret in x87\n", a.path, a.exports[i]);
			witness(&a, l, X87, X87, 2);
			printf("# %s %s: path to ret in MMX\n", a.path, a.exports[i]);
			witness(&a, l, X87, MMX, 2);
		}
	}
	return 0;
usage:
	fprintf(stderr, "usage: mmx-mode [-w] file.s ...\n");
	return 1;
}
