/*
 * residue: secret-dependent machine state that an export leaves at its
 * return, measured relationally.
 *
 * Each target is called through probe_call three times with equal public
 * inputs: secret A, secret B, then A again. A word (8 bytes of a register
 * or of the stack below SP) is residue if runs A and B differ there while
 * both runs with A agree. Words in which the two runs with A differ count
 * as nondet. A residue word whose value in run A also occurs as an 8-byte
 * word (in either byte order) of the target's output buffers counts as an
 * output match: it may come from a public result rather than from the
 * secret alone.
 *
 * Two controls check the harness first. ctl_leak must show residue in x9,
 * in the upper half of v5 and in one stack word on AArch64, or in r10,
 * zmm5, mm3 and one stack word, with the x87 unit left in MMX mode, on
 * x86-64. ctl_clean must show none.
 *
 * On x86-64 an FXSAVE image adds mm0 to mm7 and the x87 tag word after
 * the call. A nonzero tag word means that the callee ran MMX instructions
 * and returned without EMMS, against the System V ABI.
 *
 * Usage: residue [-v | -s]
 *   -v prints every residue word
 *   -s adds one line per target with the floating-point status words of
 *      the three runs, which the residue counts leave out: FPSR on
 *      AArch64; MXCSR and the x87 control, status and tag words on x86-64.
 *      compare-fp-status.py reads these lines.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef STACK_N
#define STACK_N 32768
#endif
#define PATTERN 0xa5a5a5a5a5a5a5a5ULL

#if defined(__aarch64__)
#define NGPR 32 /* x0-x30, sp */
#define NV 32
#define VBYTES 16
struct dump {
	uint64_t x[NGPR];
	uint64_t flags; /* NZCV */
	uint64_t fpsr;
	uint8_t v[NV][VBYTES];
	uint8_t stack[STACK_N];
};
static const char *gpr_name(int i, char *buf)
{
	if (i == 31)
		return "sp";
	snprintf(buf, 8, "x%d", i);
	return buf;
}
#define VNAME "v"
#elif defined(__x86_64__)
#define NGPR 16 /* rax rbx rcx rdx rsi rdi rbp rsp r8-r15 */
#define NV 32
#define VBYTES 64
struct dump {
	uint64_t x[NGPR];
	uint64_t flags; /* RFLAGS */
	uint64_t mxcsr;
	uint8_t v[NV][VBYTES];
	uint8_t fx[512]; /* FXSAVE image; ST(i) at 32 + 16 i, equal to mm<i> when TOP = 0 */
	uint8_t stack[STACK_N];
} __attribute__((aligned(64)));
#include <stddef.h>
_Static_assert(offsetof(struct dump, fx) == 2192, "D_FX in probe_x86_64.S");
_Static_assert(offsetof(struct dump, stack) == 2704, "D_STACK in probe_x86_64.S");
static const char *gpr_name(int i, char *buf)
{
	static const char *n[] = {"rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp",
				  "r8",	 "r9",	"r10", "r11", "r12", "r13", "r14", "r15"};
	(void)buf;
	return n[i];
}
#define VNAME "zmm"
#else
#error "unsupported architecture"
#endif

extern void probe_call(void *fn, const uint64_t args[8], struct dump *d);

/* ---- targets ------------------------------------------------------------ */

struct outbuf {
	const uint8_t *p;
	size_t n;
};

struct target {
	const char *name;
	void *fn;
	/* fill args for secret variant s (0 = A, 1 = B); return output buffers */
	int (*setup)(int s, uint64_t args[8], struct outbuf out[2]);
};

#include TARGETS_H

/* ---- analysis ----------------------------------------------------------- */

static struct dump D[3], scratch; /* one probe buffer, so its address is the same in every run */
static int verbose, fpstatus;

static int in_outputs(uint64_t w, const struct outbuf *out)
{
	for (int k = 0; k < 2; k++)
		for (size_t i = 0; i + 8 <= out[k].n; i += 8) {
			uint64_t o;
			memcpy(&o, out[k].p + i, 8);
			if (o == w || o == __builtin_bswap64(w))
				return 1;
		}
	return 0;
}

struct tally {
	int res, out, nondet;
};

static void word(const char *where, const uint8_t *a, const uint8_t *b, const uint8_t *a2,
		 const struct outbuf *out, struct tally *t)
{
	uint64_t wa, wb, wa2;
	memcpy(&wa, a, 8);
	memcpy(&wb, b, 8);
	memcpy(&wa2, a2, 8);
	if (wa != wa2) {
		t->nondet++;
		if (verbose)
			printf("      %-14s A=%016llx A'=%016llx nondet\n", where, (unsigned long long)wa,
			       (unsigned long long)wa2);
		return;
	}
	if (wa == wb)
		return;
	int o = in_outputs(wa, out);
	t->res++;
	t->out += o;
	if (verbose)
		printf("      %-14s A=%016llx B=%016llx%s\n", where, (unsigned long long)wa,
		       (unsigned long long)wb, o ? " output" : "");
}

static void run(const struct target *tg)
{
	uint64_t args[8];
	struct outbuf out[2];
	/* r = -1 is a warm-up call, not recorded: it absorbs one-time work
	 * (a library's lazy CPU-feature detection on its first call). */
	for (int r = -1; r < 3; r++) {
		memset(args, 0, sizeof args);
		memset(out, 0, sizeof out);
		tg->setup(r == 1, args, out);
		memset(&scratch, 0, sizeof scratch);
		probe_call(tg->fn, args, &scratch);
		if (r >= 0)
			D[r] = scratch;
	}
	/* The last run used secret A, so out[] now holds run A's outputs. */

	char nb[8], where[32];
	struct tally g = {0}, v = {0}, s = {0}, f = {0};
	char glist[256] = "", vlist[256] = "";
	for (int i = 0; i < NGPR; i++) {
		struct tally t = {0};
		const char *n = gpr_name(i, nb);
		word(n, (uint8_t *)&D[0].x[i], (uint8_t *)&D[1].x[i], (uint8_t *)&D[2].x[i], out, &t);
		if (t.res) {
			strcat(glist, " ");
			strcat(glist, n);
		}
		g.res += t.res, g.out += t.out, g.nondet += t.nondet;
	}
	word("flags", (uint8_t *)&D[0].flags, (uint8_t *)&D[1].flags, (uint8_t *)&D[2].flags, out, &f);
	for (int i = 0; i < NV; i++) {
		struct tally t = {0};
		int lo = 0, hi = 0; (void)hi;
		for (int k = 0; k < VBYTES; k += 8) {
			int before = t.res;
			snprintf(where, sizeof where, "%s%d[%d:%d]", VNAME, i, k * 8 + 63, k * 8);
			word(where, D[0].v[i] + k, D[1].v[i] + k, D[2].v[i] + k, out, &t);
			if (t.res > before)
				{ if (k == 0) lo++; else hi++; }
		}
		if (t.res) {
			char e[16];
			snprintf(e, sizeof e, " %s%d%s", VNAME, i, lo ? "" : "^");
			strcat(vlist, e);
		}
		v.res += t.res, v.out += t.out, v.nondet += t.nondet;
	}
#if defined(__x86_64__)
	struct tally m = {0};
	char mlist[64] = "";
	for (int i = 0; i < 8; i++) {
		int before = m.res;
		snprintf(where, sizeof where, "mm%d", i);
		word(where, D[0].fx + 32 + 16 * i, D[1].fx + 32 + 16 * i, D[2].fx + 32 + 16 * i, out, &m);
		if (m.res > before) {
			char e[8];
			snprintf(e, sizeof e, " mm%d", i);
			strcat(mlist, e);
		}
	}
	int ftw = D[0].fx[4], top = (D[0].fx[3] >> 3) & 7; /* abridged tag word; FSW bits 11-13 */
#endif
	int touched = 0, deepest = 0, shallowest = STACK_N;
	for (int k = 0; k < STACK_N; k += 8) {
		uint64_t w0;
		memcpy(&w0, D[0].stack + k, 8);
		if (w0 != PATTERN)
			touched += 8;
		int before = s.res;
		snprintf(where, sizeof where, "sp-%d", STACK_N - k);
		word(where, D[0].stack + k, D[1].stack + k, D[2].stack + k, out, &s);
		if (s.res > before) {
			int depth = STACK_N - k;
			if (depth > deepest)
				deepest = depth;
			if (depth < shallowest)
				shallowest = depth;
		}
	}
	{
		uint64_t deep;
		memcpy(&deep, D[0].stack, 8);
		if (deep != PATTERN)
			printf("WARNING: %s reached the bottom of the %d-byte region; raise STACK_N\n",
			       tg->name, STACK_N);
	}
	printf("%-26s gpr %2d [%s ]  vec %2d words [%s ]  flags %d", tg->name, g.res, glist, v.res, vlist,
	       f.res);
#if defined(__x86_64__)
	printf("  mmx %d [%s ]  x87tag %02x%s", m.res, mlist, ftw, ftw ? " (MMX mode, no EMMS)" : "");
	if (top)
		printf(" TOP=%d", top);
	g.out += m.out, g.nondet += m.nondet;
#endif
	printf("  stack %4d words", s.res);
	if (s.res)
		printf(" (sp-%d..sp-%d)", deepest, shallowest);
	printf("  touched %5d B  output-matches %d  nondet %d\n", touched, g.out + v.out + s.out + f.out,
	       g.nondet + v.nondet + s.nondet + f.nondet);
	if (fpstatus) {
#if defined(__aarch64__)
		printf("fpstatus %s | fpsr %08llx %08llx %08llx\n", tg->name, (unsigned long long)D[0].fpsr,
		       (unsigned long long)D[1].fpsr, (unsigned long long)D[2].fpsr);
#else
		/* FXSAVE image: FCW at 0, FSW at 2, abridged tag word at 4 */
		unsigned fcw[3], fsw[3], tag[3];
		for (int r = 0; r < 3; r++) {
			fcw[r] = D[r].fx[0] | D[r].fx[1] << 8;
			fsw[r] = D[r].fx[2] | D[r].fx[3] << 8;
			tag[r] = D[r].fx[4];
		}
		printf("fpstatus %s | mxcsr %08llx %08llx %08llx | fcw %04x %04x %04x | fsw %04x %04x %04x"
		       " | ftw %02x %02x %02x\n",
		       tg->name, (unsigned long long)D[0].mxcsr, (unsigned long long)D[1].mxcsr,
		       (unsigned long long)D[2].mxcsr, fcw[0], fcw[1], fcw[2], fsw[0], fsw[1], fsw[2], tag[0],
		       tag[1], tag[2]);
#endif
	}
}

int main(int argc, char **argv)
{
	verbose = argc > 1 && strcmp(argv[1], "-v") == 0;
	fpstatus = argc > 1 && strcmp(argv[1], "-s") == 0;
	printf("# %s; vec names with ^ have residue only above bit 63\n", BUILD_LABEL);
	for (size_t i = 0; i < sizeof targets / sizeof targets[0]; i++)
		run(&targets[i]);
	return 0;
}
