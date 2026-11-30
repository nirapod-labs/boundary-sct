/*
 * vstate: the absolute state of the SIMD&FP registers at the return of an
 * export (AArch64), against the exit state of the ideal box (Section 4.2
 * of the paper) under the clearing of Section 5.1. The residue harness is
 * relational (secret A against secret B); this check reads the values
 * themselves.
 *
 * probe_call (../residue/probe_aarch64.S) fills v0-v31 and x8-x17
 * with PATTERN before the call and dumps them right after it. For each
 * target, called once with secret A, the row lists:
 *
 *   changed   the V registers that no longer hold PATTERN (all 128 bits);
 *   clr!=0    the V registers of the clear list (v0-v7, v16-v31) that are
 *             not 0 on all 128 bits;
 *   v8-15!=P  the callee-saved V registers that do not hold PATTERN again;
 *   x1-17!=0  the general registers x1-x17 that are not 0 (x0 may hold a
 *             result).
 *
 * The ideal box holds for the V registers when clr!=0 and v8-15!=P are
 * both empty. Controls: ctl_leak writes the upper half of v5, so its v5 is
 * "changed" and not 0; ctl_clean writes no V register.
 *
 * Usage: vstate   Exit status 0 iff every non-control row meets the ideal
 * box for the V registers (useful only on a clearing build).
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if !defined(__aarch64__)
#error "AArch64 only"
#endif

#ifndef STACK_N
#define STACK_N 32768
#endif
#define PATTERN 0xa5a5a5a5a5a5a5a5ULL
#define NGPR 32
#define NV 32
#define VBYTES 16
struct dump { /* the layout of residue.c and probe_aarch64.S */
	uint64_t x[NGPR];
	uint64_t flags;
	uint64_t fpsr;
	uint8_t v[NV][VBYTES];
	uint8_t stack[STACK_N];
};
extern void probe_call(void *fn, const uint64_t args[8], struct dump *d);

struct outbuf {
	const uint8_t *p;
	size_t n;
};
struct target {
	const char *name;
	void *fn;
	int (*setup)(int s, uint64_t args[8], struct outbuf out[2]);
};
#include TARGETS_H

static struct dump D;

static int is_word(const uint8_t *p, uint64_t w)
{
	uint64_t a, b;
	memcpy(&a, p, 8), memcpy(&b, p + 8, 8);
	return a == w && b == w;
}

static void add(char *buf, const char *fmt, int i)
{
	size_t n = strlen(buf);
	snprintf(buf + n, 256 - n, fmt, i);
}

int main(void)
{
	int bad = 0;
	printf("# %s\n", BUILD_LABEL);
	for (size_t t = 0; t < sizeof targets / sizeof targets[0]; t++) {
		const struct target *tg = &targets[t];
		uint64_t args[8] = {0};
		struct outbuf out[2] = {{0}};
		tg->setup(0, args, out);
		memset(&D, 0, sizeof D);
		probe_call(tg->fn, args, &D);
		char ch[256] = "", clr[256] = "", cs[256] = "", gp[256] = "";
		int nch = 0, nclr = 0, ncs = 0, ngp = 0;
		for (int i = 0; i < NV; i++) {
			int callee = i >= 8 && i <= 15;
			if (!is_word(D.v[i], PATTERN))
				nch++, add(ch, " v%d", i);
			if (!callee && !is_word(D.v[i], 0))
				nclr++, add(clr, " v%d", i);
			if (callee && !is_word(D.v[i], PATTERN))
				ncs++, add(cs, " v%d", i);
		}
		for (int i = 1; i <= 17; i++)
			if (D.x[i] != 0)
				ngp++, add(gp, " x%d", i);
		printf("%-26s changed %2d [%s ]  clr!=0 %2d [%s ]  v8-15!=P %d [%s ]  x1-17!=0 %2d\n",
		       tg->name, nch, ch, nclr, clr, ncs, cs, ngp);
		if (strncmp(tg->name, "ctl_", 4) != 0 && (nclr || ncs))
			bad = 1;
	}
	return bad;
}
