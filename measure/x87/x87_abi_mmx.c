/*
 * x87 state at the return of every export of TARGETS_H: the full and the
 * abridged tag word, 1.5L * 3.0L in the caller, and mm0 to mm7. Exits 0
 * if and only if every target other than the controls leaves FTW FFFF
 * and 4.5.
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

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

typedef uint64_t fn6(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

#ifdef LIBJADE_PUBLIC
/* The exports of targets_libjade.h that take no secret, so that every export
   of the two libraries is called. */
extern int KEM(check_pk)(const uint8_t *pk);
extern int KEM(check_sk)(const uint8_t *sk);
extern int ml_dsa_65_verify(const uint8_t *vk, const uint64_t ctx[2], uint64_t msg, uint64_t msg_len,
			    const uint8_t *sig);
static uint8_t x_sig[3309];
static int s_check_pk(int s, uint64_t args[8], struct outbuf out[2])
{
	(void)s, (void)out;
	init_inputs();
	A(0, kem_pk[0]);
	return 0;
}
static int s_check_sk(int s, uint64_t args[8], struct outbuf out[2])
{
	(void)s, (void)out;
	init_inputs();
	A(0, kem_sk[0]);
	return 0;
}
static int s_verify(int s, uint64_t args[8], struct outbuf out[2])
{
	(void)s, (void)out;
	init_inputs();
	ml_dsa_65_sign(x_sig, dsa_sk[0], CTX, (uint64_t)(uintptr_t)MSG, sizeof MSG, RND);
	A(0, dsa_vk[0]), A(1, CTX), A(2, MSG), args[3] = sizeof MSG, A(4, x_sig);
	return 0;
}
static const struct target extra[] = {
	{"mlkem768 check_pk", (void *)KEM(check_pk), s_check_pk},
	{"mlkem768 check_sk", (void *)KEM(check_sk), s_check_sk},
	{"mldsa65 verify", (void *)ml_dsa_65_verify, s_verify},
};
#else
static const struct target extra[1];
#endif

__attribute__((noinline)) static long double mul(volatile long double a, volatile long double b)
{
	return a * b;
}

struct x87 {
	unsigned ftw, abridged;
	uint64_t mm[8];
};

#define MM_FILL 0x6d6d6d6d6d6d6d00ULL /* + register number */

/* Put MM_FILL+i in mm<i>, then EMMS: the data stays, the unit is back in x87
   mode. */
__attribute__((noinline)) static void fill_mmx(void)
{
	__asm__ volatile("movabsq %0, %%rax\n\t"
			 "movq %%rax, %%mm0\n\tincq %%rax\n\tmovq %%rax, %%mm1\n\tincq %%rax\n\t"
			 "movq %%rax, %%mm2\n\tincq %%rax\n\tmovq %%rax, %%mm3\n\tincq %%rax\n\t"
			 "movq %%rax, %%mm4\n\tincq %%rax\n\tmovq %%rax, %%mm5\n\tincq %%rax\n\t"
			 "movq %%rax, %%mm6\n\tincq %%rax\n\tmovq %%rax, %%mm7\n\temms"
			 :
			 : "i"(MM_FILL)
			 : "rax", "memory");
}

/* No x87 arithmetic here: FNSTENV, then FLDENV to undo the exception masking
   that FNSTENV performs, then FXSAVE (mm<i> is ST(i): TOP is 0 after FNINIT
   and after any MMX instruction). */
__attribute__((noinline)) static struct x87 tags(void)
{
	static uint8_t fx[512] __attribute__((aligned(16)));
	static uint16_t env[14];
	struct x87 t;
	__asm__ volatile("fnstenv %0\n\tfldenv %0" : "+m"(env));
	__asm__ volatile("fxsave64 %0" : "=m"(fx));
	t.ftw = env[4], t.abridged = fx[4];
	for (int i = 0; i < 8; i++)
		memcpy(&t.mm[i], fx + 32 + 16 * i, 8);
	return t;
}

/* mm<i> after the call: '0' zero, '.' still the value put before the call,
   'x' something else (written by the callee and not cleared). */
static void mmx_state(const struct x87 *t, char out[9])
{
	for (int i = 0; i < 8; i++)
		out[i] = t->mm[i] == 0 ? '0' : t->mm[i] == MM_FILL + (uint64_t)i ? '.' : 'x';
	out[8] = 0;
}

static int report(const char *name, struct x87 t, long double r, uint64_t ret)
{
	int ok = t.ftw == 0xffff && t.abridged == 0 && r == 4.5L;
	char mm[9];
	mmx_state(&t, mm);
	printf("%-26s FTW=%04x abridged=%02x  1.5L*3.0L = %-6Lg mm0-7 %s  ret=%-3d %s\n", name, t.ftw,
	       t.abridged, r, mm, (int)ret, ok ? "x87 mode" : "MMX mode, no EMMS");
	return ok;
}

int main(void)
{
	int bad = 0, n = 0;
	__asm__ volatile("fninit");
	{
		struct x87 t = tags();
		report("no call", t, mul(1.5L, 3.0L), 0);
	}
	size_t nt = sizeof targets / sizeof targets[0];
	size_t nx = extra[0].fn ? sizeof extra / sizeof extra[0] : 0;
	for (size_t i = 0; i < nt + nx; i++) {
		const struct target *tg = i < nt ? &targets[i] : &extra[i - nt];
		uint64_t args[8] = {0};
		struct outbuf out[2];
		memset(out, 0, sizeof out);
		tg->setup(0, args, out);
		__asm__ volatile("fninit");
		fill_mmx();
		uint64_t ret = ((fn6 *)tg->fn)(args[0], args[1], args[2], args[3], args[4], args[5]);
		struct x87 t = tags();
		long double r = mul(1.5L, 3.0L);
		int ok = report(tg->name, t, r, ret);
		__asm__ volatile("fninit");
		if (strncmp(tg->name, "ctl_", 4) != 0) {
			n++;
			bad += !ok;
		}
	}
	printf("x87_abi: %d exports, %d not in x87 mode\n", n, bad);
	return bad != 0;
}
