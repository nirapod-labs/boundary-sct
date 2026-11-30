/*
 * x87_all: x87 state at the return of every export of the six
 * implementations of formosa-libjade 408898d7 (ML-KEM-512, -768, -1024 and
 * ML-DSA-44, -65, -87, AVX2), linked from one build of their assembly.
 *
 *   cc -O1 -I$LIBJADE/src/include -o x87_all x87_all.c <the six .s files>
 *
 * The System V AMD64 ABI requires the x87 unit to be in x87 mode when a
 * function returns. For each call the harness resets the unit (FNINIT),
 * puts known values in mm0-mm7 and runs EMMS, calls the export, and then,
 * before any x87 instruction runs, reads the full tag word with FNSTENV
 * (FFFF: every register empty) and the abridged tag with FXSAVE (00), and
 * computes 1.5L*3.0L in the caller: 4.5 in x87 mode, NaN in MMX mode.
 * mm0-mm7 are then shown as 0 (zero), . (the value put before the call) or
 * x (another value). Each export runs on valid inputs, and enc_derand,
 * dec, check_pk, check_sk, sign and verify also on inputs that they
 * reject, to reach the paths on which mmx_mode.py finds no MMX
 * instruction. Controls: ctl_mmx returns in MMX mode, ctl_emms and
 * ctl_none in x87 mode.
 *
 * Output: one line per call, then the counts. Exit status 0.
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "mldsa44.h"
#include "mldsa65.h"
#include "mldsa87.h"
#include "mlkem1024.h"
#include "mlkem512.h"
#include "mlkem768.h"

typedef uint64_t fn6(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

__asm__(".text\n.globl ctl_mmx\n.globl ctl_emms\n.globl ctl_none\n"
	"ctl_mmx:\n\tmovq %rdi, %mm3\n\tret\n"
	"ctl_emms:\n\tmovq %rdi, %mm3\n\temms\n\tret\n"
	"ctl_none:\n\tret\n");
extern void ctl_mmx(void), ctl_emms(void), ctl_none(void);

struct x87 {
	unsigned ftw, abridged;
	uint64_t mm[8];
};

#define MM_FILL 0x6d6d6d6d6d6d6d00ULL /* + register number */

/* mm<i> = MM_FILL + i, then EMMS: the values stay, the unit is in x87 mode. */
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

/* FNSTENV, then FLDENV to undo the exception masking of FNSTENV, then
   FXSAVE; no x87 arithmetic. mm<i> is ST(i), since TOP is 0 after FNINIT and
   after any MMX instruction. */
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

__attribute__((noinline)) static long double mul(volatile long double a, volatile long double b)
{
	return a * b;
}

static int calls, in_mmx, unexpected;

#define NOCHECK 0x7fffffff /* no expected return value (void, or any nonzero) */
#define NONZERO 0x7ffffffe

/* call: one export call under the protocol above; prints one line and
   returns the low 32 bits of rax. */
static int call(const char *set, const char *fn, const char *what, void *f, int expect, uint64_t a0,
		uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t a5)
{
	__asm__ volatile("fninit");
	fill_mmx();
	uint64_t r = ((fn6 *)f)(a0, a1, a2, a3, a4, a5);
	struct x87 t = tags();
	/* v goes to memory before FNINIT empties the x87 registers; the
	   comparison and printf then run in x87 mode */
	volatile long double v = mul(1.5L, 3.0L);
	__asm__ volatile("fninit" ::: "memory");
	int x87 = t.ftw == 0xffff && t.abridged == 0 && v == 4.5L;
	int ret = (int)(uint32_t)r;
	int ok = expect == NOCHECK || (expect == NONZERO ? ret != 0 : ret == expect);
	char mm[9], rs[16];
	for (int i = 0; i < 8; i++)
		mm[i] = t.mm[i] == 0 ? '0' : t.mm[i] == MM_FILL + (uint64_t)i ? '.' : 'x';
	mm[8] = 0;
	snprintf(rs, sizeof rs, "%d", ret);
	printf("%-9s %-15s %-22s ret=%-4s %-10s FTW=%04x abridged=%02x 1.5L*3.0L=%-5Lg mm0-7 %s  %s\n", set,
	       fn, what, expect == NOCHECK ? "-" : rs, ok ? "" : "UNEXPECTED", t.ftw, t.abridged, (long double)v,
	       mm, x87 ? "x87 mode" : "MMX mode");
	if (strncmp(set, "control", 7) != 0) {
		calls++;
		in_mmx += !x87;
		unexpected += !ok;
	}
	return ret;
}

#define P(x) ((uint64_t)(uintptr_t)(x))

static uint8_t coins[64], rnd[32], msg[100], ctxbuf[256], pk[4096], sk[8192], ct[4096], ss[32], ss2[32],
	bad[8192], sig[8192];

static void fill(uint8_t *p, size_t n, uint8_t seed)
{
	for (size_t i = 0; i < n; i++)
		p[i] = (uint8_t)(seed + 37 * i + (i >> 8));
}

#define KEM_SET(p)                                                                                       \
	do {                                                                                             \
		const char *s = "mlkem" #p;                                                              \
		size_t npk = MLKEM##p##_PUBLICKEYBYTES, nsk = MLKEM##p##_SECRETKEYBYTES;                 \
		fill(coins, sizeof coins, (uint8_t)(p % 251));                                           \
		call(s, "keypair_derand", "valid", (void *)jade_kem_mlkem_mlkem##p##_amd64_avx2_keypair_derand, 0, \
		     P(pk), P(sk), P(coins), 0, 0, 0);                                                     \
		call(s, "enc_derand", "valid", (void *)jade_kem_mlkem_mlkem##p##_amd64_avx2_enc_derand, 0, P(ct), \
		     P(ss), P(pk), P(coins + 32), 0, 0);                                                   \
		call(s, "dec", "valid", (void *)jade_kem_mlkem_mlkem##p##_amd64_avx2_dec, 0, P(ss2), P(ct), P(sk), \
		     0, 0, 0);                                                                             \
		if (memcmp(ss, ss2, 32) != 0) {                                                          \
			printf("%s: shared secrets differ\n", s);                                        \
			unexpected++;                                                                    \
		}                                                                                        \
		call(s, "check_pk", "valid", (void *)jade_kem_mlkem_mlkem##p##_amd64_avx2_check_pk, 0, P(pk), 0, 0, \
		     0, 0, 0);                                                                             \
		call(s, "check_sk", "valid", (void *)jade_kem_mlkem_mlkem##p##_amd64_avx2_check_sk, 0, P(sk), 0, 0, \
		     0, 0, 0);                                                                             \
		memset(bad, 0xff, npk); /* 12-bit coefficients 4095 >= q */                              \
		call(s, "enc_derand", "pk fails modulus", (void *)jade_kem_mlkem_mlkem##p##_amd64_avx2_enc_derand, \
		     -1, P(ct), P(ss), P(bad), P(coins + 32), 0, 0);                                       \
		call(s, "check_pk", "pk fails modulus", (void *)jade_kem_mlkem_mlkem##p##_amd64_avx2_check_pk, -1, \
		     P(bad), 0, 0, 0, 0, 0);                                                               \
		memcpy(bad, sk, nsk);                                                                    \
		bad[nsk - 64] ^= 1; /* H(ek), before z */                                                \
		call(s, "dec", "sk fails hash", (void *)jade_kem_mlkem_mlkem##p##_amd64_avx2_dec, -1, P(ss2), P(ct), \
		     P(bad), 0, 0, 0);                                                                     \
		call(s, "check_sk", "sk fails hash", (void *)jade_kem_mlkem_mlkem##p##_amd64_avx2_check_sk, -1, \
		     P(bad), 0, 0, 0, 0, 0);                                                               \
	} while (0)

#define DSA_SET(p)                                                                                       \
	do {                                                                                             \
		const char *s = "mldsa" #p;                                                              \
		size_t nsig = MLDSA##p##_SIGNATURE_SIZE;                                                 \
		uint64_t ctx0[2] = {P(ctxbuf), 0}, ctx256[2] = {P(ctxbuf), 256};                         \
		fill(rnd, sizeof rnd, (uint8_t)(p % 251));                                               \
		call(s, "keygen", "valid", (void *)ml_dsa_##p##_keygen, NOCHECK, P(pk), P(sk), P(rnd), 0, 0, 0); \
		call(s, "sign", "valid", (void *)ml_dsa_##p##_sign, 0, P(sig), P(sk), P(ctx0), P(msg), sizeof msg, \
		     P(rnd));                                                                              \
		call(s, "verify", "valid", (void *)ml_dsa_##p##_verify, 0, P(pk), P(ctx0), P(msg), sizeof msg,  \
		     P(sig), 0);                                                                           \
		call(s, "sign", "context 256 bytes", (void *)ml_dsa_##p##_sign, -1, P(bad), P(sk), P(ctx256),    \
		     P(msg), sizeof msg, P(rnd));                                                          \
		call(s, "verify", "context 256 bytes", (void *)ml_dsa_##p##_verify, -1, P(pk), P(ctx256), P(msg), \
		     sizeof msg, P(sig), 0);                                                               \
		memcpy(bad, sig, nsig);                                                                  \
		bad[0] ^= 1; /* challenge hash: decodes, does not verify */                              \
		call(s, "verify", "wrong challenge", (void *)ml_dsa_##p##_verify, NONZERO, P(pk), P(ctx0), P(msg), \
		     sizeof msg, P(bad), 0);                                                               \
		memset(bad, 0xff, nsig); /* response out of range, hints malformed */                   \
		call(s, "verify", "malformed", (void *)ml_dsa_##p##_verify, NONZERO, P(pk), P(ctx0), P(msg),     \
		     sizeof msg, P(bad), 0);                                                               \
	} while (0)

int main(void)
{
	fill(msg, sizeof msg, 1);
	fill(ctxbuf, sizeof ctxbuf, 2);
	call("control", "ctl_mmx", "must be MMX", (void *)ctl_mmx, NOCHECK, 1, 0, 0, 0, 0, 0);
	call("control", "ctl_emms", "must be x87", (void *)ctl_emms, NOCHECK, 1, 0, 0, 0, 0, 0);
	call("control", "ctl_none", "must be x87", (void *)ctl_none, NOCHECK, 0, 0, 0, 0, 0, 0);
	KEM_SET(512);
	KEM_SET(768);
	KEM_SET(1024);
	DSA_SET(44);
	DSA_SET(65);
	DSA_SET(87);
	printf("x87_all: %d calls, %d in MMX mode, %d unexpected results\n", calls, in_mmx, unexpected);
	return 0;
}
