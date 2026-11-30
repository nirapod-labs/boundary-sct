/*
 * Abridged x87 tag word and 1.5L * 3.0L after two exports of the shipped
 * libjade assembly: 00 and 4.5 in x87 mode, ff and NaN in MMX mode.
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern int jade_kem_mlkem_mlkem768_amd64_avx2_keypair_derand(uint8_t *pk, uint8_t *sk,
							      const uint8_t *coins);
extern void ml_dsa_65_keygen(uint8_t *vk, uint8_t *sk, const uint8_t *rnd);

static uint8_t pk[1184], sk[2400], coins[64], vk[1952], dsk[4032], rnd[32];

__attribute__((noinline)) static long double mul(volatile long double a, volatile long double b)
{
	return a * b;
}

static unsigned tagword(void)
{
	static uint8_t fx[512] __attribute__((aligned(16)));
	__asm__ volatile("fxsave64 %0" : "=m"(fx));
	return fx[4];
}

static void report(const char *what)
{
	unsigned t = tagword(); /* before any x87 instruction runs */
	long double r = mul(1.5L, 3.0L);
	printf("%-36s x87tag=%02x  1.5L*3.0L = %Lg\n", what, t, r);
	__asm__ volatile("emms"); /* restore x87 mode for the next case */
}

int main(void)
{
	memset(coins, 7, sizeof coins);
	memset(rnd, 9, sizeof rnd);
	report("no call");
	jade_kem_mlkem_mlkem768_amd64_avx2_keypair_derand(pk, sk, coins);
	report("after mlkem768 keypair_derand");
	ml_dsa_65_keygen(vk, dsk, rnd);
	report("after mldsa65 keygen");
	return 0;
}
