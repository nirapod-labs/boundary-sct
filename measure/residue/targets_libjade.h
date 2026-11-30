/*
 * Targets: formosa-libjade ML-KEM-768 and ML-DSA-65, AVX2, the committed
 * Linux assembly (asm/mlkem/avx2/mlkem768_avx2_sct.s,
 * asm/mldsa/avx2/mldsa65_avx2_sct.s) as shipped. libjade has no C layer:
 * what its exports leave at `ret` is what their callers get.
 *
 * Secrets that vary between runs A and B:
 *   mlkem keypair_derand   the 64 key-generation coins
 *   mlkem enc_derand       the 32 encapsulation coins (they fix the shared
 *                          secret); public key from keypair A
 *   mlkem dec              the secret key (keypair A or B); the ciphertext
 *                          is the same in both runs (encapsulated to A, so
 *                          run B takes the implicit-rejection path)
 *   mldsa keygen           the 32 seed bytes
 *   mldsa sign             the signing key (keygen A or B); same message,
 *                          empty context, same signing randomness
 */
#include <stdint.h>

#define KEM(op) jade_kem_mlkem_mlkem768_amd64_avx2_##op
extern int KEM(keypair_derand)(uint8_t *pk, uint8_t *sk, const uint8_t *coins);
extern int KEM(enc_derand)(uint8_t *ct, uint8_t *ss, const uint8_t *pk, const uint8_t *coins);
extern int KEM(dec)(uint8_t *ss, const uint8_t *ct, const uint8_t *sk);
extern void ml_dsa_65_keygen(uint8_t *vk, uint8_t *sk, const uint8_t *rnd);
extern int ml_dsa_65_sign(uint8_t *sig, const uint8_t *sk, const uint64_t ctx[2], uint64_t msg,
			  uint64_t msg_len, const uint8_t *rnd);
extern void ctl_leak(void);
extern void ctl_clean(void);

static uint8_t SEC[2][64];
static uint8_t kem_pk[2][1184], kem_sk[2][2400], kem_ct[1088];
static uint8_t dsa_vk[2][1952], dsa_sk[2][4032];
/* b_pk takes the ML-KEM-768 public key (1184 bytes) and the ML-DSA-65
 * verification key (1952 bytes). */
static uint8_t b_pk[1952], b_sk[4032], b_coins[64], b_ct[1088], b_ss[32], b_sig[3309];
static uint8_t MSG[100];
static const uint64_t CTX[2] = {0, 0};
static const uint8_t RND[32] = {0x5a};

static void init_inputs(void)
{
	static int done;
	if (done)
		return;
	done = 1;
	uint64_t x = 0x243f6a8885a308d3ULL;
	for (int s = 0; s < 2; s++)
		for (int i = 0; i < 64; i++) {
			x ^= x << 13, x ^= x >> 7, x ^= x << 17;
			SEC[s][i] = (uint8_t)(x >> 24);
		}
	for (int i = 0; i < 100; i++)
		MSG[i] = (uint8_t)i;
	for (int s = 0; s < 2; s++) {
		KEM(keypair_derand)(kem_pk[s], kem_sk[s], SEC[s]);
		ml_dsa_65_keygen(dsa_vk[s], dsa_sk[s], SEC[s]);
	}
	uint8_t ss[32];
	KEM(enc_derand)(kem_ct, ss, kem_pk[0], SEC[0] + 32);
}

#define A(i, v) args[i] = (uint64_t)(uintptr_t)(v)

static int s_ctl(int s, uint64_t args[8], struct outbuf out[2])
{
	init_inputs();
	memcpy(b_coins, SEC[s], 64);
	A(0, b_coins);
	(void)out;
	return 0;
}
static int s_kem_keypair(int s, uint64_t args[8], struct outbuf out[2])
{
	init_inputs();
	memcpy(b_coins, SEC[s], 64);
	memset(b_pk, 0, sizeof b_pk), memset(b_sk, 0, sizeof b_sk);
	A(0, b_pk), A(1, b_sk), A(2, b_coins);
	out[0] = (struct outbuf){b_pk, 1184};
	out[1] = (struct outbuf){b_sk, 2400};
	return 0;
}
static int s_kem_enc(int s, uint64_t args[8], struct outbuf out[2])
{
	init_inputs();
	memcpy(b_pk, kem_pk[0], 1184);
	memcpy(b_coins, SEC[s] + 32, 32);
	memset(b_ct, 0, sizeof b_ct), memset(b_ss, 0, sizeof b_ss);
	A(0, b_ct), A(1, b_ss), A(2, b_pk), A(3, b_coins);
	out[0] = (struct outbuf){b_ct, 1088};
	out[1] = (struct outbuf){b_ss, 32};
	return 0;
}
static int s_kem_dec(int s, uint64_t args[8], struct outbuf out[2])
{
	init_inputs();
	memcpy(b_sk, kem_sk[s], 2400);
	memset(b_ss, 0, sizeof b_ss);
	A(0, b_ss), A(1, kem_ct), A(2, b_sk);
	out[0] = (struct outbuf){b_ss, 32};
	return 0;
}
static int s_dsa_keygen(int s, uint64_t args[8], struct outbuf out[2])
{
	init_inputs();
	memcpy(b_coins, SEC[s], 32);
	memset(b_pk, 0, sizeof b_pk), memset(b_sk, 0, sizeof b_sk);
	A(0, b_pk), A(1, b_sk), A(2, b_coins);
	out[0] = (struct outbuf){b_pk, 1952};
	out[1] = (struct outbuf){b_sk, 4032};
	return 0;
}
static int s_dsa_sign(int s, uint64_t args[8], struct outbuf out[2])
{
	init_inputs();
	memcpy(b_sk, dsa_sk[s], 4032);
	memset(b_sig, 0, sizeof b_sig);
	A(0, b_sig), A(1, b_sk), A(2, CTX), A(3, MSG), args[4] = sizeof MSG, A(5, RND);
	out[0] = (struct outbuf){b_sig, 3309};
	return 0;
}

static const struct target targets[] = {
	{"ctl_leak (must show)", (void *)ctl_leak, s_ctl},
	{"ctl_clean (must be 0)", (void *)ctl_clean, s_ctl},
	{"mlkem768 keypair_derand", (void *)KEM(keypair_derand), s_kem_keypair},
	{"mlkem768 enc_derand", (void *)KEM(enc_derand), s_kem_enc},
	{"mlkem768 dec", (void *)KEM(dec), s_kem_dec},
	{"mldsa65 keygen", (void *)ml_dsa_65_keygen, s_dsa_keygen},
	{"mldsa65 sign", (void *)ml_dsa_65_sign, s_dsa_sign},
};
