/*
 * Targets: the secp256k1 library exports that take secret inputs
 * (src/c/jazz_exports.h). Secrets A and B are valid secret keys; every other
 * input is the same in all runs. Buffers are static, so their addresses are
 * the same in all runs.
 */
extern int64_t jz_seckey_verify(const uint8_t sk[32]);
extern int64_t jz_pubkey_create(uint8_t pk[64], const uint8_t sk[32]);
extern int64_t jz_ecdsa_sign(uint8_t sig[64], const uint8_t msg[32], const uint8_t sk[32],
			     const uint8_t nd[32], uint64_t has_nd);
extern int64_t jz_seckey_negate(uint8_t sk[32]);
extern int64_t jz_seckey_tweak_add(uint8_t sk[32], const uint8_t tweak[32]);
extern int64_t jz_seckey_tweak_mul(uint8_t sk[32], const uint8_t tweak[32]);
extern int64_t jz_keypair_create(uint8_t kp[96], const uint8_t sk[32]);
extern int64_t jz_keypair_sec(uint8_t out[32], const uint8_t kp[96]);
extern int64_t jz_keypair_xonly_tweak_add(uint8_t kp[96], const uint8_t tweak[32]);
extern void ctl_leak(void);
extern void ctl_clean(void);

static const uint8_t SK[2][32] = {
	{0x1f, 0x3a, 0x9c, 0x44, 0x07, 0xe1, 0x5b, 0x82, 0x6d, 0x90, 0x2e, 0xc3, 0x71, 0x18, 0xa4, 0x5f,
	 0x0b, 0xd7, 0x36, 0x99, 0xe2, 0x4c, 0x81, 0x6a, 0x13, 0xf5, 0x58, 0xbe, 0x27, 0x94, 0x0c, 0x61},
	{0x6b, 0x02, 0xd5, 0x7e, 0xa8, 0x33, 0xf1, 0x49, 0x9e, 0x24, 0xc7, 0x50, 0x0f, 0xbb, 0x86, 0x3d,
	 0xe4, 0x19, 0x72, 0xad, 0x45, 0x8c, 0x2f, 0xd0, 0x67, 0x0a, 0xb3, 0x5e, 0x91, 0xc8, 0x3b, 0x76},
};
static const uint8_t MSG[32] = {0xde, 0xad, 0xbe, 0xef, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
				13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28};
static const uint8_t TWEAK[32] = {0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42,
				  0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42,
				  0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42};
static const uint8_t ND_PUB[32] = {7};

static uint8_t b_sk[32], b_out[96], b_kp[96], b_nd[32];

#define A(i, v) args[i] = (uint64_t)(uintptr_t)(v)

static int s_seckey_verify(int s, uint64_t args[8], struct outbuf out[2])
{
	memcpy(b_sk, SK[s], 32);
	A(0, b_sk);
	(void)out;
	return 0;
}
static int s_pubkey_create(int s, uint64_t args[8], struct outbuf out[2])
{
	memcpy(b_sk, SK[s], 32);
	memset(b_out, 0, sizeof b_out);
	A(0, b_out), A(1, b_sk);
	out[0] = (struct outbuf){b_out, 64};
	return 0;
}
static int s_sign_sk(int s, uint64_t args[8], struct outbuf out[2])
{
	memcpy(b_sk, SK[s], 32);
	memcpy(b_nd, ND_PUB, 32);
	memset(b_out, 0, sizeof b_out);
	A(0, b_out), A(1, MSG), A(2, b_sk), A(3, b_nd), args[4] = 0;
	out[0] = (struct outbuf){b_out, 64};
	return 0;
}
static int s_sign_nd(int s, uint64_t args[8], struct outbuf out[2])
{
	memcpy(b_sk, SK[0], 32);
	memcpy(b_nd, SK[s], 32); /* nd is the secret that varies */
	memset(b_out, 0, sizeof b_out);
	A(0, b_out), A(1, MSG), A(2, b_sk), A(3, b_nd), args[4] = 1;
	out[0] = (struct outbuf){b_out, 64};
	return 0;
}
static int s_seckey_negate(int s, uint64_t args[8], struct outbuf out[2])
{
	memcpy(b_sk, SK[s], 32);
	A(0, b_sk);
	out[0] = (struct outbuf){b_sk, 32};
	return 0;
}
static int s_seckey_tweak_add(int s, uint64_t args[8], struct outbuf out[2])
{
	memcpy(b_sk, SK[s], 32);
	A(0, b_sk), A(1, TWEAK);
	out[0] = (struct outbuf){b_sk, 32};
	return 0;
}
static int s_seckey_tweak_mul(int s, uint64_t args[8], struct outbuf out[2])
{
	memcpy(b_sk, SK[s], 32);
	A(0, b_sk), A(1, TWEAK);
	out[0] = (struct outbuf){b_sk, 32};
	return 0;
}
static int s_keypair_create(int s, uint64_t args[8], struct outbuf out[2])
{
	memcpy(b_sk, SK[s], 32);
	memset(b_kp, 0, sizeof b_kp);
	A(0, b_kp), A(1, b_sk);
	out[0] = (struct outbuf){b_kp, 96};
	return 0;
}
static void make_kp(int s)
{
	memcpy(b_sk, SK[s], 32);
	if (jz_keypair_create(b_kp, b_sk) != 1) {
		fprintf(stderr, "keypair_create failed\n");
		exit(1);
	}
}
static int s_keypair_sec(int s, uint64_t args[8], struct outbuf out[2])
{
	make_kp(s);
	memset(b_out, 0, sizeof b_out);
	A(0, b_out), A(1, b_kp);
	out[0] = (struct outbuf){b_out, 32};
	return 0;
}
static int s_keypair_xonly_tweak_add(int s, uint64_t args[8], struct outbuf out[2])
{
	make_kp(s);
	A(0, b_kp), A(1, TWEAK);
	out[0] = (struct outbuf){b_kp, 96};
	return 0;
}

static const struct target targets[] = {
	{"ctl_leak (must show)", (void *)ctl_leak, s_seckey_verify},
	{"ctl_clean (must be 0)", (void *)ctl_clean, s_seckey_verify},
	{"seckey_verify", (void *)jz_seckey_verify, s_seckey_verify},
	{"pubkey_create", (void *)jz_pubkey_create, s_pubkey_create},
	{"ecdsa_sign (sk)", (void *)jz_ecdsa_sign, s_sign_sk},
	{"ecdsa_sign (nd)", (void *)jz_ecdsa_sign, s_sign_nd},
	{"seckey_negate", (void *)jz_seckey_negate, s_seckey_negate},
	{"seckey_tweak_add", (void *)jz_seckey_tweak_add, s_seckey_tweak_add},
	{"seckey_tweak_mul", (void *)jz_seckey_tweak_mul, s_seckey_tweak_mul},
	{"keypair_create", (void *)jz_keypair_create, s_keypair_create},
	{"keypair_sec", (void *)jz_keypair_sec, s_keypair_sec},
	{"keypair_xonly_tweak_add", (void *)jz_keypair_xonly_tweak_add, s_keypair_xonly_tweak_add},
};
