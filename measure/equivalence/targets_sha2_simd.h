/*
 * Targets: the raw nirapod-sha2 exports of ../residue/targets_sha2.h
 * (one-shot SHA-256, SHA-512, HMAC-SHA-256, HMAC-SHA-512), plus the two
 * multi-way exports sha256_x8 and sha512_x4. In the NEON unit
 * (aarch64-scalar) only sha256_x8 uses vector registers; in the SHA-2
 * extension unit (aarch64-sha2) every export does. The one-shot rows alone
 * would leave the NEON kernel of aarch64-scalar unexercised.
 *
 * The secret is the message for the hashes and the multi-way exports (every
 * lane, 200 bytes, lane k rotated by k bytes) and the key for HMAC (37
 * bytes). Raw exports only: link the unit's assembly, not the C library.
 */
#include <stdint.h>
#include <string.h>

#ifndef SHA2_UNIT
#error "define SHA2_UNIT, e.g. aarch64_sha2"
#endif
#define CAT_(a, b) a##b
#define CAT(a, b) CAT_(a, b)
#define RAW(op) CAT(CAT(nirapod_sha2_jz_, SHA2_UNIT), CAT(__, op))

typedef void raw_hash(uint8_t *out, const uint8_t *in, uint64_t len);
typedef void raw_hmac(uint8_t *out, const uint8_t *key, uint64_t key_len, const uint8_t *msg,
		      uint64_t msg_len);
typedef void raw_lanes(uint8_t *out, const uint8_t *const *lanes, uint64_t len);
extern raw_hash RAW(sha256), RAW(sha512);
extern raw_hmac RAW(hmac_sha256), RAW(hmac_sha512);
extern raw_lanes RAW(sha256_x8), RAW(sha512_x4);
extern void ctl_leak(void);
extern void ctl_clean(void);

#define SECRET_LEN 200
#define KEY_LEN 37

static uint8_t SECRET[2][SECRET_LEN];
static uint8_t PUB_MSG[SECRET_LEN];
static uint8_t b_in[SECRET_LEN], b_out[64];
static uint8_t l_in[8][SECRET_LEN], l_out[256];
static const uint8_t *l_tab[8];

static void init_inputs(void)
{
	static int done;
	if (done)
		return;
	done = 1;
	/* the same byte strings as targets_sha2.h */
	uint64_t x = 0x9e3779b97f4a7c15ULL;
	for (int s = 0; s < 2; s++)
		for (int i = 0; i < SECRET_LEN; i++) {
			x ^= x << 13, x ^= x >> 7, x ^= x << 17;
			SECRET[s][i] = (uint8_t)(x >> 24) | 1;
		}
	for (int i = 0; i < SECRET_LEN; i++)
		PUB_MSG[i] = (uint8_t)(i * 7 + 3);
}

#define A(i, v) args[i] = (uint64_t)(uintptr_t)(v)

static int s_hash(int s, uint64_t args[8], struct outbuf out[2])
{
	init_inputs();
	memcpy(b_in, SECRET[s], SECRET_LEN);
	memset(b_out, 0, sizeof b_out);
	A(0, b_out), A(1, b_in), args[2] = SECRET_LEN;
	out[0] = (struct outbuf){b_out, 64};
	return 0;
}
static int s_hmac(int s, uint64_t args[8], struct outbuf out[2])
{
	init_inputs();
	memcpy(b_in, SECRET[s], KEY_LEN);
	memset(b_out, 0, sizeof b_out);
	A(0, b_out), A(1, b_in), args[2] = KEY_LEN, A(3, PUB_MSG), args[4] = SECRET_LEN;
	out[0] = (struct outbuf){b_out, 64};
	return 0;
}
static int s_lanes(int n, int s, uint64_t args[8], struct outbuf out[2])
{
	init_inputs();
	for (int k = 0; k < n; k++) {
		for (int i = 0; i < SECRET_LEN; i++)
			l_in[k][i] = SECRET[s][(i + k) % SECRET_LEN];
		l_tab[k] = l_in[k];
	}
	memset(l_out, 0, sizeof l_out);
	A(0, l_out), A(1, l_tab), args[2] = SECRET_LEN;
	out[0] = (struct outbuf){l_out, 256};
	return 0;
}
static int s_lanes8(int s, uint64_t args[8], struct outbuf out[2]) { return s_lanes(8, s, args, out); }
static int s_lanes4(int s, uint64_t args[8], struct outbuf out[2]) { return s_lanes(4, s, args, out); }

/* the controls read their 8 secret bytes from x0 */
static int s_ctl(int s, uint64_t args[8], struct outbuf out[2])
{
	init_inputs();
	memcpy(b_in, SECRET[s], SECRET_LEN);
	A(0, b_in);
	(void)out;
	return 0;
}

static const struct target targets[] = {
	{"ctl_leak (must show)", (void *)ctl_leak, s_ctl},
	{"ctl_clean (must be 0)", (void *)ctl_clean, s_ctl},
	{"raw sha256", (void *)RAW(sha256), s_hash},
	{"raw sha512", (void *)RAW(sha512), s_hash},
	{"raw hmac_sha256", (void *)RAW(hmac_sha256), s_hmac},
	{"raw hmac_sha512", (void *)RAW(hmac_sha512), s_hmac},
	{"raw sha256_x8", (void *)RAW(sha256_x8), s_lanes8},
	{"raw sha512_x4", (void *)RAW(sha512_x4), s_lanes4},
};
