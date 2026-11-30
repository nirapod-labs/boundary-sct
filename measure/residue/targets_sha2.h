/*
 * Targets: nirapod-sha2 (one-shot SHA-256, SHA-512, HMAC-SHA-256,
 * HMAC-SHA-512), at two levels:
 *
 *   raw   the Jasmin export of one unit, called directly: what the Jasmin
 *         code alone leaves at its `ret`
 *   api   the public function of nirapod/sha2.h: the export followed by
 *         the C layer's register clearing (capi/clear.c)
 *
 * The secret is the message for the hashes and the key for HMAC (37 bytes,
 * below both block sizes; the message is then public). Linked with
 * libnirapod_sha2_testing.a, which holds every unit built for the host.
 */
#include <nirapod/sha2.h>

#ifndef SHA2_UNIT
#error "define SHA2_UNIT, e.g. aarch64_sha2"
#endif
#define CAT_(a, b) a##b
#define CAT(a, b) CAT_(a, b)
#define RAW(op) CAT(CAT(nirapod_sha2_jz_, SHA2_UNIT), CAT(__, op))

typedef void raw_hash(uint8_t *out, const uint8_t *in, uint64_t len);
typedef void raw_hmac(uint8_t *out, const uint8_t *key, uint64_t key_len, const uint8_t *msg,
		      uint64_t msg_len);
extern raw_hash RAW(sha256), RAW(sha512);
extern raw_hmac RAW(hmac_sha256), RAW(hmac_sha512);
extern void ctl_leak(void);
extern void ctl_clean(void);

#define SECRET_LEN 200
#define KEY_LEN 37

static uint8_t SECRET[2][SECRET_LEN];
static uint8_t PUB_MSG[SECRET_LEN];
static uint8_t b_in[SECRET_LEN], b_out[64];

static void init_inputs(void)
{
	static int done;
	if (done)
		return;
	done = 1;
	/* fixed, distinct byte strings (xorshift); no zero runs */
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

/* the controls read their 8 secret bytes from x0 */
static int s_ctl(int s, uint64_t args[8], struct outbuf out[2])
{
	init_inputs();
	memcpy(b_in, SECRET[s], SECRET_LEN);
	A(0, b_in);
	(void)out;
	return 0;
}

#define STR_(x) #x
#define STR(x) STR_(x)
static const struct target targets[] = {
	{"ctl_leak (must show)", (void *)ctl_leak, s_ctl},
	{"ctl_clean (must be 0)", (void *)ctl_clean, s_ctl},
	{"raw sha256", (void *)RAW(sha256), s_hash},
	{"raw sha512", (void *)RAW(sha512), s_hash},
	{"raw hmac_sha256", (void *)RAW(hmac_sha256), s_hmac},
	{"raw hmac_sha512", (void *)RAW(hmac_sha512), s_hmac},
#ifndef RAW_ONLY
	{"api sha256", (void *)nirapod_sha2_sha256, s_hash},
	{"api sha512", (void *)nirapod_sha2_sha512, s_hash},
	{"api hmac_sha256", (void *)nirapod_sha2_hmac_sha256, s_hmac},
	{"api hmac_sha512", (void *)nirapod_sha2_hmac_sha512, s_hmac},
#endif
};
