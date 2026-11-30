/*
 * bench-pass targets that the headers of ../residue do not have.
 *
 *   BP_SHA2  nirapod-sha2, the raw Jasmin exports of one unit (SHA2_UNIT):
 *            short calls on 32-byte inputs (one block) and long calls on
 *            16 KiB.
 *   BP_CTL   ../checker/boundary-control.jazz: export f (x + 1, two
 *            internal calls, no memory). Its export k calls #randombytes
 *            and is not timed; the stub below only satisfies the linker.
 *
 * secp256k1 and libjade use ../residue/targets_*.h unchanged.
 */
#include <stdint.h>
#include <string.h>

#define A(i, v) args[i] = (uint64_t)(uintptr_t)(v)

#if defined(BP_SHA2)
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

#define LONG_LEN 16384
static uint8_t b_in[LONG_LEN], b_key[32], b_out[64];

static void init_inputs(void)
{
	static int done;
	if (done)
		return;
	done = 1;
	uint64_t x = 0x9e3779b97f4a7c15ULL;
	for (int i = 0; i < LONG_LEN; i++) {
		x ^= x << 13, x ^= x >> 7, x ^= x << 17;
		b_in[i] = (uint8_t)(x >> 24);
	}
	for (int i = 0; i < 32; i++)
		b_key[i] = (uint8_t)(i * 37 + 11);
}
static int s_hash(uint64_t len, uint64_t args[8])
{
	init_inputs();
	A(0, b_out), A(1, b_in), args[2] = len;
	return 0;
}
static int s_hmac(uint64_t len, uint64_t args[8])
{
	init_inputs();
	A(0, b_out), A(1, b_key), args[2] = 32, A(3, b_in), args[4] = len;
	return 0;
}
static int s_hash_32(int s, uint64_t args[8], struct outbuf out[2]) { (void)s, (void)out; return s_hash(32, args); }
static int s_hash_16k(int s, uint64_t args[8], struct outbuf out[2]) { (void)s, (void)out; return s_hash(LONG_LEN, args); }
static int s_hmac_32(int s, uint64_t args[8], struct outbuf out[2]) { (void)s, (void)out; return s_hmac(32, args); }
static int s_hmac_16k(int s, uint64_t args[8], struct outbuf out[2]) { (void)s, (void)out; return s_hmac(LONG_LEN, args); }

static const struct target targets[] = {
	{"sha256 32B", (void *)RAW(sha256), s_hash_32},
	{"sha512 32B", (void *)RAW(sha512), s_hash_32},
	{"hmac_sha256 32B", (void *)RAW(hmac_sha256), s_hmac_32},
	{"sha256 16KiB", (void *)RAW(sha256), s_hash_16k},
	{"sha512 16KiB", (void *)RAW(sha512), s_hash_16k},
	{"hmac_sha256 16KiB", (void *)RAW(hmac_sha256), s_hmac_16k},
};

#elif defined(BP_CTL)
extern uint64_t f(uint64_t x);
/* boundary-control.jazz's export k calls #randombytes; k is never called.
 * The asm label gives the exact symbol on Mach-O and ELF alike. */
void bp_randombytes_stub(void) __asm__("__jasmin_syscall_randombytes__");
void bp_randombytes_stub(void) { abort(); }

static int s_f(int s, uint64_t args[8], struct outbuf out[2])
{
	(void)s, (void)out;
	args[0] = 41;
	return 0;
}
static const struct target targets[] = {
	{"ctl f", (void *)f, s_f},
};
#else
#error "define BP_SHA2 or BP_CTL"
#endif
