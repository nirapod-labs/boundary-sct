/*
 * equiv-rand: builds with a clearing option compute the outputs of the
 * build without one on random inputs (equiv.c uses the two fixed secrets
 * of the residue targets). One binary holds the build without clearing
 * and variants with exports renamed <name><suffix> (../tools/rename.py).
 *
 * For each input i < ITERS and each case, a variant runs on the inputs,
 * and at the addresses, of the build without clearing. A comparison fails
 * if a scalar result or any byte of the argument buffers (outputs, in-place
 * buffers, contexts, and the inputs, which must stay unchanged) differs.
 * x0 after a void export is not a result: it is reported separately, as
 * "x0 of void exports", and is not a failure.
 *
 *   -DLIB_SECP                 every export of the secp256k1 library
 *                              (secp256k1.jazz)
 *   -DLIB_SHA2 -DSHA2_UNIT=u   nirapod-sha2 unit u: every one-shot export,
 *                              and init + update + update + final of every
 *                              incremental family (40 of the 42 exports;
 *                              not the two *_init_from)
 *
 * With -DTARGETS_H (and probe_*.S linked, for the controls it declares),
 * the inputs of equiv.c are run first, with the outputs and x0 counted
 * separately.
 *
 * Inputs come from splitmix64(SEED). The first inputs are edge cases
 * (secp256k1: secret key 0, n, 2^256-1, n-1; tweak 0, n, n - sk;
 * sha2: lengths at the block and padding boundaries).
 *
 * Usage: equiv-rand SEED ITERS SUFFIX...   Exit status 0 iff all agree.
 */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t fn5(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#define P(x) ((uint64_t)(uintptr_t)(x))

static uint64_t rng;
static uint64_t next(void)
{
	uint64_t z = (rng += 0x9e3779b97f4a7c15ULL);
	z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
	z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
	return z ^ (z >> 31);
}
static void fill(uint8_t *p, size_t n)
{
	for (size_t i = 0; i < n; i++)
		p[i] = (uint8_t)next();
}

static fn5 *sym(const char *name, const char *op, const char *suffix)
{
	char s[256];
	snprintf(s, sizeof s, "%s%s%s", name, op, suffix);
	void *f = dlsym(RTLD_DEFAULT, s);
	if (!f) {
		fprintf(stderr, "missing %s\n", s);
		exit(2);
	}
	return (fn5 *)f;
}

/* Every buffer an export reads or writes. One instance, so addresses are
 * the same in every run; compared whole after each run. */
static struct work {
	uint8_t a[1024], b[4096], c[1024];
	uint64_t acc[12], lanes[2][8];
} w, w0;

/* A case: one export, or one sequence of exports of an incremental family.
 * run returns the scalar result; *is_void is set when there is none. */
struct kase {
	const char *name;
	uint64_t (*run)(const char *name, const char *sfx, int *is_void);
};

#if defined(LIB_SECP)

static const uint8_t N[32] = {0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
			      0xff, 0xff, 0xff, 0xff, 0xfe, 0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48,
			      0xa0, 0x3b, 0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36, 0x41, 0x41};

static struct {
	uint8_t sk[32], tw[32], msg[32], nd[32], pk[64], x[32], vsig[64], nsig[64], kp[96];
	uint64_t has_nd, y_odd, acc[12], gacc[12];
} in;

/* r = a - b over 32-byte big-endian strings, mod 2^256 */
static void sub256(uint8_t r[32], const uint8_t a[32], const uint8_t b[32])
{
	int borrow = 0;
	for (int i = 31; i >= 0; i--) {
		int d = a[i] - b[i] - borrow;
		borrow = d < 0;
		r[i] = (uint8_t)d;
	}
}

static void make_input(int i)
{
	fill(in.sk, 32), fill(in.tw, 32), fill(in.msg, 32), fill(in.nd, 32);
	switch (i) {
	case 0: memset(in.sk, 0, 32); break;
	case 1: memcpy(in.sk, N, 32); break;
	case 2: memset(in.sk, 0xff, 32); break;
	case 3: sub256(in.sk, N, (const uint8_t[32]){[31] = 1}); break;
	case 4: memset(in.tw, 0, 32); break;
	case 5: memcpy(in.tw, N, 32); break;
	case 6: sub256(in.tw, N, in.sk); break;
	}
	in.has_nd = i & 1;
	in.y_odd = (i >> 1) & 1;
	memset(in.pk, 0, 64);
	sym("jz_pubkey_create", "", "")(P(in.pk), P(in.sk), 0, 0, 0);
	if (i % 5 == 4)
		fill(in.pk, 64); /* not on the curve, almost surely */
	if (i % 2 == 0)
		memcpy(in.x, in.pk, 32);
	else
		fill(in.x, 32);
	/* a valid signature, with one bit flipped for every third input */
	memset(in.vsig, 0, 64);
	sym("jz_ecdsa_sign", "", "")(P(in.vsig), P(in.msg), P(in.sk), P(in.nd), in.has_nd);
	if (i % 3 == 2)
		in.vsig[next() % 64] ^= (uint8_t)(1u << (next() % 8));
	/* R, S < n; S above n/2 for odd i, so sig_normalize changes it */
	fill(in.nsig, 64);
	in.nsig[0] &= 0x7f;
	in.nsig[32] = i & 1 ? (uint8_t)(0x80 + next() % 0x7f) : in.nsig[32] & 0x7f;
	memset(in.kp, 0, 96);
	sym("jz_keypair_create", "", "")(P(in.kp), P(in.sk), 0, 0, 0);
	for (int k = 0; k < 12; k++)
		in.acc[k] = i % 2 ? next() : 0;
	memset(in.gacc, 0, sizeof in.gacc);
	if (i % 2)
		for (int k = 0; k < 12; k++)
			in.gacc[k] = next();
	else
		sym("jz_pubkey_combine_add", "", "")(P(in.gacc), P(in.pk), 0, 0, 0);
}

#define CP(dst, src) memcpy(dst, src, sizeof src)
#define CALL(...) sym(name, "", sfx)(__VA_ARGS__)
#define CASE(f) static uint64_t f(const char *name, const char *sfx, int *is_void)
#define UNUSED (void)is_void

CASE(c_sk) { UNUSED; CP(w.a, in.sk); return CALL(P(w.a), 0, 0, 0, 0); }
CASE(c_sk_out) { UNUSED; CP(w.b, in.sk); return CALL(P(w.a), P(w.b), 0, 0, 0); }
CASE(c_decompress) { UNUSED; CP(w.b, in.x); return CALL(P(w.a), P(w.b), in.y_odd, 0, 0); }
CASE(c_pk) { UNUSED; CP(w.a, in.pk); return CALL(P(w.a), 0, 0, 0, 0); }
CASE(c_scalar) { UNUSED; CP(w.a, in.tw); return CALL(P(w.a), 0, 0, 0, 0); }
CASE(c_normalize) { UNUSED; CP(w.a, in.nsig); return CALL(P(w.a), 0, 0, 0, 0); }
CASE(c_sign)
{
	UNUSED;
	CP(w.b, in.msg), CP(w.c, in.sk), memcpy(w.c + 32, in.nd, 32);
	return CALL(P(w.a), P(w.b), P(w.c), P(w.c + 32), in.has_nd);
}
CASE(c_verify)
{
	UNUSED;
	CP(w.a, in.vsig), CP(w.b, in.msg), CP(w.c, in.pk);
	return CALL(P(w.a), P(w.b), P(w.c), 0, 0);
}
CASE(c_sk_tw) { UNUSED; CP(w.a, in.sk), CP(w.b, in.tw); return CALL(P(w.a), P(w.b), 0, 0, 0); }
CASE(c_pk_out) { UNUSED; CP(w.b, in.pk); return CALL(P(w.a), P(w.b), 0, 0, 0); }
CASE(c_pk_tw) { UNUSED; CP(w.b, in.pk), CP(w.c, in.tw); return CALL(P(w.a), P(w.b), P(w.c), 0, 0); }
CASE(c_combine_add) { UNUSED; CP(w.acc, in.acc), CP(w.b, in.pk); return CALL(P(w.acc), P(w.b), 0, 0, 0); }
CASE(c_combine_get) { UNUSED; CP(w.acc, in.gacc); return CALL(P(w.a), P(w.acc), 0, 0, 0); }
CASE(c_kp_sec) { UNUSED; CP(w.b, in.kp); return CALL(P(w.a), P(w.b), 0, 0, 0); }
CASE(c_kp_tw) { UNUSED; CP(w.a, in.kp), CP(w.b, in.tw); return CALL(P(w.a), P(w.b), 0, 0, 0); }

static const struct kase cases[] = {
	{"jz_seckey_verify", c_sk},
	{"jz_pubkey_create", c_sk_out},
	{"jz_pubkey_decompress", c_decompress},
	{"jz_pubkey_check", c_pk},
	{"jz_scalar_check", c_scalar},
	{"jz_sig_normalize", c_normalize},
	{"jz_ecdsa_sign", c_sign},
	{"jz_ecdsa_verify", c_verify},
	{"jz_seckey_negate", c_sk},
	{"jz_seckey_tweak_add", c_sk_tw},
	{"jz_seckey_tweak_mul", c_sk_tw},
	{"jz_pubkey_negate", c_pk_out},
	{"jz_pubkey_tweak_add", c_pk_tw},
	{"jz_pubkey_tweak_mul", c_pk_tw},
	{"jz_pubkey_combine_add", c_combine_add},
	{"jz_pubkey_combine_get", c_combine_get},
	{"jz_keypair_create", c_sk_out},
	{"jz_keypair_sec", c_kp_sec},
	{"jz_keypair_xonly_tweak_add", c_kp_tw},
};

#elif defined(LIB_SHA2)

#define STR_(x) #x
#define STR(x) STR_(x)
#define NAME(op) "nirapod_sha2_jz_" STR(SHA2_UNIT) "__" op

#define MSG_MAX 400
static const uint64_t EDGE[] = {0, 1, 55, 56, 63, 64, 65, 111, 112, 127, 128, 129, 255, 256};
#define NEDGE (sizeof EDGE / sizeof EDGE[0])
static struct {
	uint8_t msg[8][MSG_MAX], key[300];
	uint64_t len, key_len, split;
} in;

static void make_input(int i)
{
	fill(&in.msg[0][0], sizeof in.msg), fill(in.key, sizeof in.key);
	in.len = i < (int)NEDGE ? EDGE[i] : next() % (MSG_MAX + 1);
	in.key_len = i < (int)NEDGE ? EDGE[NEDGE - 1 - i] : next() % (sizeof in.key + 1);
	in.split = next() % (in.len + 1);
}

#define CASE(f) static uint64_t f(const char *name, const char *sfx, int *is_void)
#define OP(op) sym(name, op, sfx)

/* one-shot: hash (out, in, len); hmac (out, key, key_len, msg, msg_len);
 * lanes (out, table of lane pointers, len) */
CASE(c_hash)
{
	*is_void = 1;
	memcpy(w.b, in.msg[0], in.len);
	return OP("")(P(w.a), P(w.b), in.len, 0, 0);
}
CASE(c_hmac)
{
	*is_void = 1;
	memcpy(w.b, in.key, in.key_len), memcpy(w.c, in.msg[0], in.len);
	return OP("")(P(w.a), P(w.b), in.key_len, P(w.c), in.len);
}
static void lanes(int n, uint64_t off)
{
	for (int k = 0; k < n; k++) {
		memcpy(w.b + k * MSG_MAX, in.msg[k], in.len);
		w.lanes[0][k] = P(w.b + k * MSG_MAX);
		w.lanes[1][k] = P(w.b + k * MSG_MAX + off);
	}
}
CASE(c_lanes8) { *is_void = 1; lanes(8, 0); return OP("")(P(w.a), P(w.lanes[0]), in.len, 0, 0); }
CASE(c_lanes4) { *is_void = 1; lanes(4, 0); return OP("")(P(w.a), P(w.lanes[0]), in.len, 0, 0); }

/* incremental: init, update (first split bytes), update (the rest), final;
 * the result packs the three statuses */
CASE(c_inc)
{
	(void)is_void;
	memcpy(w.b, in.msg[0], in.len);
	OP("_init")(P(w.c), 0, 0, 0, 0);
	uint64_t s1 = OP("_update")(P(w.c), P(w.b), in.split, 0, 0);
	uint64_t s2 = OP("_update")(P(w.c), P(w.b + in.split), in.len - in.split, 0, 0);
	uint64_t s3 = OP("_final")(P(w.c), P(w.a), 0, 0, 0);
	return s1 | s2 << 8 | s3 << 16;
}
CASE(c_hinc)
{
	(void)is_void;
	memcpy(w.b, in.msg[0], in.len), memcpy(w.b + MSG_MAX, in.key, in.key_len);
	OP("_init")(P(w.c), P(w.b + MSG_MAX), in.key_len, 0, 0);
	uint64_t s1 = OP("_update")(P(w.c), P(w.b), in.split, 0, 0);
	uint64_t s2 = OP("_update")(P(w.c), P(w.b + in.split), in.len - in.split, 0, 0);
	uint64_t s3 = OP("_final")(P(w.c), P(w.a), 0, 0, 0);
	return s1 | s2 << 8 | s3 << 16;
}
static uint64_t linc(int n, const char *name, const char *sfx)
{
	lanes(n, in.split);
	OP("_init")(P(w.c), 0, 0, 0, 0);
	uint64_t s1 = OP("_update")(P(w.c), P(w.lanes[0]), in.split, 0, 0);
	uint64_t s2 = OP("_update")(P(w.c), P(w.lanes[1]), in.len - in.split, 0, 0);
	uint64_t s3 = OP("_final")(P(w.c), P(w.a), 0, 0, 0);
	return s1 | s2 << 8 | s3 << 16;
}
CASE(c_linc8) { (void)is_void; return linc(8, name, sfx); }
CASE(c_linc4) { (void)is_void; return linc(4, name, sfx); }

static const struct kase cases[] = {
	{NAME("sha224"), c_hash},	   {NAME("sha256"), c_hash},	     {NAME("sha384"), c_hash},
	{NAME("sha512"), c_hash},	   {NAME("sha512_224"), c_hash},    {NAME("sha512_256"), c_hash},
	{NAME("hmac_sha256"), c_hmac},	   {NAME("hmac_sha512"), c_hmac},   {NAME("sha256_x8"), c_lanes8},
	{NAME("sha512_x4"), c_lanes4},	   {NAME("sha224"), c_inc},	     {NAME("sha256"), c_inc},
	{NAME("sha384"), c_inc},	   {NAME("sha512"), c_inc},	     {NAME("sha512_224"), c_inc},
	{NAME("sha512_256"), c_inc},	   {NAME("hmac_sha256"), c_hinc},   {NAME("hmac_sha512"), c_hinc},
	{NAME("sha256_x8"), c_linc8},	   {NAME("sha512_x4"), c_linc4},
};

#else
#error "define LIB_SECP or LIB_SHA2"
#endif

#define NCASE (sizeof cases / sizeof cases[0])

#ifdef TARGETS_H
/*
 * The inputs of equiv.c (the residue targets, secrets A and B), with
 * outputs and x0 counted apart, since x0 after a void export is not a
 * result.
 */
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

static void fixed(int nv, char **sfx)
{
	static uint8_t ref[2][1 << 16];
	int checked = 0, outdiff = 0, x0diff = 0;
	for (size_t i = 0; i < sizeof targets / sizeof targets[0]; i++) {
		const struct target *tg = &targets[i];
		Dl_info info;
		if (strncmp(tg->name, "ctl_", 4) == 0)
			continue;
		if (!dladdr(tg->fn, &info) || !info.dli_sname)
			exit(2);
		for (int s = 0; s < 2; s++) {
			uint64_t args[8] = {0};
			struct outbuf out[2] = {{0}};
			tg->setup(s, args, out);
			uint64_t r0 = ((fn5 *)tg->fn)(args[0], args[1], args[2], args[3], args[4]);
			for (int k = 0; k < 2; k++)
				if (out[k].n)
					memcpy(ref[k], out[k].p, out[k].n);
			for (int v = 0; v < nv; v++) {
				memset(args, 0, sizeof args), memset(out, 0, sizeof out);
				tg->setup(s, args, out);
				uint64_t r = sym(info.dli_sname, "", sfx[v])(args[0], args[1], args[2], args[3], args[4]);
				int od = 0;
				for (int k = 0; k < 2; k++)
					od |= out[k].n && memcmp(ref[k], out[k].p, out[k].n) != 0;
				checked++, outdiff += od, x0diff += r != r0;
				if (od || r != r0)
					printf("fixed: %s secret %c variant %s: outputs %s, x0 %s (%#llx, unmodified %#llx)\n",
					       tg->name, "AB"[s], sfx[v], od ? "DIFFER" : "equal", r != r0 ? "differs" : "equal",
					       (unsigned long long)r, (unsigned long long)r0);
			}
		}
	}
	printf("fixed secrets A, B: %d comparisons, outputs differ in %d, x0 differs in %d\n", checked, outdiff,
	       x0diff);
}
#endif

static uint64_t run(const struct kase *c, const char *sfx, int *is_void)
{
	memset(&w, 0, sizeof w);
	*is_void = 0;
	return c->run(c->name, sfx, is_void);
}

int main(int argc, char **argv)
{
	if (argc < 4 || argc > 11) {
		fprintf(stderr, "usage: %s SEED ITERS SUFFIX... (at most 8)\n", argv[0]);
		return 2;
	}
	uint64_t seed = strtoull(argv[1], NULL, 0);
	int iters = atoi(argv[2]);
	int bad = 0, checked = 0, x0void = 0, voids = 0, shown[NCASE] = {0};
#ifdef TARGETS_H
	fixed(argc - 3, argv + 3);
#endif
	rng = seed;
	for (int i = 0; i < iters; i++) {
		make_input(i);
		for (size_t c = 0; c < NCASE; c++) {
			int is_void;
			uint64_t r0 = run(&cases[c], "", &is_void);
			w0 = w;
			for (int v = 3; v < argc; v++) {
				uint64_t r = run(&cases[c], argv[v], &is_void);
				int ok = (is_void || r == r0) && memcmp(&w0, &w, sizeof w) == 0;
				checked++;
				if (is_void)
					voids++, x0void += r != r0;
				if (!ok) {
					bad++;
					if (shown[c]++ < 3)
						printf("DIFFER %s%s input %d variant %s\n", cases[c].name,
						       is_void ? "" : " (result or buffers)", i, argv[v]);
				}
			}
		}
	}
	printf("equiv-rand: seed %#llx, %d inputs x %zu cases x %d variants: %d comparisons, %d differ",
	       (unsigned long long)seed, iters, NCASE, argc - 3, checked, bad);
	if (voids)
		printf("; x0 of void exports (not a result) differs in %d of %d", x0void, voids);
	printf("\n");
	return bad != 0;
}
