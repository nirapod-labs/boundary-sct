/*
 * check-outputs: every copy in a bench-barriers binary computes what the
 * build without clearing computes, before any timing.
 *
 * Linked like bench-barriers: the build without clearing under its C names
 * and the other copies renamed with one suffix each. For each input below
 * it calls the export in every copy and compares the return value and all
 * output bytes with those of the base copy.
 *
 *   check-outputs SUFFIX...
 *
 * Inputs:
 *   - every target of TARGETS_H (ctl_* left out) with s = 0 and s = 1;
 *   - control program (BP_CTL): f on seven values of x, whose result must
 *     also equal 2x + 6 mod 2^64;
 *   - secp256k1: seckey_verify on 0, 1, n - 1, n, n + 1 and 2^256 - 1
 *     (n the group order), and seckey_tweak_add on pairs whose sum is
 *     valid, whose sum is 0 mod n, whose tweak is n, and whose key is 0.
 * Prints one line per input with the base result; exits 1 if a copy
 * differs (or f differs from 2x + 6).
 */
#include <dlfcn.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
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

#define MAXV 16
#define MAXOUT 128

typedef uint64_t fn6(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

struct res {
	uint64_t r;
	size_t n[2];
	uint8_t o[2][MAXOUT];
};

static int nv, failures, checks;
static const char *vname[MAXV] = {"base"};

static void *variant(void *base, const char *suffix)
{
	Dl_info info;
	char name[256];
	if (!dladdr(base, &info) || !info.dli_sname) {
		fprintf(stderr, "no symbol for %p\n", base);
		exit(1);
	}
	snprintf(name, sizeof name, "%s%s", info.dli_sname, suffix);
	void *f = dlsym(RTLD_DEFAULT, name);
	if (!f) {
		fprintf(stderr, "missing %s\n", name);
		exit(1);
	}
	return f;
}

static void hex(char *dst, const uint8_t *p, size_t n)
{
	for (size_t i = 0; i < n; i++)
		sprintf(dst + 2 * i, "%02x", p[i]);
	dst[2 * n] = 0;
}

/* Compare res[1..nv-1] with res[0] and print one line. */
static void report(const char *name, const char *input, const struct res *res)
{
	char diff[256] = "";
	for (int v = 1; v < nv; v++) {
		int same = res[v].r == res[0].r;
		for (int i = 0; i < 2; i++)
			same = same && res[v].n[i] == res[0].n[i]
			       && memcmp(res[v].o[i], res[0].o[i], res[0].n[i]) == 0;
		if (!same) {
			strncat(diff, " ", sizeof diff - strlen(diff) - 1);
			strncat(diff, vname[v], sizeof diff - strlen(diff) - 1);
			failures++;
		}
		checks++;
	}
	char o[2 * MAXOUT + 1] = "-";
	if (res[0].n[0])
		hex(o, res[0].o[0], res[0].n[0]);
	printf("%s\t%s\tret %" PRId64 "\tout %s\t%s%s\n", name, input, (int64_t)res[0].r, o,
	       diff[0] ? "DIFFERS:" : "same in all copies", diff);
}

static void call(fn6 *f, const uint64_t a[8], const struct outbuf out[2], struct res *res)
{
	res->r = f(a[0], a[1], a[2], a[3], a[4], a[5]);
	for (int i = 0; i < 2; i++) {
		if (out[i].n > MAXOUT) {
			fprintf(stderr, "output too long\n");
			exit(1);
		}
		res->n[i] = out[i].n;
		if (out[i].n)
			memcpy(res->o[i], out[i].p, out[i].n);
	}
}

/* Targets of TARGETS_H with s = 0 and 1; setup runs again before every call. */
static void table_targets(void)
{
	for (size_t t = 0; t < sizeof targets / sizeof targets[0]; t++) {
		const struct target *tg = &targets[t];
		if (strncmp(tg->name, "ctl_", 4) == 0)
			continue;
		fn6 *f[MAXV];
		f[0] = (fn6 *)tg->fn;
		for (int v = 1; v < nv; v++)
			f[v] = (fn6 *)variant(tg->fn, vname[v]);
		for (int s = 0; s < 2; s++) {
			struct res res[MAXV];
			for (int v = 0; v < nv; v++) {
				uint64_t args[8] = {0};
				struct outbuf out[2];
				memset(out, 0, sizeof out);
				tg->setup(s, args, out);
				call(f[v], args, out, &res[v]);
			}
			char input[16];
			snprintf(input, sizeof input, "s=%d", s);
			report(tg->name, input, res);
		}
	}
}

#if defined(BP_CTL)
static void extra(void)
{
	static const uint64_t xs[] = {0, 1, 41, 0xffffffffu, 0x7fffffffffffffffu,
				      0xffffffffffffffffu, 0x0123456789abcdefu};
	fn6 *fv[MAXV];
	fv[0] = (fn6 *)f;
	for (int v = 1; v < nv; v++)
		fv[v] = (fn6 *)variant((void *)f, vname[v]);
	for (size_t i = 0; i < sizeof xs / sizeof xs[0]; i++) {
		struct res res[MAXV];
		uint64_t a[8] = {xs[i]};
		struct outbuf out[2];
		memset(out, 0, sizeof out);
		for (int v = 0; v < nv; v++)
			call(fv[v], a, out, &res[v]);
		char input[40];
		snprintf(input, sizeof input, "x=%#" PRIx64, xs[i]);
		report("f", input, res);
		if (res[0].r != 2 * xs[i] + 6) {
			printf("f(%#" PRIx64 ") = %#" PRIx64 ", not 2x + 6\n", xs[i], res[0].r);
			failures++;
		}
	}
}
#else
/* Big-endian 32-byte scalars; N is the order of secp256k1's group. */
static const uint8_t N[32] = {0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
			      0xff, 0xff, 0xff, 0xff, 0xfe, 0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48,
			      0xa0, 0x3b, 0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36, 0x41, 0x41};

/* x = N + d for a small signed d, big-endian. */
static void n_plus(uint8_t x[32], int d)
{
	int c = d;
	for (int i = 31; i >= 0; i--) {
		int v = N[i] + c;
		c = v < 0 ? -1 : v >> 8;
		x[i] = (uint8_t)v;
	}
}
static void small(uint8_t x[32], int v)
{
	memset(x, 0, 32);
	x[31] = (uint8_t)v;
}

static void extra(void)
{
	fn6 *fv[MAXV], *ft[MAXV];
	fv[0] = (fn6 *)jz_seckey_verify;
	ft[0] = (fn6 *)jz_seckey_tweak_add;
	for (int v = 1; v < nv; v++) {
		fv[v] = (fn6 *)variant((void *)jz_seckey_verify, vname[v]);
		ft[v] = (fn6 *)variant((void *)jz_seckey_tweak_add, vname[v]);
	}
	static uint8_t key[32], tw[32];
	struct outbuf none[2], sk[2];
	memset(none, 0, sizeof none);
	memset(sk, 0, sizeof sk);
	sk[0] = (struct outbuf){key, 32};

	struct { const char *name; int kind, a; } keys[] = {
		{"0", 0, 0}, {"1", 0, 1}, {"n-1", 1, -1}, {"n", 1, 0}, {"n+1", 1, 1}, {"2^256-1", 2, 0},
		{"SK[0]", 3, 0}, {"SK[1]", 3, 1},
	};
	for (size_t i = 0; i < sizeof keys / sizeof keys[0]; i++) {
		struct res res[MAXV];
		for (int v = 0; v < nv; v++) {
			switch (keys[i].kind) {
			case 0: small(key, keys[i].a); break;
			case 1: n_plus(key, keys[i].a); break;
			case 2: memset(key, 0xff, 32); break;
			case 3: memcpy(key, SK[keys[i].a], 32); break;
			}
			uint64_t a[8] = {(uint64_t)(uintptr_t)key};
			call(fv[v], a, none, &res[v]);
		}
		char input[40];
		snprintf(input, sizeof input, "key=%s", keys[i].name);
		report("seckey_verify", input, res);
	}

	/* sk + tweak: valid; 0 mod n; tweak = n (out of range); key = 0 */
	struct { const char *name; int k, ka, t, ta; } pairs[] = {
		{"SK[0]+TWEAK", 3, 0, 4, 0}, {"SK[1]+TWEAK", 3, 1, 4, 0}, {"SK[0]+0", 3, 0, 0, 0},
		{"1+(n-2)", 0, 1, 1, -2},    {"(n-1)+1", 1, -1, 0, 1},    {"1+(n-1)", 0, 1, 1, -1},
		{"SK[0]+n", 3, 0, 1, 0},     {"0+TWEAK", 0, 0, 4, 0},     {"(n-1)+(n-1)", 1, -1, 1, -1},
	};
	for (size_t i = 0; i < sizeof pairs / sizeof pairs[0]; i++) {
		struct res res[MAXV];
		for (int v = 0; v < nv; v++) {
			switch (pairs[i].k) {
			case 0: small(key, pairs[i].ka); break;
			case 1: n_plus(key, pairs[i].ka); break;
			case 3: memcpy(key, SK[pairs[i].ka], 32); break;
			}
			switch (pairs[i].t) {
			case 0: small(tw, pairs[i].ta); break;
			case 1: n_plus(tw, pairs[i].ta); break;
			case 4: memcpy(tw, TWEAK, 32); break;
			}
			uint64_t a[8] = {(uint64_t)(uintptr_t)key, (uint64_t)(uintptr_t)tw};
			call(ft[v], a, sk, &res[v]);
		}
		char input[40];
		snprintf(input, sizeof input, "sk+tweak=%s", pairs[i].name);
		report("seckey_tweak_add", input, res);
	}
}
#endif

int main(int argc, char **argv)
{
	nv = argc;
	if (nv > MAXV) {
		fprintf(stderr, "too many copies\n");
		return 1;
	}
	for (int v = 1; v < nv; v++)
		vname[v] = argv[v];
	table_targets();
	extra();
	printf("%d comparisons against the base copy, %d differences\n", checks, failures);
	return failures != 0;
}
