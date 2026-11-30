/*
 * bench-pass: cost per call of the compiled exit protocol (jasminc
 * -clear-regs, -clear-regs-fence), paired, with raw per-batch output.
 *
 * One binary holds one library several times: the build without clearing
 * (the symbols of TARGETS_H) and copies renamed by
 * `../tools/rename.py in.s out.s SUFFIX` (renaming only, no code change).
 * run.sh uses the suffixes __aa (a second copy of the no-clearing build,
 * the A/A control: same code, other address), __cr and __crf.
 *
 * For each selected target (set up once with secret 0):
 *   1. calibrate n, the calls per batch, so that a batch of the base build
 *      takes about BATCH_US;
 *   2. warm up: every variant runs WARM batches, untimed;
 *   3. REPS repetitions; in repetition r the variants run one batch each in
 *      the rotated order (r + k) mod nv, so drift and frequency changes hit
 *      all variants alike.
 * Output, one line per repetition and variant:
 *   <target>\t<variant>\t<rep>\t<ns per call>\t<ticks per call>
 * ticks: x86-64 TSC (rdtsc, LFENCE before and after the start read,
 * RDTSCP then LFENCE at the end), a fixed-rate reference clock, not core
 * cycles; AArch64: 0 (no user cycle counter on Apple M4).
 * ns: CLOCK_MONOTONIC_RAW (Linux), clock_gettime_nsec_np(CLOCK_UPTIME_RAW)
 * (macOS).
 *
 * Usage: bench-pass [-r REPS] [-b BATCH_US] [-w WARM] [-t NAME[,NAME...]]
 *                   SUFFIX...
 * -t selects targets by exact name (default: all but ctl_*).
 */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#ifdef __APPLE__
#include <pthread/qos.h>
#endif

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

#define MAXV 8

typedef uint64_t fn6(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static inline uint64_t now_ns(void)
{
#ifdef __APPLE__
	return clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
#else
	struct timespec t;
	clock_gettime(CLOCK_MONOTONIC_RAW, &t);
	return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
#endif
}

static inline uint64_t tick_start(void)
{
#if defined(__x86_64__)
	uint32_t lo, hi;
	__asm__ volatile("lfence\n\trdtsc\n\tlfence" : "=a"(lo), "=d"(hi)::"memory");
	return ((uint64_t)hi << 32) | lo;
#else
	return 0;
#endif
}

static inline uint64_t tick_end(void)
{
#if defined(__x86_64__)
	uint32_t lo, hi, aux;
	__asm__ volatile("rdtscp\n\tlfence" : "=a"(lo), "=d"(hi), "=c"(aux)::"memory");
	return ((uint64_t)hi << 32) | lo;
#else
	return 0;
#endif
}

static volatile uint64_t sink;

struct meas {
	double ns, ticks;
};

static struct meas batch(fn6 *f, const uint64_t *a, long n)
{
	uint64_t t0 = now_ns();
	uint64_t c0 = tick_start();
	for (long i = 0; i < n; i++)
		sink += f(a[0], a[1], a[2], a[3], a[4], a[5]);
	uint64_t c1 = tick_end();
	uint64_t t1 = now_ns();
	return (struct meas){(double)(t1 - t0) / (double)n, (double)(c1 - c0) / (double)n};
}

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

static int selected(const char *list, const char *name)
{
	if (!list)
		return strncmp(name, "ctl_", 4) != 0;
	size_t n = strlen(name);
	for (const char *p = list; *p;) {
		const char *e = strchr(p, ',');
		size_t m = e ? (size_t)(e - p) : strlen(p);
		if (m == n && strncmp(p, name, n) == 0)
			return 1;
		p += m + (e ? 1 : 0);
	}
	return 0;
}

int main(int argc, char **argv)
{
#ifdef __APPLE__
	pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
	long reps = 301, warm = 20;
	double batch_ns = 100e3;
	const char *only = NULL;
	int c;
	while ((c = getopt(argc, argv, "r:b:w:t:")) != -1)
		switch (c) {
		case 'r': reps = atol(optarg); break;
		case 'b': batch_ns = atof(optarg) * 1e3; break;
		case 'w': warm = atol(optarg); break;
		case 't': only = optarg; break;
		default: return 2;
		}
	int nv = 1 + (argc - optind); /* variant 0 = the build of TARGETS_H */
	if (nv > MAXV) {
		fprintf(stderr, "too many variants\n");
		return 1;
	}
	const char *vname[MAXV] = {"base"};
	for (int v = 1; v < nv; v++)
		vname[v] = argv[optind + v - 1];
	for (size_t i = 0; i < sizeof targets / sizeof targets[0]; i++) {
		const struct target *tg = &targets[i];
		if (!selected(only, tg->name))
			continue;
		uint64_t args[8] = {0};
		struct outbuf out[2];
		memset(out, 0, sizeof out);
		tg->setup(0, args, out);
		fn6 *f[MAXV];
		f[0] = (fn6 *)tg->fn;
		for (int v = 1; v < nv; v++)
			f[v] = (fn6 *)variant(tg->fn, vname[v]);
		/* The final measurement must take at least batch_ns / 8: a
		 * preemption in an early doubling step can stop the loop at a
		 * small n, and one call of ~25 ns can then read 0 ns on the
		 * M4's 24 MHz clock, giving n = LONG_MAX and a hang. This guard
		 * is that of ../barriers/bench-barriers-v2.patch. It makes the
		 * same calls and gives the same n as the unguarded code
		 * whenever the first calibration's final measurement takes
		 * batch_ns / 8 or more. Only a disturbed calibration falls
		 * short, and a final reading of 0 ns is the case that hangs.
		 * The published cost runs had no guard. */
		long n;
		for (;;) {
			n = 1;
			while (batch(f[0], args, n).ns * n < batch_ns / 4 && n < (1L << 30))
				n *= 2;
			double t = batch(f[0], args, n).ns * n;
			if (t >= batch_ns / 8) {
				n = (long)(n * batch_ns / t + 0.5);
				break;
			}
		}
		if (n < 1)
			n = 1;
		for (long w = 0; w < warm; w++)
			for (int v = 0; v < nv; v++)
				batch(f[v], args, n);
		for (long r = 0; r < reps; r++)
			for (int k = 0; k < nv; k++) {
				int v = (int)((r + k) % nv);
				struct meas m = batch(f[v], args, n);
				printf("%s\t%s\t%ld\t%.4f\t%.4f\n", tg->name, vname[v], r, m.ns, m.ticks);
			}
		fprintf(stderr, "%s: %ld calls per batch\n", tg->name, n);
	}
	return 0;
}
