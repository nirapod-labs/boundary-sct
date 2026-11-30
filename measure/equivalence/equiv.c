/*
 * equiv: builds with a clearing option compute the outputs of the build
 * without one. A binary holds the build without clearing and variant
 * builds whose exports are renamed <name><suffix> (../tools/rename.py).
 * For each target of TARGETS_H and each secret (A, B), the output buffers
 * of every variant must equal those of the build without clearing.
 *
 * The return register is compared and counted apart: it holds a result
 * only for exports that return a value.
 *
 * Usage: equiv SUFFIX...   Exit status 0 iff all outputs and return
 * registers agree.
 */
#define _GNU_SOURCE
#include <dlfcn.h>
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

typedef uint64_t fn6(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static void *variant(void *base, const char *suffix)
{
	Dl_info info;
	char name[256];
	if (!dladdr(base, &info) || !info.dli_sname) {
		fprintf(stderr, "no symbol for %p\n", base);
		exit(2);
	}
	snprintf(name, sizeof name, "%s%s", info.dli_sname, suffix);
	void *f = dlsym(RTLD_DEFAULT, name);
	if (!f) {
		fprintf(stderr, "missing %s\n", name);
		exit(2);
	}
	return f;
}

static uint8_t ref[2][1 << 16];

int main(int argc, char **argv)
{
	int bad = 0, retdiff = 0, checked = 0;
	for (size_t i = 0; i < sizeof targets / sizeof targets[0]; i++) {
		const struct target *tg = &targets[i];
		if (strncmp(tg->name, "ctl_", 4) == 0)
			continue;
		for (int s = 0; s < 2; s++) {
			uint64_t args[8] = {0};
			struct outbuf out[2];
			memset(out, 0, sizeof out);
			tg->setup(s, args, out);
			uint64_t r0 = ((fn6 *)tg->fn)(args[0], args[1], args[2], args[3], args[4], args[5]);
			for (int k = 0; k < 2; k++)
				if (out[k].n)
					memcpy(ref[k], out[k].p, out[k].n);
			for (int v = 1; v < argc; v++) {
				memset(args, 0, sizeof args);
				memset(out, 0, sizeof out);
				tg->setup(s, args, out);
				fn6 *f = (fn6 *)variant(tg->fn, argv[v]);
				uint64_t r = f(args[0], args[1], args[2], args[3], args[4], args[5]);
				int ok = 1;
				for (int k = 0; k < 2; k++)
					if (out[k].n && memcmp(ref[k], out[k].p, out[k].n) != 0)
						ok = 0;
				checked++;
				if (!ok) {
					bad++;
					printf("DIFFER %s secret %c variant %s\n", tg->name, "AB"[s], argv[v]);
				}
				/* The return register: a result only for exports that return
				   one (for a void export it holds whatever the code left). */
				if (r != r0) {
					retdiff++;
					printf("RETURN-REGISTER %s secret %c variant %s: %#llx vs %#llx\n", tg->name,
					       "AB"[s], argv[v], (unsigned long long)r0, (unsigned long long)r);
				}
			}
		}
	}
	printf("equiv: %d comparisons, %d with different outputs, %d with a different return register\n",
	       checked, bad, retdiff);
	return bad != 0 || retdiff != 0;
}
