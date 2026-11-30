/* Checks the exit sequence of every export in objdump -d output. */
#include <ctype.h>
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "util.h"

struct insn {
	char	*addr;
	char	 enc[9];
	char	*text;
};

static const struct {
	const char	*text;
	const char	*enc;
} barriers[] = {
	{ "dsb sy",	"d5033f9f" },
	{ "dsb ish",	"d5033b9f" },
	{ "dsb nsh",	"d503379f" },
	{ "isb",	"d5033fdf" },
	{ "sb",		"d50330ff" },
	{ "csdb",	"d503229f" },
	{ "ssbb",	"d503309f" },
};

static const struct {
	const char	*name;
	const char	*barrier[2];
} variants[] = {
	{ "cr",		{ NULL } },
	{ "crf",	{ "dsb sy", "isb" } },
	{ "sb",		{ "sb" } },
	{ "nsh",	{ "dsb nsh", "isb" } },
	{ "ish",	{ "dsb ish", "isb" } },
	{ "isb",	{ "isb" } },
	{ "dsb",	{ "dsb sy" } },
};

#define nitems(a)	(sizeof(a) / sizeof((a)[0]))

static struct insn	*ins;
static size_t		 nins;
static int		 failed;

static const char *
encoding(const char *text)
{
	size_t	 i;

	for (i = 0; i < nitems(barriers); i++)
		if (strcmp(barriers[i].text, text) == 0)
			return barriers[i].enc;
	return "";
}

/* "addr: enc text", the text without its comment and extra blanks */
static int
parse(const char *line, struct insn *in)
{
	const char	*addr, *s, *e;
	char		*t;

	for (addr = line; isspace((unsigned char)*addr); addr++)
		;
	for (e = addr; isxdigit((unsigned char)*e) && !isupper((unsigned char)*e); e++)
		;
	if (e == addr || *e != ':' || !isspace((unsigned char)e[1]))
		return 0;
	for (s = e + 1; isspace((unsigned char)*s); s++)
		;
	if (strspn(s, "0123456789abcdef") != 8 || !isspace((unsigned char)s[8]))
		return 0;
	in->addr = xstrndup(addr, e - addr);
	memcpy(in->enc, s, 8);
	in->enc[8] = '\0';

	in->text = t = xstrdup(s + 8);
	for (s = s + 8; *s != '\0' && *s != ';'; s++) {
		if (!isspace((unsigned char)*s))
			*t++ = *s;
		else if (t > in->text && t[-1] != ' ')
			*t++ = ' ';
	}
	if (t > in->text && t[-1] == ' ')
		t--;
	*t = '\0';
	return 1;
}

static void
read_insns(void)
{
	struct insn	 in;
	char		*line = NULL;
	size_t		 cap = 0, n = 0;

	while (getline(&line, &cap, stdin) != -1) {
		if (!parse(line, &in))
			continue;
		if (nins == n) {
			n = n ? 2 * n : 4096;
			ins = xreallocarray(ins, n, sizeof(*ins));
		}
		ins[nins++] = in;
	}
	free(line);
}

/* mov x1, #0x0 ... mov x17, #0x0 and cmp x1, x1, ending right before end. */
static int
clearing_block(size_t end)
{
	char	 want[32];
	size_t	 i;

	if (end < 18)
		return 0;
	for (i = 0; i < 17; i++) {
		snprintf(want, sizeof(want), "mov x%zu, #0x0", i + 1);
		if (strcmp(ins[end - 18 + i].text, want) != 0)
			return 0;
	}
	return strcmp(ins[end - 1].text, "cmp x1, x1") == 0;
}

static void
check_exit(size_t i, const char *const *want, size_t nwant)
{
	size_t	 k, j;
	int	 ok;

	k = i >= nwant ? i - nwant : 0;
	if (!clearing_block(k)) {
		printf("exit at %s: no clearing block right before the barriers\n",
		    ins[i].addr);
		failed = 1;
	}
	ok = i - k == nwant;
	for (j = 0; ok && j < nwant; j++)
		ok = strcmp(ins[k + j].text, want[j]) == 0 &&
		    strcmp(ins[k + j].enc, encoding(want[j])) == 0;
	if (ok)
		return;
	printf("exit at %s: found", ins[i].addr);
	for (j = k; j < i; j++)
		printf("%s %s %s", j > k ? ";" : "", ins[j].enc, ins[j].text);
	printf(", want");
	for (j = 0; j < nwant; j++)
		printf("%s %s", j > 0 ? ";" : "", want[j]);
	printf("\n");
	failed = 1;
}

int
main(int argc, char *argv[])
{
	const char *const	*want = NULL;
	size_t			*exits, nexits = 0, nwant = 0, i, j;
	long			 nexports;
	int			 count, first;

	if (argc != 3) {
		fprintf(stderr, "usage: objdump -d obj | barriers-exits variant nexports\n");
		return 1;
	}
	nexports = strtol(argv[2], NULL, 10);
	if (strcmp(argv[1], "none") != 0) {
		for (i = 0; i < nitems(variants); i++)
			if (strcmp(variants[i].name, argv[1]) == 0)
				break;
		if (i == nitems(variants))
			errx(1, "unknown variant %s", argv[1]);
		want = variants[i].barrier;
		while (nwant < 2 && want[nwant] != NULL)
			nwant++;
	}

	read_insns();
	exits = xcalloc(nins, sizeof(*exits));
	for (i = 0; i + 1 < nins; i++)
		if (strcmp(ins[i].text, "ldr x30, [sp], #0x10") == 0 &&
		    strcmp(ins[i + 1].text, "ret") == 0)
			exits[nexits++] = i;

	printf("%s: %zu exits", argv[1], nexits);
	if (want != NULL) {
		printf(", each '");
		for (i = 0; i < nwant; i++)
			printf("%s%s", i > 0 ? "; " : "", want[i]);
		printf("%s' after the clearing block", nwant ? "" : "no barrier");
	}
	printf("; barriers in the object: ");
	for (first = 1, j = 0; j < nitems(barriers); j++) {
		for (count = 0, i = 0; i < nins; i++)
			count += strcmp(ins[i].text, barriers[j].text) == 0 &&
			    strcmp(ins[i].enc, barriers[j].enc) == 0;
		if (count > 0) {
			printf("%s%s %d", first ? "" : ", ", barriers[j].text, count);
			first = 0;
		}
	}
	printf("\n");

	if ((long)nexits != nexports) {
		printf("%zu exits for %ld exports\n", nexits, nexports);
		failed = 1;
	}
	for (j = 0; want != NULL && j < nexits; j++)
		check_exit(exits[j], want, nwant);
	return failed;
}
