/* Clearing block and cleared MMX registers at the exit of each export. */
#include <ctype.h>
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "util.h"

static const char *
mnemonic(const char *line)
{
	if (!isspace((unsigned char)*line))
		return NULL;
	while (isspace((unsigned char)*line))
		line++;
	return line;
}

static int
is_op(const char *s, const char *op)
{
	size_t	 n = strlen(op);

	return strncmp(s, op, n) == 0 && !isalnum((unsigned char)s[n]) && s[n] != '_';
}

/* An %mm register named in s, or NULL. */
static const char *
mmx(const char *s)
{
	for (; (s = strstr(s, "%mm")) != NULL; s++)
		if (isdigit((unsigned char)s[3]))
			return s;
	return NULL;
}

/* xorl, vpxor, emms, cmpq, lfence, or a movq from a general register to MMX. */
static int
clears(const char *line)
{
	const char	*s;

	if ((s = mnemonic(line)) == NULL)
		return 0;
	if (is_op(s, "xorl") || is_op(s, "vpxor") || is_op(s, "emms") ||
	    is_op(s, "cmpq") || is_op(s, "lfence"))
		return 1;
	if (strncmp(s, "movq", 4) != 0 || !isspace((unsigned char)s[4]))
		return 0;
	for (s += 4; isspace((unsigned char)*s); s++)
		;
	if (strncmp(s, "%r", 2) != 0 || !(isalnum((unsigned char)s[2]) || s[2] == '_'))
		return 0;
	for (s += 2; isalnum((unsigned char)*s) || *s == '_'; s++)
		;
	return strncmp(s, ", %mm", 5) == 0 && isdigit((unsigned char)s[5]) &&
	    !isalnum((unsigned char)s[6]) && s[6] != '_';
}

int
main(int argc, char *argv[])
{
	char		**src, *name, *want;
	const char	 *s, *m;
	size_t		  n, i, j, k, x;
	int		  emms, nmmx;

	if (argc != 2) {
		fprintf(stderr, "usage: mmx-epilogue file.s\n");
		return 1;
	}
	src = readlines(argv[1], &n);
	for (x = 0; x < n; x++) {
		if ((name = globl(src[x])) == NULL)
			continue;
		if ((want = malloc(strlen(name) + 2)) == NULL)
			err(1, NULL);
		sprintf(want, "%s:", name);
		for (i = 0; i < n && strcmp(src[i], want) != 0; i++)
			;
		if (i == n)
			errx(1, "%s: no line %s", argv[1], want);
		for (j = i; j < n; j++)
			if ((s = mnemonic(src[j])) != NULL && strncmp(s, "ret", 3) == 0)
				break;
		if (j == n)
			errx(1, "%s: no ret after %s", argv[1], want);
		for (k = j; k > i + 1 && clears(src[k - 1]); k--)
			;

		printf("%s: %zu lines, mmx cleared", name, j + 1 - k);
		nmmx = emms = 0;
		for (; k <= j; k++) {
			if ((m = mmx(src[k])) != NULL) {
				printf(" %.4s", m);
				nmmx++;
			}
			if (strstr(src[k], "emms") != NULL)
				emms = 1;
		}
		printf("%s, emms %s\n", nmmx ? "" : " none", emms ? "yes" : "no");
		free(want);
		free(name);
	}
	return 0;
}
