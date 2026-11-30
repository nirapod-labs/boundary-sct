/* Exit sequence of one export of an ARMv8-A clearing build. */
#include <ctype.h>
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "util.h"

static char *
trim(char *s)
{
	char	*e;

	while (isspace((unsigned char)*s))
		s++;
	for (e = s + strlen(s); e > s && isspace((unsigned char)e[-1]); e--)
		;
	*e = '\0';
	return s;
}

/* Line i, trimmed, in a buffer that the next call reuses. */
static char *
trimmed(char **lines, size_t i)
{
	static char	*copy;

	free(copy);
	return trim(copy = xstrdup(lines[i]));
}

/* s past op and the blanks after it, or NULL if s does not start with op and a blank. */
static const char *
op(const char *s, const char *name)
{
	size_t	 n = strlen(name);

	if (strncmp(s, name, n) != 0 || !isspace((unsigned char)s[n]))
		return NULL;
	for (s += n; isspace((unsigned char)*s); s++)
		;
	return s;
}

static int
reg(const char **s, int c)
{
	const char	*p = *s;

	if (*p++ != c || !isdigit((unsigned char)*p))
		return 0;
	while (isdigit((unsigned char)*p))
		p++;
	*s = p;
	return 1;
}

/* An instruction of the trailing block: clearing, flag, fence or return. */
static int
is_exit(const char *line)
{
	const char	*s;
	char		*copy, *t;
	int		 ok = 0;

	if (!isspace((unsigned char)*line))
		return 0;
	t = trim(copy = xstrdup(line));
	if (strcmp(t, "ret") == 0 || strcmp(t, "isb") == 0 || strcmp(t, "dsb sy") == 0)
		ok = 1;
	else if ((s = op(t, "ldr")) != NULL)
		ok = strcmp(s, "x30, [sp], #16") == 0;
	else if ((s = op(t, "cmp")) != NULL)
		ok = strcmp(s, "x1, x1") == 0;
	else if ((s = op(t, "movi")) != NULL)
		ok = reg(&s, 'v') && strcmp(s, ".2d, #0") == 0;
	else if ((s = op(t, "mov")) != NULL)
		ok = reg(&s, 'x') && strcmp(s, ", #0") == 0;
	free(copy);
	return ok;
}

int
main(int argc, char *argv[])
{
	char		**lines, *t, *label, *ulabel;
	const char	 *name, *base;
	size_t		  n, start, ret, first, i;

	if (argc != 5) {
		fprintf(stderr, "usage: exitseq asm name symbol digest\n");
		return 1;
	}
	name = argv[2];
	label = xmalloc(strlen(argv[3]) + 2);
	ulabel = xmalloc(strlen(argv[3]) + 3);
	sprintf(label, "%s:", argv[3]);
	sprintf(ulabel, "_%s:", argv[3]);

	lines = readlines(argv[1], &n);
	for (start = 0; start < n; start++) {
		t = trimmed(lines, start);
		if (strcmp(t, label) == 0 || strcmp(t, ulabel) == 0)
			break;
	}
	if (start == n)
		errx(1, "%s: no label %s", argv[1], argv[3]);
	for (ret = start + 1; ret < n; ret++) {
		t = trimmed(lines, ret);
		if (strncmp(t, "ret", 3) == 0 && (t[3] == '\0' || isspace((unsigned char)t[3])))
			break;
	}
	if (ret == n)
		errx(1, "%s: no ret after %s", argv[1], argv[3]);
	for (first = ret; first > start + 1 && is_exit(lines[first - 1]); first--)
		;
	first--;

	base = strrchr(name, '/') != NULL ? strrchr(name, '/') + 1 : name;
	printf("# Exit sequence of %s in %s (ARMv8-A), lines %zu to %zu\n",
	    argv[3], base, first + 1, ret + 1);
	printf("# of the file whose sha256 is listed in the .env records:\n");
	printf("# %s  %s\n", argv[4], name);
	printf("# Command: sed -n '%zu,%zup' %s\n", first + 1, ret + 1, base);
	for (i = first; i <= ret; i++)
		printf("%s\n", lines[i]);
	return 0;
}
