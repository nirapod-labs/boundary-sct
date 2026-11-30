/* Modes at the return of an export with chosen conditional jumps forced. */
#include <err.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "util.h"
#include "walk.h"

int
main(int argc, char *argv[])
{
	struct prog	 a;
	enum force	 how;
	char		*eq, *end;
	size_t		 p;
	long		 l, line;
	int		 i, m, modes, unused = 0;

	if (argc < 3) {
		fprintf(stderr, "usage: reject-paths file.s export [line=taken|fall ...]\n");
		return 1;
	}
	asm_read(&a, argv[1]);
	for (i = 3; i < argc; i++) {
		if ((eq = strchr(argv[i], '=')) == NULL)
			errx(1, "%s: not line=taken or line=fall", argv[i]);
		line = strtol(argv[i], &end, 10);
		if (end != eq)
			errx(1, "%s: bad line number", argv[i]);
		if (strcmp(eq + 1, "taken") == 0)
			how = TAKEN;
		else if (strcmp(eq + 1, "fall") == 0)
			how = FALL;
		else
			errx(1, "%s: not line=taken or line=fall", argv[i]);
		for (p = 0; p < a.ninsns; p++)
			if (a.insns[p].line == line)
				a.insns[p].force = how;
	}
	if ((l = asm_label(&a, argv[2])) < 0)
		errx(1, "%s: no label %s", argv[1], argv[2]);
	modes = asm_walk(&a, l, X87);

	for (i = 3; i < argc; i++) {
		line = strtol(argv[i], NULL, 10);
		for (p = 0; p < a.ninsns; p++)
			if (a.insns[p].line == line && a.insns[p].forced)
				break;
		if (p == a.ninsns) {
			if (!unused++)
				fprintf(stderr, "reject-paths: %s: %s never reaches line",
				    argv[1], argv[2]);
			fprintf(stderr, " %ld", line);
		}
	}
	if (unused) {
		fprintf(stderr, "\n");
		return 1;
	}

	printf("%s\t%s\t", argv[1], argv[2]);
	for (i = 3; i < argc; i++)
		printf("%s%s", i > 3 ? " " : "", argv[i]);
	printf("%s\t", argc > 3 ? "" : "-");
	for (i = 0, m = 0; m < NMODES; m++)
		if (modes & 1 << m)
			printf("%s%s", i++ ? " " : "", mode_name[m]);
	printf("\n");
	return 0;
}
