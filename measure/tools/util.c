#include <sys/types.h>
#include <sys/wait.h>

#include <ctype.h>
#include <err.h>
#include <errno.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "util.h"

void *
xmalloc(size_t n)
{
	void	*p;

	if ((p = malloc(n ? n : 1)) == NULL)
		err(1, NULL);
	return p;
}

void *
xcalloc(size_t n, size_t size)
{
	void	*p;

	if ((p = calloc(n ? n : 1, size ? size : 1)) == NULL)
		err(1, NULL);
	return p;
}

void *
xreallocarray(void *p, size_t n, size_t size)
{
	if (size != 0 && n > SIZE_MAX / size)
		errx(1, "allocation too large");
	if ((p = realloc(p, n * size != 0 ? n * size : 1)) == NULL)
		err(1, NULL);
	return p;
}

char *
xstrdup(const char *s)
{
	return xstrndup(s, strlen(s));
}

char *
xstrndup(const char *s, size_t n)
{
	char	*p;

	if ((p = strndup(s, n)) == NULL)
		err(1, NULL);
	return p;
}

/* Lines of a file without their newlines. A last line without one counts. */
char **
readlines(const char *path, size_t *np)
{
	FILE	*fp;
	char	**v = NULL, *line = NULL;
	size_t	 n = 0, cap = 0, linecap = 0;
	ssize_t	 len;

	if ((fp = fopen(path, "r")) == NULL)
		err(1, "%s", path);
	while ((len = getline(&line, &linecap, fp)) != -1) {
		if (len > 0 && line[len - 1] == '\n')
			line[len - 1] = '\0';
		if (n + 1 >= cap) {
			cap = cap ? 2 * cap : 1024;
			v = xreallocarray(v, cap, sizeof(*v));
		}
		v[n++] = xstrdup(line);
	}
	if (ferror(fp))
		err(1, "%s", path);
	fclose(fp);
	free(line);
	if (v == NULL)
		v = xcalloc(1, sizeof(*v));
	v[n] = NULL;
	*np = n;
	return v;
}

/* Opens path for reading, through gzip -dc if it ends in .gz. */
FILE *
zopen(const char *path, pid_t *pid)
{
	FILE	*fp;
	size_t	 n = strlen(path);
	int	 fd[2];

	*pid = 0;
	if (n < 3 || strcmp(path + n - 3, ".gz") != 0) {
		if ((fp = fopen(path, "r")) == NULL)
			err(1, "%s", path);
		return fp;
	}
	if (pipe(fd) == -1)
		err(1, "pipe");
	switch (*pid = fork()) {
	case -1:
		err(1, "fork");
	case 0:
		if (dup2(fd[1], STDOUT_FILENO) == -1)
			err(1, "dup2");
		close(fd[0]);
		close(fd[1]);
		execlp("gzip", "gzip", "-dc", "--", path, (char *)NULL);
		err(1, "gzip");
	}
	close(fd[1]);
	if ((fp = fdopen(fd[0], "r")) == NULL)
		err(1, "fdopen");
	return fp;
}

void
zclose(FILE *fp, pid_t pid)
{
	int	 status;

	fclose(fp);
	if (pid == 0)
		return;
	while (waitpid(pid, &status, 0) == -1)
		if (errno != EINTR)
			err(1, "waitpid");
	if (!WIFEXITED(status) || WEXITSTATUS(status) != 0)
		errx(1, "gzip -dc failed");
}

int
symchar(int c)
{
	return isalnum(c) || c == '_' || c == '.' || c == '$';
}

/* Symbol that a .globl or .global line declares, or NULL. */
char *
globl(const char *line)
{
	const char	*s, *e;

	for (s = line; isspace((unsigned char)*s); s++)
		;
	if (strncmp(s, ".globl", 6) == 0)
		s += 6;
	else if (strncmp(s, ".global", 7) == 0)
		s += 7;
	else
		return NULL;
	if (!isspace((unsigned char)*s))
		return NULL;
	while (isspace((unsigned char)*s))
		s++;
	for (e = s; symchar((unsigned char)*e); e++)
		;
	return e > s ? xstrndup(s, e - s) : NULL;
}

/* Label that a line starts with, or NULL. */
char *
label(const char *line)
{
	const char	*e = line;

	if (!symchar((unsigned char)*e) || isdigit((unsigned char)*e))
		return NULL;
	while (symchar((unsigned char)*e))
		e++;
	return *e == ':' ? xstrndup(line, e - line) : NULL;
}

int
cmpdouble(const void *a, const void *b)
{
	double	 x = *(const double *)a, y = *(const double *)b;

	return (x > y) - (x < y);
}

int
cmpstr(const void *a, const void *b)
{
	return strcmp(*(char *const *)a, *(char *const *)b);
}

/* Median of v, which it sorts. */
double
median(double *v, size_t n)
{
	if (n == 0)
		errx(1, "median of nothing");
	qsort(v, n, sizeof(*v), cmpdouble);
	return n % 2 ? v[n / 2] : (v[n / 2 - 1] + v[n / 2]) / 2;
}
