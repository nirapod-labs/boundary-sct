#ifndef UTIL_H
#define UTIL_H

#include <stddef.h>
#include <stdio.h>
#include <sys/types.h>

void	*xmalloc(size_t);
void	*xcalloc(size_t, size_t);
void	*xreallocarray(void *, size_t, size_t);
char	*xstrdup(const char *);
char	*xstrndup(const char *, size_t);

char	**readlines(const char *, size_t *);
FILE	*zopen(const char *, pid_t *);
void	 zclose(FILE *, pid_t);

char	*globl(const char *);
char	*label(const char *);
int	 symchar(int);

int	 cmpdouble(const void *, const void *);
int	 cmpstr(const void *, const void *);
double	 median(double *, size_t);

#endif
