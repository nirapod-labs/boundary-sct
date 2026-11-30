#ifndef ROUNDS_H
#define ROUNDS_H

#include <stddef.h>

enum { BASE, AA, CR, CRF, NVARIANTS };

/* One variant in one round, indexed by repetition. */
struct variant {
	double	*ns, *ticks;
	char	*has;
	size_t	 cap, n;
};

struct round {
	int		 no;
	struct variant	 v[NVARIANTS];
};

/* A compiler, library, kind (short or long) and target. */
struct key {
	char		*tag, *lib, *kind, *target;
	struct round	*rounds;
	size_t		 nrounds;
};

struct data {
	struct key	*keys;
	size_t		 nkeys;
};

int	 read_rounds(struct data *, const char *, int);
size_t	 pair_diffs(const struct round *, int, int, int, double *);

#endif
