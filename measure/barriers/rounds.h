#ifndef ROUNDS_H
#define ROUNDS_H

#include <stddef.h>

/* A process is clean if its probe had 6 of 8 samples on a performance
 * core at GATE_GHZ or more and at most ESHARE of its batches ended on an
 * efficiency core. */
#define GATE_GHZ	3.5
#define ESHARE		0.10

enum { BASE, AA, CR, CRF, SB, NSH, ISH, ISB, DSB, NCOPIES };

extern const char *const copy_name[NCOPIES];

/* One copy in one round, indexed by repetition. cpu is -1 if not read. */
struct copy {
	double	*ns;
	int	*cpu;
	char	*has;
	size_t	 cap;
};

struct round {
	const char	*run;
	int		 no;
	struct copy	 c[NCOPIES];
};

/* A compiler, library and target, with its rounds in the order read. */
struct key {
	char		 *tag, *lib, *target;
	struct round	**rounds;
	size_t		  nrounds;
	size_t		  seq;
};

struct data {
	struct key	*keys;
	size_t		 nkeys;
};

/* What load.txt says about one library in one round. */
struct probe {
	char	*lib;
	int	*cpu;
	double	*ghz;
	int	 n;
	char	*gate;
};

struct info {
	int		 no;
	char		*load, *power;
	struct probe	*probes;
	size_t		 nprobes;
};

struct load {
	struct info	*rounds;
	size_t		 n;
};

void		 read_raw(struct data *, const char *, const char *);
void		 read_load(struct load *, const char *);
const struct info *info_of(const struct load *, int);
const struct probe *probe_of(const struct load *, int, const char *);
size_t		 pairs(const struct round *, int, int, int, double *);
double		 eshare(const struct round *, int);
int		 is_clean(const struct key *, const struct round *, const struct load *, int);
int		 good_samples(const struct probe *, int);
void		 sort_keys(struct key **, size_t);
size_t		 max_reps(struct key *const *, size_t);
const char	*run_name(const char *);

#endif
