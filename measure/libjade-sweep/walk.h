#ifndef WALK_H
#define WALK_H

#include <stddef.h>

/* In the order the witness tries the modes a callee returns in. */
enum mode { MMX, UNKNOWN, X87, NMODES };

enum kind { SEQ, RET, JMP, IJMP, XJMP, JCC, CALL, ICALL, XCALL, HALT };

enum force { NOFORCE, TAKEN, FALL };

struct insn {
	char		 *mn;
	char		**ops;
	size_t		  nops;
	long		  line;
	enum force	  force;
	int		  forced;	/* the walk met the forced jump */
};

struct label {
	char		 *name;
	size_t		  pos;		/* first instruction after the label */
	unsigned char	 *reach;	/* instructions the walks from it met */
	int		  memo[NMODES];	/* modes in which it returns, or -1 */
	int		  active[NMODES];
};

struct prog {
	const char	 *path;
	struct insn	 *insns;
	size_t		  ninsns;
	struct label	 *labels;
	size_t		  nlabels;
	char		**exports;
	size_t		  nexports;
};

extern const char *const mode_name[NMODES];

void		 asm_read(struct prog *, const char *);
long		 asm_label(const struct prog *, const char *);
enum kind	 asm_kind(struct prog *, size_t, const char **);
int		 asm_mmx(const struct insn *);
int		 asm_walk(struct prog *, long, enum mode);

#endif
