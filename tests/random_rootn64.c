/* The binary64 rootn against MPFR: tests/random_rootn.c with -DF64.
   cc -O2 -DFN=mathri_rootn_p0 -DP=0 random_rootn64.c mathri.o -lmpfr -lgmp; ./a.out [N] */
#define F64
#include "random_rootn.c"
