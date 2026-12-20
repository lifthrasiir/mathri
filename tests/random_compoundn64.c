/* The binary64 compoundn against MPFR: tests/random_compoundn.c with -DF64.
   cc -O2 -DFN=mathri_compoundn_p0 -DP=0 random_compoundn64.c mathri.o -lmpfr -lgmp; ./a.out [N] */
#define F64
#include "random_compoundn.c"
