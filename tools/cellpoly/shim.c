/* The reference tables of tests/reftab.h, for the Rust generator. */
#include "reftab.h"

static reftab tab;

void cellpoly_reftab_load(const char *func) { reftab_load(&tab, func); }

/* RN(f(x)) and the side of f(x) against it; 0 if x is not in the table. */
int cellpoly_reftab_get(float x, float *rn, int *side) { return reftab_get(&tab, x, rn, side); }
