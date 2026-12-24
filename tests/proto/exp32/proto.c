/* The prototypes, their cold paths the library's correctly rounded functions. */
#include "mathri.h"
#include "exp32.h"
#define S(f) float slow_##f(float x) { return mathri_##f##_cr(x); }
S(expf) S(exp2f) S(exp10f) S(expm1f) S(exp2m1f) S(exp10m1f) S(sinhf) S(coshf) S(tanhf)
