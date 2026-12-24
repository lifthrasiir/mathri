/* Prototypes of the two-stage binary64 exp, exp2, exp10, expm1, sinh, cosh and tanh: a kernel good to
 * about 2^-61, a rounding test that only feeds a branch, and the present correctly rounded program
 * (mathri_<f>_cr) as the cold second stage. Round-to-nearest only: the other modes go to the second
 * stage. These programs are tested (tests/proto/check_exp64.c), not proved.
 *
 * The kernels are inline functions that also give the parts of their result, for the checker. */
#include "exp64.h"

#define SLOW(f) \
  __attribute__((noinline, cold)) static double slow_##f(double x) { PROTO_COUNT(); return mathri_##f##_cr(x); }
#ifdef PROTO_E2
#include "exp64_e2.h"
#define SECOND(f, x) (PROTO_COUNT_E2(), e2_##f(x))
#else
#define SECOND(f, x) slow_##f(x)
#endif
SLOW(exp) SLOW(exp2) SLOW(exp10) SLOW(expm1) SLOW(sinh) SLOW(cosh) SLOW(tanh)

/* lo <= |x| < hi (words of positive doubles), in round-to-nearest; false on NaN. */
#define IN_RANGE(x, lo, hi) \
  mathri_expect(mathri_is_rn() && mathri_bits64(mathri_fabs(x)) - (lo) < (hi) - (lo), 1)

#define EXP_LIKE(f, hi, C) \
  double proto_##f(double x) { \
    if (!IN_RANGE(x, UINT64_C(0x3c90000000000000), hi)) return slow_##f(x); \
    ek k = ker_##f(x); \
    double y = mathri_fma(k.t, k.q, k.t); \
    double d = mathri_fma(k.t, k.q, k.t - y); \
    if (mathri_expect(mathri_fma(d, C, y) == y, 1)) return y; \
    return slow_##f(x); \
  }
EXP_LIKE(exp, UINT64_C(0x4083600000000000), 0x1.02p0)    /* |x| < 620 */
EXP_LIKE(exp2, UINT64_C(0x408c200000000000), 0x1.02p0)   /* |x| < 900 */
EXP_LIKE(exp10, UINT64_C(0x4070e00000000000), 0x1.02ap0) /* |x| < 270 */

double proto_expm1(double x) {
  if (!IN_RANGE(x, UINT64_C(0x3fb0000000000000), UINT64_C(0x4020000000000000))) return slow_expm1(x);
  mk k = ker_expm1(x);
  double lo = mathri_fma(k.t, k.q - EXPM1_DELTA, k.A), hi = mathri_fma(k.t, k.q + EXPM1_DELTA, k.A);
  double y = mathri_fma(k.t, k.q, k.A);
  if (mathri_expect(lo == hi, 1)) return y;
  return SECOND(expm1, x);
}

double proto_sinh(double x) {
  if (!IN_RANGE(x, UINT64_C(0x3fb0000000000000), UINT64_C(0x400b333333333333))) return slow_sinh(x);
  hk k = ker_hyp(x);
  double l = mathri_fma(k.tp, k.qp, -(k.tm * k.qm)), g = k.S * HYP_G;
  double y = k.D + l;
  if (mathri_expect(k.D + (l - g) == k.D + (l + g), 1)) return y;
  return SECOND(sinh, x);
}

double proto_cosh(double x) {
  if (!IN_RANGE(x, UINT64_C(0x3e50000000000000), UINT64_C(0x400b333333333333))) return slow_cosh(x);
  hk k = ker_hyp(x);
  double l = mathri_fma(k.tp, k.qp, k.tm * k.qm), g = k.S * HYP_G;
  double y = k.S + l;
  if (mathri_expect(k.S + (l - g) == k.S + (l + g), 1)) return y;
  return SECOND(cosh, x);
}

double proto_tanh(double x) {
  if (!IN_RANGE(x, UINT64_C(0x3fb0000000000000), UINT64_C(0x4010000000000000))) return slow_tanh(x);
  tk k = ker_tanh(x);
  double y = k.T + k.l;
  double d = (k.T - y) + k.l, E = mathri_fma(mathri_fabs(k.l), TANH_E, 0x1p-100);
  double ay = mathri_fabs(y);
  if (mathri_expect(ay - (mathri_fabs(d) + E) == ay, 1)) return y;
  return SECOND(tanh, x);
}
