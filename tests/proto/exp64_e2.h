/* A second stage for the binary64 expm1, sinh, cosh and tanh in double-double (tests/proto/exp64.c calls
 * it with -DPROTO_E2): e^x within about 2^-88 from the 4096-step tables of the present programs, one
 * rounding test with a width near 2^-80, and the present program (its integer path) when that fails.
 * Tested by tests/proto/check_exp64.c, not proved. */
#ifndef MATHRI_PROTO_EXP64_E2_H
#define MATHRI_PROTO_EXP64_E2_H
#include "exp64.h"

typedef struct { double h, l; } dd;

/* a + b exactly */
static inline dd dd_2sum(double a, double b) {
  double s = a + b, t = s - a;
  return (dd){s, (a - (s - t)) + (b - t)};
}

/* e^x * 2^sh, for |x| < 20 */
static inline __attribute__((always_inline)) dd e2_exp(double x, int sh) {
  double s = mathri_fma(x, 0x1.71547652b82fep12, 0x1.8p52), k = s - 0x1.8p52;
  uint64_t v = mathri_bits64(s);
  double zh = mathri_fma(-k, 0x1.62e42fefa39efp-13, x), b = -k * 0x1.abc9e3b39803fp-68;
  double z = zh + b, ze = (zh - z) + b;
  double t0 = mathri_double(mathri_tab_exp2_pow64_hi[(v >> 6) & 63]), t0l = mathri_double(mathri_tab_exp2_pow64_lo[(v >> 6) & 63]);
  double t1 = mathri_double(mathri_tab_exp2_pow4096_hi[v & 63]), t1l = mathri_double(mathri_tab_exp2_pow4096_lo[v & 63]);
  double th = t0 * t1, tl = mathri_fma(t0, t1, -th) + (t0 * t1l + t0l * t1);
  double q = z * z, qe = mathri_fma(z, z, -q);
  double c = z * q * mathri_fma(z, mathri_fma(z, 0x1.1111111111111p-7, 0x1.5555555555555p-5), 0x1.5555555555555p-3);
  double m = z + 0.5 * q, me = (z - m) + 0.5 * q;
  double ml = me + ((ze + mathri_fma(z, ze, 0.5 * qe)) + c); /* e^z - 1 = m + ml */
  double A = th * m, Ae = mathri_fma(th, m, -A);
  double B = tl + (Ae + mathri_fma(th, ml, tl * m));
  double h = th + A, he = (th - h) + A;
  double sc = mathri_double((uint64_t)(((int64_t)(v << 12) >> 24) + 1023 + sh) << 52);
  return (dd){h * sc, (he + B) * sc};
}

#define E2_W 0x1p-80
/* h + l to nearest if nothing within e of it rounds otherwise */
#define E2_RET(h, l, e, f) \
  double y_ = (h) + (l), e_ = (e); \
  if (mathri_expect((h) + ((l) - e_) == (h) + ((l) + e_), 1)) return y_; \
  return slow_##f(x)

#define E2_FN static __attribute__((noinline, cold)) double
static double slow_expm1(double), slow_sinh(double), slow_cosh(double), slow_tanh(double);
E2_FN e2_expm1(double x) {
  dd e = e2_exp(x, 0), s = dd_2sum(e.h, -1.0);
  E2_RET(s.h, s.l + e.l, e.h * E2_W, expm1);
}
E2_FN e2_sinh(double x) {
  dd p = e2_exp(x, -1), m = e2_exp(-x, -1), s = dd_2sum(p.h, -m.h);
  E2_RET(s.h, s.l + (p.l - m.l), (p.h + m.h) * E2_W, sinh);
}
E2_FN e2_cosh(double x) {
  dd p = e2_exp(x, -1), m = e2_exp(-x, -1), s = dd_2sum(p.h, m.h);
  E2_RET(s.h, s.l + (p.l + m.l), s.h * E2_W, cosh);
}
E2_FN e2_tanh(double x) {
  dd p = e2_exp(x, -1), m = e2_exp(-x, -1), d = dd_2sum(p.h, -m.h), s = dd_2sum(p.h, m.h);
  double dl = d.l + (p.l - m.l), sl = s.l + (p.l + m.l), q = d.h / s.h;
  double r = mathri_fma(-q, s.h, d.h) + mathri_fma(-q, sl, dl);
  E2_RET(q, r / (s.h + sl), 0x1p-79, tanh);
}
#endif
