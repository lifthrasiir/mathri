/* Prototypes of the two-stage binary64 sin, cos, tan, sinpi, cospi, tanpi (hand-written C, nothing
 * here is proved): a first stage with a plain-double tail, whose result y = h + l is returned when
 * the rounding test passes, and the present certified program as the second stage.
 *
 * Only round-to-nearest, only with FMA. `STAGE2(f)` is the present program (libmathri built with
 * -DMATHRI_IMPLS=1). The `_k` functions give the unevaluated pair before the test, for
 * trig64_check.c. */
#ifndef MATHRI_PROTO_TRIG64_H
#define MATHRI_PROTO_TRIG64_H
#include <math.h>
#include <stdint.h>
#include <string.h>

extern const uint64_t mathri_tab_sin_sincos[1024]; /* {S, Sl, C, Cl} of K pi/128, K < 256 */

#define P_LIKELY(c) __builtin_expect(!!(c), 1)
#define P_COLD __attribute__((noinline, cold))
#define P_INL static inline __attribute__((always_inline))

P_INL uint64_t p_bits(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
P_INL double p_dbl(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
P_INL double p_fma(double a, double b, double c) { return __builtin_fma(a, b, c); }
P_INL const uint64_t *p_row(uint32_t K) { return mathri_tab_sin_sincos + 4 * (K & 255); }

typedef struct { double h, l; } p_dd;

#define P_S3 (-0x1.5555555555555p-3)
#define P_S5 0x1.1111111111111p-7
#define P_S7 (-0x1.a01a01a01a01ap-13)
/* U = (pi/256)^2: 1/24 - 0.589 U^2/40320 and -1/720 + 1.57 U/40320 */
#define P_U 1.5059710597998e-4
#define P_C4 (1.0 / 24 - 0.589 * P_U * P_U / 40320)
#define P_C6 (-1.0 / 720 + 1.57 * P_U / 40320)

/* What both sides of tan share: v = sin r - r + rl, c = cos r - 1. */
typedef struct { double r2, r3, v, q1, c; } p_poly;
P_INL p_poly p_polys(double rl, double r) {
  p_poly p;
  p.r2 = r * r;
  p.r3 = r * p.r2;
  const double r4 = p.r2 * p.r2;
  p.v = p_fma(p.r3, p_fma(p.r2, p_fma(p.r2, P_S7, P_S5), P_S3), rl);
  p.q1 = p_fma(p.r2, P_C4, -0.5);
  p.c = p.r2 * p_fma(r4, P_C6, p.q1);
  return p;
}
P_INL p_dd p_side(double S, double Sl, double C, double Cl, double rh, p_poly p) {
  const double m = C * rh, me = p_fma(C, rh, -m);
  const double h = S + m, he = (S - h) + m;
  const double lo = (he + Sl) + p_fma(Cl, rh, me);
  return (p_dd){h, p_fma(C, p.v, p_fma(S, p.c, lo))};
}
P_INL p_dd p_k1(uint32_t K, double rh, double rl, double r) {
  const uint64_t *t = p_row(K);
  return p_side(p_dbl(t[0]), p_dbl(t[1]), p_dbl(t[2]), p_dbl(t[3]), rh, p_polys(rl, r));
}
P_INL int p_ok(double h, double l, double e) { return (h + p_fma(h, -e, l)) == (h + p_fma(h, e, l)); }
/* |y| > 2^-37 |x|, up to a factor of 2 */
P_INL int p_gate(double x, double y) {
  return (int64_t)((p_bits(x) & INT64_MAX) - (p_bits(y) & INT64_MAX)) < (INT64_C(37) << 52);
}

typedef struct { uint32_t K; double rh, rl, r; } p_red;
P_INL p_red p_red2(double x) {
  const double z = p_fma(x, 0x1.45f306dc9c883p5, 0x1.8p52), k = z - 0x1.8p52;
  p_red a;
  a.K = (uint32_t)p_bits(z);
  a.rh = p_fma(k, -0x1.921fb54442d18p-6, x);
  a.rl = k * -0x1.1a62633145c07p-60;
  a.r = a.rh + a.rl;
  return a;
}
P_INL p_red p_redpi(double z, double t) {
  p_red a;
  a.K = (uint32_t)p_bits(z);
  a.rh = t * 0x1.921fb54442d18p1;
  a.rl = p_fma(t, 0x1.1a62633145c07p-53, p_fma(t, 0x1.921fb54442d18p1, -a.rh));
  a.r = a.rh;
  return a;
}

#define P_E 0x1.8p-62
#define P_ET 0x1.4p-61

double mathri_impl_sin_cr(double), mathri_impl_cos_cr(double), mathri_impl_tan_cr(double);
double mathri_impl_sinpi_cr(double), mathri_impl_cospi_cr(double), mathri_impl_tanpi_cr(double);
#ifdef P_COUNT
extern __thread uint64_t p_slow;
#define P_NOTE() (p_slow++)
#else
#define P_NOTE() ((void)0)
#endif
#define STAGE2(f) static P_COLD double p_slow_##f(double x) { P_NOTE(); return mathri_impl_##f##_cr(x); }
STAGE2(sin) STAGE2(cos) STAGE2(tan) STAGE2(sinpi) STAGE2(cospi) STAGE2(tanpi)

/* |x| in [2^-26, 2^30) (cos, tan: 2^-27) by one comparison */
P_INL int p_in(double x, uint64_t lo) {
  return (p_bits(x) & INT64_MAX) - (lo << 52) < ((UINT64_C(1053) - lo) << 52);
}
P_INL int p_inpi(double x) { /* [2^-60, 2^43) */
  return (p_bits(x) & INT64_MAX) - UINT64_C(0x3c30000000000000) < UINT64_C(0x670000000000000);
}

P_INL p_dd p_sin_k(double x) { const p_red a = p_red2(x); return p_k1(a.K, a.rh, a.rl, a.r); }
P_INL p_dd p_cos_k(double x) { const p_red a = p_red2(x); return p_k1(a.K + 64, a.rh, a.rl, a.r); }

double proto_sin(double x) {
  if (P_LIKELY(p_in(x, 997))) {
    const p_dd d = p_sin_k(x);
    const double y = d.h + d.l;
    if (P_LIKELY(p_ok(d.h, d.l, P_E) & p_gate(x, y))) return y;
  }
  return p_slow_sin(x);
}
double proto_cos(double x) {
  if (P_LIKELY(p_in(x, 996))) {
    const p_dd d = p_cos_k(x);
    const double y = d.h + d.l;
    if (P_LIKELY(p_ok(d.h, d.l, P_E) & p_gate(x, y))) return y;
  }
  return p_slow_cos(x);
}

/* The exact cases (t = 0, K a multiple of 64) have rh = rl = 0: left to the second stage. */
P_INL p_dd p_pi_k(double x, uint32_t shift) {
  const double z = x + 0x1.8p45;
  const p_red a = p_redpi(z, x - (z - 0x1.8p45));
  return p_k1(a.K + shift, a.rh, a.rl, a.r);
}
#define PI_FN(f, shift)                                                        \
  double proto_##f(double x) {                                                 \
    if (P_LIKELY(p_inpi(x))) {                                                 \
      const double z = x + 0x1.8p45, t = x - (z - 0x1.8p45);                   \
      if (P_LIKELY((p_bits(t) << 1 | ((uint32_t)p_bits(z) & 63)) != 0)) {      \
        const p_red a = p_redpi(z, t);                                         \
        const p_dd d = p_k1(a.K + shift, a.rh, a.rl, a.r);                     \
        const double y = d.h + d.l;                                            \
        if (P_LIKELY(p_ok(d.h, d.l, P_E))) return y;                           \
      }                                                                        \
    }                                                                          \
    return p_slow_##f(x);                                                      \
  }
PI_FN(sinpi, 0)
PI_FN(cospi, 64)

/* tan: the early quotient (3L). The result is q0 + w up to one rounding; `w` is rho * inv. */
#define P_A3 (-1.0 / 6 + 0.828 * P_U / 120)
/* |q0| < 2^9 */
P_INL int p_nopole(double q0) { return (p_bits(q0) & INT64_MAX) < UINT64_C(0x4080000000000000); }
typedef struct { double q0, rho, inv; } p_quot;
P_INL p_quot p_tan_q(p_red a) {
  const uint64_t *t = p_row(a.K);
  const double S = p_dbl(t[0]), Sl = p_dbl(t[1]), C = p_dbl(t[2]), Cl = p_dbl(t[3]);
  const p_poly p = p_polys(a.rl, a.r);
  const p_dd s = p_side(S, Sl, C, Cl, a.rh, p), c = p_side(C, Cl, -S, -Sl, a.rh, p);
  const double v1 = p_fma(p.r3, P_A3, a.r);
  const double sA = p_fma(C, v1, p_fma(S * p.r2, p.q1, S));
  const double cA = p_fma(-S, v1, p_fma(C * p.r2, p.q1, C));
  const double q0 = sA / cA, inv = 1 / cA;
  const double e1 = p_fma(-q0, c.h, s.h), e2 = p_fma(-q0, c.l, s.l);
  return (p_quot){q0, e1 + e2, inv};
}
P_INL int p_tok(p_quot q) {
  const double w = q.rho * q.inv;
  return (q.q0 + p_fma(q.q0, -P_ET, w)) == (q.q0 + p_fma(q.q0, P_ET, w));
}
double proto_tan(double x) {
  if (P_LIKELY(p_in(x, 996))) {
    const p_quot q = p_tan_q(p_red2(x));
    const double y = p_fma(q.rho, q.inv, q.q0);
    if (P_LIKELY(p_tok(q) & p_gate(x, q.q0) & p_nopole(q.q0))) return y;
  }
  return p_slow_tan(x);
}
double proto_tanpi(double x) {
  if (P_LIKELY(p_inpi(x))) {
    const double z = x + 0x1.8p45, t = x - (z - 0x1.8p45);
    if (P_LIKELY((p_bits(t) << 1 | ((uint32_t)p_bits(z) & 63)) != 0)) {
      const p_quot q = p_tan_q(p_redpi(z, t));
      const double y = p_fma(q.rho, q.inv, q.q0);
      if (P_LIKELY(p_tok(q))) return y;
    }
  }
  return p_slow_tanpi(x);
}
#endif
