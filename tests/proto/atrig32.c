/*
 * C prototypes of the faster correctly rounded binary32 inverse trigonometric functions
 * (round-to-nearest only), to measure their speed and test them before and beside the proofs.
 * Tables: tests/proto/gen_atrig32.py. Driver: tests/proto/atrig32_test.c.
 */
#include <math.h>
#include <stdint.h>
#include <string.h>
#include <immintrin.h>
#include "atrig32_tab.h"

static inline uint32_t w32(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static inline float f32(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }
static inline uint64_t w64(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static inline double f64(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
#define FMA __builtin_fma
#define COLD __attribute__((noinline, cold))
#define RARE(c) __builtin_expect(!!(c), 0)
/* bitwise operations on doubles in the vector registers */
static inline __m128d vd(double x) { return _mm_set_sd(x); }
static inline double dv(__m128d x) { return _mm_cvtsd_f64(x); }
static inline double dand(double x, uint64_t m) { return dv(_mm_and_pd(vd(x), vd(f64(m)))); }
static inline double dor(double x, double y) { return dv(_mm_or_pd(vd(x), vd(y))); }
static inline double dsel(double m, double x, double y) { /* m ? x : y, bitwise */
  return dv(_mm_or_pd(_mm_and_pd(vd(m), vd(x)), _mm_andnot_pd(vd(m), vd(y))));
}
static inline double dsign(double y, double x) { /* y >= 0 with the sign of x */
  return dor(y, dand(x, 1ull << 63));
}

#define PI2 0x1.921fb54442d18p+0

/* ---- atanf, atanpif ---- */

static COLD float atan_rest(float x, int pi) {
  uint32_t ax = w32(x) & 0x7fffffff;
  double a = x, s = a * a;
  if (ax < 0x3d000000) {
    if (pi) {
      if (ax == 0) return x;
      const double *k = K_atanpi;
      double p = FMA(s, FMA(s, FMA(s, FMA(s, k[4], k[3]), k[2]), k[1]), k[0]);
      return (float)(a * p);
    }
    if (ax < 0x39800000) return (float)(a * (1 - 0x1p-26));
    const double *q = Q_atan;
    double p = FMA(s, FMA(s, FMA(s, q[3], q[2]), q[1]), q[0]);
    return (float)FMA(a * s, p, a);
  }
  if (ax > 0x7f800000) return x + x;
  if (ax >= 0x4c800000) { /* 2^26 */
    double h = pi ? 0.5 : PI2;
    if (pi) h -= 0x1p-27; /* below 1/2, above the midpoint 1/2 - 2^-26 */
    if (pi && ax == 0x7f800000) h = 0.5;
    return (float)copysign(h, a);
  }
  const double *b = pi ? B_atanpi : B_atan;
  double u = 1 / fabs(a), v = u * u, v2 = v * v, v4 = v2 * v2;
  double p = FMA(v4, FMA(v2, FMA(v, b[7], b[6]), FMA(v, b[5], b[4])),
                 FMA(v2, FMA(v, b[3], b[2]), FMA(v, b[1], b[0])));
  return (float)copysign(FMA(-u, p, pi ? 0.5 : PI2), a);
}
static COLD float atanf_rest(float x) { return atan_rest(x, 0); }
static COLD float atanpif_rest(float x) { return atan_rest(x, 1); }

static inline float atan_fast(float x, const double (*T)[8], float (*rest)(float)) {
  uint32_t aw = w32(x) & 0x7fffffff;
  if (RARE(aw - 0x3d000000u >= 0x03800000u)) return rest(x);
  const double *t = (const double *)((const char *)T + (((aw >> 19) - 1952) << 6));
  double xd = x;
  double c = dor(dand(xd, 0x7fff000000000000), f64(0x0000800000000000));
  double r = dand(xd, ~(1ull << 63)) - c, r2 = r * r, r4 = r2 * r2;
  double y = FMA(r4, FMA(r2, FMA(r, t[7], t[6]), FMA(r, t[5], t[4])),
                 FMA(r2, FMA(r, t[3], t[2]), FMA(r, t[1], t[0])));
  return (float)dsign(y, xd);
}
float proto_atanf(float x) { return atan_fast(x, T_atan, atanf_rest); }
float proto_atanpif(float x) { return atan_fast(x, T_atanpi, atanpif_rest); }

/* ---- asinf, acosf, asinpif, acospif ---- */

/* k: 0 asin, 1 acos, 2 asinpi, 3 acospi */
static COLD float arc_rest(float x, int k) {
  uint32_t ux = w32(x), ax = ux & 0x7fffffff;
  double a = x, s = a * a;
  if (ax < 0x3c800000) {
    if (k == 2) {
      if (ax == 0) return x;
      const double *c = K_asinpi;
      return (float)(a * FMA(s, FMA(s, FMA(s, FMA(s, c[4], c[3]), c[2]), c[1]), c[0]));
    }
    if (k == 3) {
      const double *c = K_asinpi;
      return (float)FMA(-a, FMA(s, FMA(s, FMA(s, FMA(s, c[4], c[3]), c[2]), c[1]), c[0]), 0.5);
    }
    const double *q = Q_asin;
    if (k == 0 && ax < 0x39800000) return ax ? (float)(a * (1 + 0x1p-26)) : x;
    double p = FMA(s, FMA(s, FMA(s, q[3], q[2]), q[1]), q[0]);
    if (k == 0) return (float)FMA(a * s, p, a);
    return (float)FMA(-(a * s), p, PI2 - a);
  }
  if (ax == 0x3f800000) {
    int n = ux >> 31;
    switch (k) {
    case 0: return (float)(n ? -PI2 : PI2);
    case 1: return n ? 0x1.921fb6p+1f : 0.0f;
    case 2: return n ? -0.5f : 0.5f;
    default: return n ? 1.0f : 0.0f;
    }
  }
  if (ax > 0x7f800000) return x + x;
  return (x - x) / (x - x);
}
#define REST(f, k) static COLD float f##_rest(float x) { return arc_rest(x, k); }
REST(asinf, 0) REST(acosf, 1) REST(asinpif, 2) REST(acospif, 3)

static const uint64_t M_arc[2] = {~0ull, 1ull << 63};

static inline float arc_fast(float x, const double (*T)[7], int acos, double H,
                             float (*rest)(float)) {
  uint32_t aw = w32(x) & 0x7fffffff;
  if (RARE(aw - 0x3c800000u >= 0x03000000u)) return rest(x);
  const double *t = T[(aw >> 19) - 1936];
  double xd = x, a = dand(xd, ~(1ull << 63)), a2 = a * a;
  double f = dv(_mm_sqrt_pd(vd(1 - a)));
  double m = f64(M_arc[aw >= 0x3e800000u]);
  double u = dsel(m, xd, f);
  double p = FMA(a2, FMA(a2, FMA(a, t[5], t[4]), FMA(a, t[3], t[2])), FMA(a, t[1], t[0]));
  double d = dsign(t[6], xd);
  return acos ? (float)FMA(u, p, H - d) : (float)FMA(-u, p, d);
}
float proto_asinf(float x) { return arc_fast(x, T_asin, 0, 0, asinf_rest); }
float proto_acosf(float x) { return arc_fast(x, T_asin, 1, PI2, acosf_rest); }
float proto_asinpif(float x) { return arc_fast(x, T_asinpi, 0, 0, asinpif_rest); }
float proto_acospif(float x) { return arc_fast(x, T_asinpi, 1, 0.5, acospif_rest); }

/* ---- atan2f, atan2pif ---- */

/* [4 sign(y) + 2 sign(x) + (|y| > |x|)]: C, sigma of v = C + sigma·atan(lo/hi) */
#define OCT(h, p) {{0, 1}, {h, -1}, {p, -1}, {h, 1}, {-0.0, -1}, {-h, 1}, {-p, 1}, {-h, -1}}
static const double O_atan2[8][2] = OCT(PI2, 0x1.921fb54442d18p+1);
static const double O_atan2pi[8][2] = OCT(0.5, 1.0);

/* the slow path: the present function (c/impl) */
extern float mathri_impl_atan2f_cr(float y, float x);
extern float mathri_impl_atan2pif_cr(float y, float x);
long proto_slow_calls; /* counted with -DCOUNT_SLOW */
#ifdef COUNT_SLOW
#define SLOW __atomic_add_fetch(&proto_slow_calls, 1, __ATOMIC_RELAXED)
#else
#define SLOW (void)0
#endif
static COLD float atan2f_slow(float y, float x) { SLOW; return mathri_impl_atan2f_cr(y, x); }
static COLD float atan2pif_slow(float y, float x) { SLOW; return mathri_impl_atan2pif_cr(y, x); }

static inline float atan2_fast(float y, float x, const double (*T)[2], const double (*O)[2],
                               const double *k, float (*slow)(float, float)) {
  uint32_t uy = w32(y), ux = w32(x), ay = uy & 0x7fffffff, ax = ux & 0x7fffffff;
  uint32_t gt = ay > ax, lo = gt ? ax : ay, hi = gt ? ay : ax;
  int32_t d = (int32_t)(lo - hi);
  if (RARE(lo < 0x00800000 || hi >= 0x7f800000 || d < -(25 << 23))) return slow(y, x);
  double a = f32(lo), b = f32(hi);
  const double *ct = T[400 + (d >> 19)];
  const double *cs = O[((uy >> 31) << 2) | ((ux >> 31) << 1) | gt];
  double c = ct[0], t = ct[1], C = cs[0], g = cs[1];
  double h = FMA(-c, b, a) / FMA(c, a, b);
  double s = h * h, s2 = s * s;
  double p = FMA(s2, FMA(s, k[3], k[2]), FMA(s, k[1], k[0]));
  double v = FMA(g * h, p, FMA(g, t, C));
  uint32_t l = (uint32_t)w64(v);
  if (RARE(((l - 0x10000000u + 96) & 0x1fffffff) <= 192)) return slow(y, x);
  return (float)v;
}
float proto_atan2f(float y, float x) {
  return atan2_fast(y, x, T_atan2, O_atan2, P_atan2, atan2f_slow);
}
float proto_atan2pif(float y, float x) {
  return atan2_fast(y, x, T_atan2pi, O_atan2pi, P_atan2pi, atan2pif_slow);
}
