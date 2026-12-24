/* Prototypes of faster kernels for the binary32 exponentials and hyperbolics, all on one plan: one
 * binary64 kernel and one conversion in the caller's rounding mode, no rounding test, no exception
 * table. Each PF_IN(ux) says whether an input lies in the fast range; outside it the prototype
 * calls slow_FUNC, which the includer defines (in the library: the program it replaces).
 * tab.h is written by gen.py. Build with -mfma -ffp-contract=off -frounding-math. */
#ifndef EXP32_H
#define EXP32_H
#include <math.h>
#include <stdint.h>
#include <string.h>
#if defined(__x86_64__)
#include <immintrin.h>
#endif
#include "tab.h"

static inline uint32_t bf(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float fb(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static inline double db(uint64_t u) { double f; memcpy(&f, &u, 8); return f; }
#define FMA __builtin_fma
#define FMAF __builtin_fmaf
#define LIKELY(c) __builtin_expect(!!(c), 1)

/* double(t + (bits(s) << c)), in the vector registers. */
static inline double tab_shl(const uint64_t *t, float s, int c) {
#if defined(__x86_64__) && !defined(EXP32_GPR)
  __m128i v = _mm_castps_si128(_mm_set_ss(s));
  __asm__("" : "+x"(v)); /* keeps clang from moving the shift to a general register */
  return _mm_cvtsd_f64(_mm_castsi128_pd(
      _mm_add_epi64(_mm_slli_epi64(v, c), _mm_loadl_epi64((const __m128i *)t))));
#else
  return db(*t + ((uint64_t)bf(s) << c));
#endif
}

/* 2^(j/256)-scaled tail: te·(1 + r·q(r)), as a binary64. */
static inline double tail8(float s, double r, const double *c) {
  const double te = tab_shl(&T8[bf(s) & 255], s, 44);
  const double r2 = r * r, a = FMA(r, c[1], c[0]), b = FMA(r, c[3], c[2]);
  return FMA(te * r, FMA(r2, b, a), te);
}

static inline double ker_expf(float x) {
  const float s = FMAF(x, 0x1.715476p0f, 0x1.8p15f);
  const double kd = (double)(s - 0x1.8p15f);
  return tail8(s, FMA((double)x, 0x1.71547652b82fep0, -kd), C2);
}
static inline double ker_exp2f(float x) {
  const float s = x + 0x1.8p15f;
  return tail8(s, (double)(x - (s - 0x1.8p15f)), C2);
}
static inline double ker_exp10f(float x) {
  const float s = FMAF(x, 0x1.a934f0p1f, 0x1.8p15f);
  const double kd = (double)(s - 0x1.8p15f);
  return tail8(s, FMA(-kd, 0x1.34413509f79ffp-2, (double)x), C10);
}

/* (te - 1) + te·(TL + (b^r - 1)); c is log b, w0 = fma(r, c, TL) or r + TL. */
static inline double tail7(float s, double r, double w0, const double *e) {
  const double te = tab_shl(&T7[bf(s) & 127], s, 45);
  const double r2 = r * r, a = FMA(r, e[1], e[0]), b = FMA(r, e[3], e[2]);
  return FMA(te, FMA(r2, FMA(r2, b, a), w0), te - 1.0);
}
static inline double ker_expm1f(float x) {
  const float s = FMAF(x, 0x1.715476p0f, 0x1.8p16f);
  const double kd = (double)(s - 0x1.8p16f);
  const double r = FMA(-kd, 0x1.62e42fefa39efp-1, (double)x);
  return tail7(s, r, r + TL7[bf(s) & 127], EM);
}
static inline double ker_exp2m1f(float x) {
  const float s = x + 0x1.8p16f;
  const double r = (double)(x - (s - 0x1.8p16f));
  return tail7(s, r, FMA(r, 0x1.62e42fefa39efp-1, TL7[bf(s) & 127]), EM2);
}
static inline double ker_exp10m1f(float x) {
  const float s = FMAF(x, 0x1.a934f0p1f, 0x1.8p16f);
  const double kd = (double)(s - 0x1.8p16f);
  const double r = FMA(-kd, 0x1.34413509f79ffp-2, (double)x);
  return tail7(s, r, FMA(r, 0x1.26bb1bbb55516p1, TL7[bf(s) & 127]), EM10);
}

/* sinh and cosh by the addition theorem on the grid of 1/128 (|x| < 255/128). */
static inline double ker_hyp(float x, int cosh) {
  const float s = x + 0x1.8p16f;
  const double r = (double)(x - (s - 0x1.8p16f));
  const double *p = &SC[2 * (bf(s) & 511)];
  const double A = p[cosh], B = p[!cosh], r2 = r * r;
  const double c = FMA(r2, SH[1], SH[0]), q = FMA(r2, SG[1], SG[0]);
  return FMA(B, FMA(r * r2, q, r), FMA(A * r2, c, A));
}
/* e^|x|/2 ± e^-|x|/2 (255/128 <= |x| < 88.72), with the sign of x for sinh. */
static inline double ker_hyp_big(float x, int cosh) {
  const double e = ker_expf(fabsf(x));
  return cosh ? 0.5 * e + 0.5 / e : copysign(0.5 * e - 0.5 / e, (double)x);
}

/* tanh, 2^-5 <= |x| < 8: a degree-7 polynomial per cell, 16 cells per binade. */
static inline double ker_tanhf_cell(float x) {
  const uint32_t ax = bf(x) & 0x7fffffff;
  const double *t = &TH[8 * ((ax - 0x3d000000) >> 19)];
  const double r = (double)(fabsf(x) - fb((ax & 0xfff80000) | 0x40000));
  const double r2 = r * r, r4 = r2 * r2;
  const double a = FMA(r, t[1], t[0]), b = FMA(r, t[3], t[2]), c = FMA(r, t[5], t[4]),
               d = FMA(r, t[7], t[6]);
  return copysign(FMA(r4, FMA(r2, d, c), FMA(r2, b, a)), (double)x);
}
static inline double ker_tanhf_small(float x) {
  const double z = (double)x, z2 = z * z, z4 = z2 * z2;
  const double p = FMA(z4, FMA(z2, THS[4], THS[3]), FMA(z2, THS[2], THS[1]));
  return FMA(z * z2, FMA(z2, p, THS[0]), z);
}

/* The fast ranges [lo, hi) of the magnitude's word. */
#define AX(ux) ((ux) & 0x7fffffffu)
#define RANGE(ux, lo, hi) (AX(ux) - (lo) < (hi) - (lo))
#define PF(f, lo, hi)                                                                              \
  static inline int in_##f(uint32_t u) { return RANGE(u, lo, hi); }                                \
  float slow_##f(float);                                                                           \
  float proto_##f(float x) {                                                                       \
    return LIKELY(in_##f(bf(x))) ? (float)ker_##f(x) : slow_##f(x);                                \
  }
#ifndef EXP32_TEST
#define EXP32_TEST 0
#endif
PF(expf, 0x37800000u, 0x42800000u)     /* 2^-16 .. 64 */
PF(exp2f, 0x3b800000u, 0x42fc0000u)    /* 2^-8 .. 126 */
/* exp10f, exp10m1f: exact cases 10^n leave for the program that decides them in every mode. */
static inline int in_exp10f(uint32_t u) { return RANGE(u, 0x3b800000u, 0x42179999u) && (u & 0xfffff); }
float slow_exp10f(float);
float proto_exp10f(float x) { return LIKELY(in_exp10f(bf(x))) ? (float)ker_exp10f(x) : slow_exp10f(x); }
PF(expm1f, 0x3b800000u, 0x418a0000u)   /* 2^-8 .. 17.25 */
PF(exp2m1f, 0x3c000000u, 0x41c00000u)  /* 2^-7 .. 24 */
static inline int in_exp10m1f(uint32_t u) { return RANGE(u, 0x3c800000u, 0x40f00000u) && (u & 0x1fffff); }
float slow_exp10m1f(float);
float proto_exp10m1f(float x) { return LIKELY(in_exp10m1f(bf(x))) ? (float)ker_exp10m1f(x) : slow_exp10m1f(x); }

#define PH(f, c)                                                                                   \
  static inline int in_##f(uint32_t u) { return RANGE(u, 0x3c000000u, 0x42b17218u); }              \
  static inline double ker_##f(float x) {                                                          \
    return LIKELY(AX(bf(x)) < 0x3fff0000u) ? ker_hyp(x, c) : ker_hyp_big(x, c);                    \
  }                                                                                                \
  float slow_##f(float);                                                                           \
  float proto_##f(float x) {                                                                       \
    if (LIKELY(RANGE(bf(x), 0x3c000000u, 0x3fff0000u))) return (float)ker_hyp(x, c);               \
    return in_##f(bf(x)) ? (float)ker_hyp_big(x, c) : slow_##f(x);                                 \
  }
PH(sinhf, 0)
PH(coshf, 1)

static inline int in_tanhf(uint32_t u) { return RANGE(u, 0x39800000u, 0x41000000u); } /* 2^-12 .. 8 */
static inline double ker_tanhf(float x) {
  return AX(bf(x)) >= 0x3d000000u ? ker_tanhf_cell(x) : ker_tanhf_small(x);
}
float slow_tanhf(float);
float proto_tanhf(float x) {
  const uint32_t u = bf(x);
  if (LIKELY(RANGE(u, 0x3d000000u, 0x41000000u))) return (float)ker_tanhf_cell(x);
  return RANGE(u, 0x39800000u, 0x3d000000u) ? (float)ker_tanhf_small(x) : slow_tanhf(x);
}
#endif
