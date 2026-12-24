/* The kernels of tests/proto/exp64.c. */
#ifndef MATHRI_PROTO_EXP64_H
#define MATHRI_PROTO_EXP64_H
#include <stdint.h>
#include "internal.h"
#include "mathri.h"
#include "exp64_tab.h"

#ifdef PROTO_STATS
extern _Thread_local uint64_t proto_slow; /* calls of a second stage */
#define PROTO_COUNT() (proto_slow++)
#define PROTO_COUNT_E2() (void)0
#else
#define PROTO_COUNT() (void)0
#define PROTO_COUNT_E2() (void)0
#endif

#define EXPM1_DELTA 0x1.f8p-62
#define HYP_G 0x1.64p-61
#define TANH_E 0x1.8p-53

/* e^x ~ t + t*q */
typedef struct { double t, q; } ek;
/* expm1(x) ~ A + t*q, A = t - 1 exactly */
typedef struct { double t, q, A; } mk;
/* sinh(x) ~ D + (tp*qp - tm*qm), cosh(x) ~ S + (tp*qp + tm*qm), D = tp - tm and S = tp + tm exactly */
typedef struct { double tp, qp, tm, qm, D, S; } hk;
/* tanh(x) ~ T + l */
typedef struct { double T, l; } tk;

/* x = k*ln2/512 + r */
#define R512(x, SH, s, r) \
  double s = mathri_fma(x, 0x1.71547652b82fep9, SH); \
  double s##_k = s - (SH); \
  double r = mathri_fma(-s##_k, 0x1.abc9e3b39803fp-65, mathri_fma(-s##_k, 0x1.62e42fefa39efp-10, x))

static inline __attribute__((always_inline)) ek ker_exp(double x) {
  R512(x, 0x1.8p52, s, r);
  uint64_t v = mathri_bits64(s);
  const uint64_t *e = pt_T[v & 511];
  double t = mathri_double(e[0] + (v << 43)), tr = mathri_double(e[1]);
  double w = r * r;
  double p = mathri_fma(r, mathri_fma(r, PC_C4, PC_C3), 0.5);
  return (ek){t, mathri_fma(w, p, r + tr)};
}

#define EXP_POLY(D1, D2, D3, D4) \
  uint64_t v = mathri_bits64(s); \
  const uint64_t *e = pt_T[v & 511]; \
  double t = mathri_double(e[0] + (v << 43)), tr = mathri_double(e[1]); \
  double w = r * r; \
  double P = mathri_fma(w, mathri_fma(r, D4, D3), mathri_fma(r, D2, D1)); \
  return (ek){t, mathri_fma(r, P, tr)}

static inline __attribute__((always_inline)) ek ker_exp2(double x) {
  double s = x + 0x1.8p43, r = x - (s - 0x1.8p43);
  EXP_POLY(PC_2D1, PC_2D2, PC_2D3, PC_2D4);
}

static inline __attribute__((always_inline)) ek ker_exp10(double x) {
  double s = mathri_fma(x, 0x1.a934f0979a371p10, 0x1.8p52), k = s - 0x1.8p52;
  double r = mathri_fma(-k, -0x1.9dc1da994fd21p-68, mathri_fma(-k, 0x1.34413509f79ffp-11, x));
  EXP_POLY(PC_10D1, PC_10D2, PC_10D3, PC_10D4);
}

static inline __attribute__((always_inline)) mk ker_expm1(double x) {
  R512(x, 0x1.8p52, s, r);
  uint64_t v = mathri_bits64(s);
  const uint64_t *e = pt_H[v & 511];
  double t = mathri_double(e[0] + (v << 43)), la = mathri_double(e[1]);
  double w = r * r;
  double p = mathri_fma(r, mathri_fma(r, PC_C4, PC_C3), 0.5);
  return (mk){t, mathri_fma(w, p, r + mathri_fma(la, r, la)), t - 1};
}

static inline __attribute__((always_inline)) hk ker_hyp(double x) {
  R512(x, 0x1.8p52 - 512, s, r); /* the bias halves both exponentials */
  uint64_t v = mathri_bits64(s), u = (uint64_t)-1024 - v;
  const uint64_t *ep = pt_H[v & 511], *em = pt_H[u & 511];
  double tp = mathri_double(ep[0] + (v << 43)), lp = mathri_double(ep[1]);
  double tm = mathri_double(em[0] + (u << 43)), lm = mathri_double(em[1]);
  double w = r * r, e = mathri_fma(w, PC_C4, 0.5), o = PC_C3 * r;
  double qp = mathri_fma(w, e + o, r + mathri_fma(lp, r, lp));
  double qm = mathri_fma(w, e - o, mathri_fma(-lm, r, lm) - r);
  return (hk){tp, qp, tm, qm, tp - tm, tp + tm};
}

/* The masks in the vector registers. */
#if defined(__SSE2__)
#include <emmintrin.h>
static inline double pv_mid(double x) { /* the low 47 bits replaced by 100...0 */
  __m128d v = _mm_and_pd(_mm_set_sd(x), _mm_castsi128_pd(_mm_set1_epi64x(-(1ll << 47))));
  return _mm_cvtsd_f64(_mm_or_pd(v, _mm_castsi128_pd(_mm_set1_epi64x(1ll << 46))));
}
static inline double pv_xorsign(double a, double x) { /* a times the sign of x */
  return _mm_cvtsd_f64(_mm_xor_pd(_mm_set_sd(a), _mm_and_pd(_mm_set_sd(x), _mm_set1_pd(-0.0))));
}
#else
static inline double pv_mid(double x) {
  return mathri_double((mathri_bits64(x) & ~((UINT64_C(1) << 47) - 1)) | (UINT64_C(1) << 46));
}
static inline double pv_xorsign(double a, double x) {
  return mathri_double(mathri_bits64(a) ^ (mathri_bits64(x) & (UINT64_C(1) << 63)));
}
#endif

static inline __attribute__((always_inline)) tk ker_tanh(double x) {
  uint64_t i = (mathri_bits64(mathri_fabs(x)) >> 47) - (UINT64_C(0x3fb0000000000000) >> 47);
  const uint64_t *e = pt_TH[i];
  double T = mathri_double(e[0]), Tl = mathri_double(e[1]);
  double A = mathri_double(e[2]), Al = mathri_double(e[3]);
  double r = x - pv_mid(x), ra = pv_xorsign(r, x), w = r * r;
  double P = mathri_fma(w, 0x1.8618618618618p-4 /* 2/21 */, 1.0);
  double Q = mathri_fma(w, mathri_fma(w, 0x1.3813813813814p-7 /* 1/105 */, 0x1.b6db6db6db6dbp-2 /* 3/7 */), 1.0);
  double h = w * mathri_fma(w, -0x1.3813813813814p-7, -0x1.5555555555555p-2);
  double v = T * ra, g = mathri_fma(-v, P, h) / mathri_fma(v, P, Q);
  double z = A * r;
  double l = mathri_fma(A, r, mathri_fma(z, g, mathri_fma(r, Al, pv_xorsign(Tl, x))));
  return (tk){pv_xorsign(T, x), l};
}
#endif
