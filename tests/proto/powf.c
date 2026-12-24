/* A prototype of a faster powf_cr (the design POWF-1), round-to-nearest only, not generated and not
   proved: a 2^-39 kernel in binary64, its result converted once, and the rounding test on its word.
   Where the test fails, or x or the result is not normal, mathri_powf_cr. -DPROTO_COUNT counts
   those calls. */
#include <stdint.h>
#include <string.h>
#include "powf_tab.h"

float mathri_impl_powf_cr(float, float);
long proto_nslowf;
#define FMA __builtin_fma
#define EXP(c, v) __builtin_expect(!!(c), v)
static inline uint64_t B(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static inline uint32_t Bf(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static inline double D(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }

static __attribute__((noinline, cold)) float slow(float x, float y) {
#ifdef PROTO_COUNT
  __atomic_fetch_add(&proto_nslowf, 1, __ATOMIC_RELAXED);
#endif
  return mathri_impl_powf_cr(x, y);
}

/* E ~ 2^(y log2 x) and whether t is in [-125, 127) */
static inline int kern(float x, float y, double *E) {
  const uint32_t u = Bf(x) - UINT32_C(0x3f335556), j = (u >> 16) & 127;
  const uint64_t w64 = B((double)x);
  const double z = D(w64 - ((w64 - UINT64_C(0x3fe66aaaaaaaaaab)) & UINT64_C(0xfff0000000000000)));
  const double k = D(UINT64_C(0x4338000000000000) + (uint64_t)(int64_t)((int32_t)u >> 23)) - 0x1.8p52;
  const double w = FMA(z, FL[j][0], -1.0), w2 = w * w, kt = k + FL[j][1];
  const double in = FMA(w2, FMA(w, FC5, FC4), FMA(w, FC3, FC2));
  const double t = (double)y * FMA(w2, in, FMA(w, FC1, kt));
  const double v = t + 0x1.8p45, r = t - (v - 0x1.8p45);
  const uint64_t n = B(v);
  const double Tn = D((n << 45) + FX[n & 127]);
  *E = FMA(Tn, r * FMA(r, FMA(r, FE3, FE2), FE1), Tn);
  return n - (UINT64_C(0x42c8000000000000) - 16000) < 32256;
}

float proto_powf(float x, float y) {
  if (EXP(!((Bf(x) - UINT32_C(0x00800000) >= UINT32_C(0x7f000000)) |
            ((Bf(y) & UINT32_C(0x7fffffff)) - 1 >= UINT32_C(0x7f7fffff)) |
            (Bf(x) == UINT32_C(0x3f800000))), 1)) {
    double E;
    const int ok = kern(x, y, &E);
    if (EXP(ok & (((B(E) + (UINT64_C(1) << 28) + (UINT64_C(1) << 15)) & ((UINT64_C(1) << 29) - 1)) >
                  (UINT64_C(1) << 16)), 1))
      return (float)E;
  }
  return slow(x, y);
}

/* for check_powf.c */
int proto_powf_kern(float x, float y, double *E) { return kern(x, y, E); }
