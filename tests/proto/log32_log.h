/* C prototypes of the binary32 logarithms on the kernel LK (docs/logf.md): a fast path with a
 * proved bracket [r, r + 2^-38] of the logarithm and, where the ends round apart, the program in
 * c/ (mathri_impl_<f>_cr). The tables come from tests/proto/gen_log32.py.
 * And of atanhf (LK at (1 + x)/(1 - x)), acoshf and asinhf (polynomials by cells). */
#include <stdint.h>
#include <string.h>

#include "log32_tab.h"

static inline uint32_t pr_u32(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static inline uint64_t pr_u64(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static inline double pr_f64(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }

#define PR_LK(name, B)                                                                        \
  static inline __attribute__((always_inline)) double name(double v) {                        \
    const uint64_t iv = pr_u64(v);                                                            \
    const double *t = LK##B##_T + (iv >> 43 & 510);                                           \
    const double z = pr_f64((iv & 0xfffffffffffff) | 0x3ff0000000000000);                     \
    const double w = __builtin_fma(z, t[0], -LK##B##_LAM);                                    \
    const double T = __builtin_fma((double)(int64_t)(iv >> 52), LK##B##_K, t[1]);             \
    return T + __builtin_fma(w * w, __builtin_fma(w, LK##B##_Q1, LK##B##_Q0), w);             \
  }
PR_LK(pr_lk_e, e)
PR_LK(pr_lk_2, 2)
PR_LK(pr_lk_10, 10)
PR_LK(pr_lk_h, h)

#define PR_LOG(f, lk)                                                                         \
  float mathri_impl_##f##_cr(float);                                                          \
  float proto_##f(float x) {                                                                  \
    if (__builtin_expect(pr_u32(x) - 1 < 0x7f7fffff, 1)) {                                    \
      const double r = lk((double)x);                                                         \
      const float y = (float)r;                                                               \
      if (__builtin_expect(!(y < (float)(r + 0x1p-38)), 1)) return y;                         \
    }                                                                                         \
    return mathri_impl_##f##_cr(x);                                                           \
  }
PR_LOG(logf, pr_lk_e)
PR_LOG(log2f, pr_lk_2)
PR_LOG(log10f, pr_lk_10)

/* 2^-7 <= |x|, -1 < x < inf; smaller arguments go to the program in c/. */
#define PR_LOG1P(f, lk)                                                                       \
  float mathri_impl_##f##_cr(float);                                                          \
  float proto_##f(float x) {                                                                  \
    const uint32_t ix = pr_u32(x);                                                            \
    if (__builtin_expect((ix & 0x7fffffff) - 0x3c000000 < 0x43800000 && ix < 0xbf800000, 1)) { \
      const double r = lk(1.0 + (double)x);                                                   \
      const float y = (float)r;                                                               \
      if (__builtin_expect(!(y < (float)(r + 0x1p-38)), 1)) return y;                         \
    }                                                                                         \
    return mathri_impl_##f##_cr(x);                                                           \
  }
PR_LOG1P(log1pf, pr_lk_e)
PR_LOG1P(log2p1f, pr_lk_2)
PR_LOG1P(log10p1f, pr_lk_10)

/* log((1 + x)/(1 - x))/2 for 2^-5 <= |x| < 1, the Taylor polynomial for 2^-12 <= |x| < 2^-5. */
float mathri_impl_atanhf_cr(float);
float proto_atanhf(float x) {
  const uint32_t ax = pr_u32(x) & 0x7fffffff;
  const double X = (double)x;
  if (__builtin_expect(ax - 0x3d000000 < 0x02800000, 1)) {
    const double r = pr_lk_h((1.0 + X) / (1.0 - X));
    const float y = (float)r;
    if (__builtin_expect(!(y < (float)(r + 0x1p-38)), 1)) return y;
  } else if (ax - 0x39800000 < 0x03800000) {
    const double z = X * X, z2 = z * z;
    const double q = __builtin_fma(z2, __builtin_fma(z, 0x1.c71c71c71c71cp-4, 0x1.2492492492492p-3),
                                   __builtin_fma(z, 0x1.999999999999ap-3, 0x1.5555555555555p-2));
    const double r = __builtin_fma(X * z, q, X);
    const float y = (float)__builtin_fma(r, -0x1p-45, r);
    if (__builtin_expect(y == (float)__builtin_fma(r, 0x1p-45, r), 1)) return y;
  }
  return mathri_impl_atanhf_cr(x);
}

/* sqrt(x - 1)·G(x), G by cells, for 1 < x < 8. */
float mathri_impl_acoshf_cr(float);
float proto_acoshf(float x) {
  const uint32_t i = pr_u32(x) - 0x3f800000;
  if (__builtin_expect(i - 1 < 0x017fffff, 1)) {
    const double X = (double)x;
    const double *c = ACOSH_T + (i >> 15 & 0x3fc);
    const double d = X - pr_f64((pr_u64(X) & 0xffffc00000000000) | 0x200000000000);
    const double g = __builtin_fma(d * d, __builtin_fma(d, c[3], c[2]), __builtin_fma(d, c[1], c[0]));
    const double r = __builtin_sqrt(X - 1.0) * g;
    const float y = (float)r;
    if (__builtin_expect(!(y < (float)__builtin_fma(r, 0x1p-35, r)), 1)) return y;
  }
  return mathri_impl_acoshf_cr(x);
}

/* A polynomial by cells of |x| for 2^-4 <= |x| < 8, the Taylor polynomial for 2^-12 <= |x| < 2^-4. */
float mathri_impl_asinhf_cr(float);
float proto_asinhf(float x) {
  const uint32_t ax = pr_u32(x) & 0x7fffffff, i = ax - 0x3d800000;
  const double X = (double)x;
  if (__builtin_expect(i < 0x03800000, 1)) {
    const double *c = ASINH_T + (i >> 16 & 0x3f8);
    const uint64_t a = pr_u64(X) & 0x7fffffffffffffff;
    const double d = pr_f64(a) - pr_f64((a & 0xffff000000000000) | 0x800000000000);
    const double d2 = d * d;
    const double p = __builtin_fma(d2, __builtin_fma(d2, __builtin_fma(d, c[5], c[4]), __builtin_fma(d, c[3], c[2])),
                                   __builtin_fma(d, c[1], c[0]));
    const double r = pr_f64(pr_u64(p) | (pr_u64(X) & 0x8000000000000000));
    const float y = (float)r;
    if (__builtin_expect(y == (float)__builtin_fma(r, 0x1p-37, r), 1)) return y;
  } else if (ax - 0x39800000 < 0x04000000) {
    const double z = X * X;
    const double q = __builtin_fma(z * z, __builtin_fma(z, 0x1.f1c71c71c71c7p-6, -0x1.6db6db6db6db7p-5),
                                   __builtin_fma(z, 0x1.3333333333333p-4, -0x1.5555555555555p-3));
    const double r = __builtin_fma(X * z, q, X);
    const float y = (float)__builtin_fma(r, -0x1p-39, r);
    if (__builtin_expect(y == (float)__builtin_fma(r, 0x1p-39, r), 1)) return y;
  }
  return mathri_impl_asinhf_cr(x);
}
