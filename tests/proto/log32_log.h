/* C prototypes of the binary32 logarithms on the kernel LK (docs/logf.md): a fast path with a
 * proved bracket [r, r + 2^-38] of the logarithm and, where the ends round apart, the program in
 * c/ (mathri_impl_<f>_cr). The tables come from tests/proto/gen_log32.py. */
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
