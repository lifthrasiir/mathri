/* C prototypes of the fast paths of log, log2, log10, log1p, asinh, acosh and atanh, binary64,
 * correctly rounded in round-to-nearest: a kernel good to about 2^-67, Ziv's test on it, and the
 * present correctly rounded program (mathri_impl_<f>_cr) as the cold second stage. Tables:
 * tools/gen/log/synth_log64_fast.py. Checked and timed by tests/proto/log64_fast.c.
 *
 * The kernel, for x = 2^k·z, z in [0.7, 1.4), and a tail t (|t| <= 3·2^-53·x):
 *   v = z·R[j] - 1 exactly;  h = s + v' (s = k·CH + Lh[j] exact, v' = v or the head of v/log b)
 *   l = (rounding of h) + lo + v²·q(v);  e = cE·2^-53·v² + 2^-70·|h|
 * h + l is within e of the result; it is returned if h + (l - e) and h + (l + e) agree, since both
 * are then RN(h + l). The exponent is used biased by 1024: the tables hold -1024·CH, -1024·CL. */
#ifndef LOG64_FAST_H
#define LOG64_FAST_H
#include <stdint.h>
#include <string.h>
#include "log64_fast_tab.h"

double mathri_impl_log_cr(double), mathri_impl_log2_cr(double), mathri_impl_log10_cr(double),
    mathri_impl_log1p_cr(double), mathri_impl_asinh_cr(double), mathri_impl_acosh_cr(double),
    mathri_impl_atanh_cr(double);

/* LOG64_PROBE: every slow call is counted, and the kernel's h, l and e are kept, for the tests. */
#ifdef LOG64_PROBE
static _Thread_local uint64_t probe_slow;
static _Thread_local double probe_h, probe_l, probe_e;
#define KEEP(h, l, e) (probe_h = (h), probe_l = (l), probe_e = (e))
#define SLOW(f, x) (probe_slow++, probe_e = 0, mathri_impl_##f##_cr(x))
#else
#define KEEP(h, l, e) ((void)0)
#define SLOW(f, x) mathri_impl_##f##_cr(x)
#endif

#define FMA(a, b, c) __builtin_fma(a, b, c)
#define UNLIKELY(c) __builtin_expect(!!(c), 0)
#define INL static inline __attribute__((always_inline))
INL uint64_t bits(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
INL double dbl(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
/* The exponent as a double without cvtsi2sd, which merges into its register's old value on x86. */
INL double i2d(uint64_t k) { return dbl(k | UINT64_C(0x4330000000000000)) - 0x1p52; }
#define OFFADD (UINT64_C(0x4000000000000000) - UINT64_C(0x3fe66aaaaaaaaaab))
#define SQRT(x) __builtin_sqrt(x)
#define ABS(x) __builtin_fabs(x)
#define SIGNOF(x) (bits(x) & UINT64_C(0x8000000000000000))

#define QUINT(B, v, v2) \
  FMA(v2, FMA(v2, FMA(v, L##B##_P5, L##B##_P4), FMA(v, L##B##_P3, L##B##_P2)), FMA(v, L##B##_P1, L##B##_P0))
#define REDUCE(T) \
  uint64_t u = ix + OFFADD, kk = u >> 52; \
  const lrow *r = &T[(u >> 45) & 127]; \
  double z = dbl(ix - (kk << 52) + UINT64_C(0x4000000000000000)); \
  double v = FMA(z, r->r, -1.0), f = i2d(kk), v2 = v * v;
#define FINISH(cE, slow, ret) \
  double y = h + l, e = FMA(v2, (cE) * 0x1p-53, ABS(h) * 0x1p-70); \
  KEEP(h, l, e); \
  if (UNLIKELY(h + (l - e) != h + (l + e))) return slow; \
  return ret;

static __attribute__((noinline, cold)) double slow_log(double x) { return SLOW(log, x); }
static __attribute__((noinline, cold)) double slow_log2(double x) { return SLOW(log2, x); }
static __attribute__((noinline, cold)) double slow_log10(double x) { return SLOW(log10, x); }
static __attribute__((noinline, cold)) double slow_log1p(double x) { return SLOW(log1p, x); }
static __attribute__((noinline, cold)) double slow_asinh(double x) { return SLOW(asinh, x); }
static __attribute__((noinline, cold)) double slow_acosh(double x) { return SLOW(acosh, x); }
static __attribute__((noinline, cold)) double slow_atanh(double x) { return SLOW(atanh, x); }

#define NORMAL(ix) ((ix) - UINT64_C(0x10000000000000) < UINT64_C(0x7fe0000000000000))

__attribute__((noinline)) double proto_log(double x) {
  uint64_t ix = bits(x);
  if (UNLIKELY(!NORMAL(ix))) return slow_log(x);
  REDUCE(Le_T)
  double s = FMA(f, Le_CH, r->lh), lo = FMA(f, Le_CL, r->ll);
  double h = s + v, l0 = ((s - h) + v) + lo;
  double l = FMA(v2, QUINT(e, v, v2), l0);
  FINISH(Le_CE, slow_log(x), y)
}

__attribute__((noinline)) double proto_log2(double x) {
  uint64_t ix = bits(x);
  if (UNLIKELY(!NORMAL(ix))) return slow_log2(x);
  REDUCE(L2_T)
  double th = v * L2_C0H, tl = FMA(v, L2_C0H, -th);
  double s = f + r->lh, lt = FMA(v, L2_C0L, r->ll);
  double h = s + th, l0 = ((s - h) + th) + (tl + lt);
  double l = FMA(v2, QUINT(2, v, v2), l0);
  FINISH(L2_CE, slow_log2(x), y)
}

__attribute__((noinline)) double proto_log10(double x) {
  uint64_t ix = bits(x);
  if (UNLIKELY(!NORMAL(ix))) return slow_log10(x);
  REDUCE(L10_T)
  double th = v * L10_C0H, tl = FMA(v, L10_C0H, -th);
  double s = FMA(f, L10_CH, r->lh), lt = FMA(v, L10_C0L, FMA(f, L10_CL, r->ll));
  double h = s + th, l0 = ((s - h) + th) + (tl + lt);
  double l = FMA(v2, QUINT(10, v, v2), l0);
  FINISH(L10_CE, slow_log10(x), y)
}

/* log(X + T), X in [2^-1022, 2^1022): with d = T·2^-k·R, log(1 + v + d) = log(1 + v) + d·(1 - v)
 * but for d·v². */
#define LOGK(X, T) \
  uint64_t ix = bits(X); \
  REDUCE(Le_T) \
  double sc = dbl((2047 - kk) << 52); \
  double s = FMA(f, Le_CH, r->lh), lo = FMA(f, Le_CL, r->ll); \
  double d = (T) * (sc * r->r), d1 = FMA(-v, d, d); \
  double h = s + v, l0 = ((s - h) + v) + (lo + d1); \
  double l = FMA(v2, QUINT(e, v, v2), l0);

/* 2^-26 <= |x| < 2^1020 by the word without its sign. */
#define MID(ax) ((ax) - UINT64_C(0x3e50000000000000) < UINT64_C(0x7fb0000000000000) - UINT64_C(0x3e50000000000000))

__attribute__((noinline)) double proto_log1p(double x) {
  uint64_t ux = bits(x), ax = ux & UINT64_C(0x7fffffffffffffff);
  if (UNLIKELY(ax - UINT64_C(0x3e50000000000000) >= UINT64_C(0x04f0000000000000) || ux >= UINT64_C(0xbff0000000000000)))
    return slow_log1p(x);
  double X = 1 + x, T = x - (X - 1); /* exact below 2^53, where X - 1 is */
  LOGK(X, T)
  FINISH(Le_CE_D1, slow_log1p(x), y)
}

__attribute__((noinline)) double proto_asinh(double x) {
  uint64_t ax = bits(x) & UINT64_C(0x7fffffffffffffff);
  if (UNLIKELY(!MID(ax))) return slow_asinh(x);
  double a = ABS(x), X, T;
  if (__builtin_expect(a < 0x1p25, 1)) {
    double p = a * a, pl = FMA(a, a, -p);
    double sh = p + 1, sl = p - (sh - 1);
    double q = SQRT(sh), i = 0.5 / q, rl = (FMA(-q, q, sh) + (sl + pl)) * i;
    X = q + a, T = (a - (X - q)) + rl;
  } else {
    X = a + a, T = 0.5 / a;
  }
  LOGK(X, T)
  FINISH(Le_CE_D3, slow_asinh(x), dbl(bits(y) | SIGNOF(x)))
}

__attribute__((noinline)) double proto_acosh(double x) {
  uint64_t ux = bits(x);
  if (UNLIKELY(ux - UINT64_C(0x3ff0000000000001) >= UINT64_C(0x7fb0000000000000) - UINT64_C(0x3ff0000000000001)))
    return slow_acosh(x);
  double X, T;
  if (__builtin_expect(x < 0x1p25, 1)) {
    double g = x - 1, p = x + 1, pl = 1 - (p - x);
    double sh = g * p, sl = FMA(g, pl, FMA(g, p, -sh));
    double q = SQRT(sh), i = 0.5 / q, rl = (FMA(-q, q, sh) + sl) * i;
    X = x + q, T = (q - (X - x)) + rl;
  } else {
    X = x + x, T = -0.5 / x;
  }
  LOGK(X, T)
  FINISH(Le_CE_D3, slow_acosh(x), y)
}

__attribute__((noinline)) double proto_atanh(double x) {
  uint64_t ax = bits(x) & UINT64_C(0x7fffffffffffffff);
  if (UNLIKELY(ax - UINT64_C(0x3e50000000000000) >= UINT64_C(0x3ff0000000000000) - UINT64_C(0x3e50000000000000)))
    return slow_atanh(x);
  double n = 1 + x, nl = x - (n - 1), D = 1 - x, dl = (1 - D) - x;
  double q = n / D, i = 1 / D;
  double T = (FMA(-q, D, n) + FMA(-q, dl, nl)) * i;
  LOGK(q, T)
  FINISH(Le_CE_D3, slow_atanh(x), 0.5 * y)
}
#endif
