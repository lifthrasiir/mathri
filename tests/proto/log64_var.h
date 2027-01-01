/* Variants of the fast paths of tests/proto/log64_fast.h (docs/log.md): mathri_atanh_cr is 6b now, the
 * others were measured and not taken.
 * Tables: tools/gen/log/synth_log64_fast.py var.
 *
 * proto_log_1b: 512 intervals (|v| < 2^-9, v exact by the same argument) and a cubic, two FMAs and one
 *   level less, for a table of 16 KB and a wider test.
 * proto_atanh_6b: the kernel of log(X + T)/2 on a table of its own, with w = v/2 = z/2·R - 1/2 exact, so
 *   that the result is not halved at the end.
 * proto_atanh_6d: 6b with v = z·R - 1 beside w, for the polynomial and the test: one more FMA, off the
 *   critical path, and the kernel is that of base e^2 (log's error analysis with another L).
 * proto_atanh_6c: the same on log's table, its two words halved while the exponent is converted. */
#ifndef LOG64_VAR_H
#define LOG64_VAR_H
#include "log64_fast.h"
#include "log64_var_tab.h"

__attribute__((noinline)) double proto_log_1b(double x) {
  uint64_t ix = bits(x);
  if (UNLIKELY(!NORMAL(ix))) return slow_log(x);
  uint64_t u = ix + OFFADD, kk = u >> 52;
  const lrow *r = &L1B_T[(u >> 43) & 511];
  double z = dbl(ix - (kk << 52) + UINT64_C(0x4000000000000000));
  double v = FMA(z, r->r, -1.0), f = i2d(kk), v2 = v * v;
  double s = FMA(f, Le_CH, r->lh), lo = FMA(f, Le_CL, r->ll);
  double h = s + v, l0 = ((s - h) + v) + lo;
  double l = FMA(v2, FMA(v2, FMA(v, L1B_P3, L1B_P2), FMA(v, L1B_P1, L1B_P0)), l0);
  FINISH(L1B_CE, slow_log(x), y)
}

#define ATANH_HALF(TAB, H) \
  uint64_t ax = bits(x) & UINT64_C(0x7fffffffffffffff); \
  if (UNLIKELY(ax - UINT64_C(0x3e50000000000000) >= UINT64_C(0x3ff0000000000000) - UINT64_C(0x3e50000000000000))) \
    return slow_atanh(x); \
  double n = 1 + x, nl = x - (n - 1), D = 1 - x, dl = (1 - D) - x; \
  double q = n / D, i = 1 / D; \
  double T = (FMA(-q, D, n) + FMA(-q, dl, nl)) * i; \
  uint64_t ix = bits(q), u = ix + OFFADD, kk = u >> 52; \
  const lrow *r = &TAB[(u >> 45) & 127]; \
  double z = dbl(ix - (kk << 52) + UINT64_C(0x3ff0000000000000)); \
  double w = FMA(z, r->r, -0.5), f = i2d(kk), w2 = w * w; \
  double sc = dbl((2046 - kk) << 52); \
  double s = FMA(f, 0.5 * Le_CH, H(r->lh)), lo = FMA(f, 0.5 * Le_CL, H(r->ll)); \
  double d = T * (sc * r->r), d1 = FMA(-(w + w), d, d); \
  double h = s + w, l0 = ((s - h) + w) + (lo + d1); \
  double l = FMA(w2, FMA(w2, FMA(w2, FMA(w, 64 * Le_P5, 32 * Le_P4), FMA(w, 16 * Le_P3, 8 * Le_P2)), \
    FMA(w, 4 * Le_P1, 2 * Le_P0)), l0); \
  double y = h + l, e = FMA(w2, (2 * Le_CE_D3) * 0x1p-53, ABS(h) * 0x1p-70); \
  KEEP(2 * h, 2 * l, 2 * e); \
  if (UNLIKELY(h + (l - e) != h + (l + e))) return slow_atanh(x); \
  return y;
#define ASIS(t) (t)
#define HALVED(t) (0.5 * (t))
__attribute__((noinline)) double proto_atanh_6b(double x) { ATANH_HALF(L6B_T, ASIS) }
__attribute__((noinline)) double proto_atanh_6c(double x) { ATANH_HALF(Le_T, HALVED) }
__attribute__((noinline)) double proto_atanh_6d(double x) {
  uint64_t ax = bits(x) & UINT64_C(0x7fffffffffffffff);
  if (UNLIKELY(ax - UINT64_C(0x3e50000000000000) >= UINT64_C(0x3ff0000000000000) - UINT64_C(0x3e50000000000000)))
    return slow_atanh(x);
  double n = 1 + x, nl = x - (n - 1), D = 1 - x, dl = (1 - D) - x;
  double q = n / D, i = 1 / D;
  double T = (FMA(-q, D, n) + FMA(-q, dl, nl)) * i;
  uint64_t ix = bits(q), u = ix + OFFADD, kk = u >> 52, zw = ix - (kk << 52);
  const lrow *r = &L6B_T[(u >> 45) & 127];
  double v = FMA(dbl(zw + UINT64_C(0x4000000000000000)), r->r, -1.0);
  double w = FMA(dbl(zw + UINT64_C(0x3ff0000000000000)), r->r, -0.5), f = i2d(kk), v2 = v * v;
  double s = FMA(f, 0.5 * Le_CH, r->lh), lo = FMA(f, 0.5 * Le_CL, r->ll);
  double d = T * (dbl((2046 - kk) << 52) * r->r), d1 = FMA(-v, d, d);
  double h = s + w, l0 = ((s - h) + w) + (lo + d1);
  double l = FMA(v2, FMA(v2, FMA(v2, FMA(v, 0.5 * Le_P5, 0.5 * Le_P4), FMA(v, 0.5 * Le_P3, 0.5 * Le_P2)),
    FMA(v, 0.5 * Le_P1, 0.5 * Le_P0)), l0);
  double y = h + l, e = FMA(v2, (0.5 * Le_CE_D3) * 0x1p-53, ABS(h) * 0x1p-70);
  KEEP(2 * h, 2 * l, 2 * e);
  if (UNLIKELY(h + (l - e) != h + (l + e))) return slow_atanh(x);
  return y;
}
#endif
