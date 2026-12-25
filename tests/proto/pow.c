/* A prototype of the faster pow_cr, round-to-nearest only, not generated and not proved: the
   designs POW-1 (a double-double middle stage before the integer path) and POW-2 (a shorter first
   stage). It returns RN(x^y) wherever one of its tests passes, else the result of mathri_pow_cr.

     proto_pow          POW-2, then POW-1, then mathri_pow_cr
     proto_pow_now      the first stage of the present pow_cr, then POW-1, then mathri_pow_cr

   -DPROTO_COUNT counts the calls of the middle stage and of mathri_pow_cr. proto_pow_dd_fast and
   proto_pow_dd_mid give the unrounded result and its width, for proto/check_pow.c. */
#include <stdint.h>
#include <string.h>
#include "pow_tab.h"

double mathri_impl_pow_cr(double, double);
long proto_nmid, proto_nslow;
#ifdef PROTO_COUNT
#define COUNT(v) (void)__atomic_fetch_add(&v, 1, __ATOMIC_RELAXED)
#else
#define COUNT(v) (void)0
#endif
#define FMA __builtin_fma
#define FABS __builtin_fabs
#define EXP(c, v) __builtin_expect(!!(c), v)
static inline uint64_t B(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static inline double D(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }

#define OFF UINT64_C(0x3fe66aaaaaaaaaab)
#define TOP UINT64_C(0xfff0000000000000)

/* positive normal x != 1 and 2^-70 <= |y| < 2^64 */
static inline int dom(double x, double y) {
  return !((B(x) - UINT64_C(0x0010000000000000) >= UINT64_C(0x7fe0000000000000)) |
           (B(FABS(y)) - UINT64_C(0x3b90000000000000) >= UINT64_C(0x0860000000000000)) |
           (B(x) == UINT64_C(0x3ff0000000000000)));
}

/* k as a double without cvtsi2sd: k added to the word of 1.5*2^52 */
static inline double kd(uint64_t U) {
  return D(UINT64_C(0x4338000000000000) + (uint64_t)((int64_t)U >> 52)) - 0x1.8p52;
}

struct dd { double hi, lo, e; int64_t k; };

/* the middle stage: 2^(y log2 x) = (hi + lo) 2^k, off by less than e; 0 if out of range */
static inline int mid(double x, double y, struct dd *o) {
  const uint64_t U = B(x) - OFF, j = (U >> 44) & 255;
  const double z = D(B(x) - (U & TOP));
  const double r = FMA(z, PL[j][0], -1.0), s0 = kd(U) + PL[j][1];
  const double p1 = r * C1h, p1e = FMA(r, C1l, FMA(r, C1h, -p1));
  const double s2 = r * r, s2e = FMA(r, r, -s2);
  const double p2 = s2 * C2h, p2e = FMA(s2, C2h, -p2) + FMA(s2, C2l, s2e * C2h);
  const double q = FMA(FMA(FMA(FMA(FMA(FMA(ML9, r, ML8), r, ML7), r, ML6), r, ML5), r, ML4), r, ML3);
  const double p3 = (s2 * r) * q;
  const double s = s0 + p1, e1 = p1 - (s - s0), t = s + p2, e2 = p2 - (t - s);
  const double l0 = p3 + (p2e + (p1e + (PL[j][2] + (e1 + e2))));
  const double H = t + l0, Lo = l0 - (H - t);
  const double P = y * H, Pe = FMA(y, Lo, FMA(y, H, -P));
  if (!(FABS(P) < 1012.0)) return 0;
  const double v = P + 0x1.8p44, rr = P - (v - 0x1.8p44);
  const uint64_t n = B(v), i = n & 255;
  /* 2^(rr + Pe) = 2^rr (1 + Pe ln 2) to 2^-83 */
  const double Eh = D(PE[i][0] + (i << 44)), El = Eh * D(PE[i][1]);
  const double g1 = rr * LNh, g1e = FMA(rr, LNl, FMA(rr, LNh, -g1));
  const double a2 = rr * rr, a2e = FMA(rr, rr, -a2);
  const double g2 = a2 * E2h, g2e = FMA(a2, E2h, -g2) + FMA(a2, E2l, a2e * E2h);
  const double g3 = (a2 * rr) * FMA(FMA(FMA(FMA(ME7, rr, ME6), rr, ME5), rr, ME4), rr, ME3);
  const double u = g1 + g2, V = (g2 - (u - g1)) + (g3 + (g2e + g1e));
  const double m = Eh * u, me = FMA(Eh, u, -m);
  o->hi = Eh + m;
  o->lo = FMA(o->hi, Pe * LNh, (m - (o->hi - Eh)) + (me + FMA(Eh, V, FMA(El, u, El))));
  const double w1 = FABS(y) * 0x1p-75, w2 = FABS(P) * 0x1p-67;
  o->e = o->hi * ((w1 < w2 ? w1 : w2) + 0x1p-70);
  o->k = (int64_t)(n << 12) >> 20;
  return 1;
}

static __attribute__((noinline, cold)) double slow(double x, double y) {
  COUNT(proto_nslow);
  return mathri_impl_pow_cr(x, y);
}

static __attribute__((noinline, cold)) double middle(double x, double y) {
  struct dd o;
  if (dom(x, y) && mid(x, y, &o)) {
    COUNT(proto_nmid);
    const double lo = o.hi + (o.lo - o.e), hi = o.hi + (o.lo + o.e);
    if (EXP(lo == hi, 1)) return D(B(lo) + ((uint64_t)o.k << 52));
  }
  return slow(x, y);
}

/* POW-2: the first stage; the bracket q of T(1 + q), its width and T */
static inline int fast(double x, double y, double *T, double *q, double *E) {
  const uint64_t U = B(x) - OFF, j = (U >> 44) & 255;
  const double z = D(B(x) - (U & TOP));
  const double r = FMA(z, PL[j][0], -1.0), s0 = kd(U) + PL[j][1];
  const double ph = r * C1h, pe = FMA(r, C1h, -ph), sh = s0 + ph, b = ph - (sh - s0), r2 = r * r;
  const double Q = FMA(r2, FMA(r2, FMA(r, FL7, FL6), FMA(r, FL5, FL4)), FMA(r, FL3, FL2));
  const double lo = FMA(r2, Q, (pe + FMA(r, C1l, PL[j][2])) + b);
  const double th = y * sh, tl = FMA(y, lo, FMA(y, sh, -th));
  const double v = FMA(y, FMA(r2, FL2, sh), 0x1.8p44), nf = v - 0x1.8p44;
  const uint64_t i = B(v) & 255;
  const double Tt = D(PE[i][1]);
  *T = D((B(v) << 44) + PE[i][0]);
  const double rr = th - nf, re = rr + tl, re2 = re * re;
  const double Qe = FMA(re2, FMA(re, FE5, FE4), FMA(re, FE3, FE2));
  const double X = FMA(Tt, FMA(rr, LNh, 1.0), tl * LNh);
  *q = FMA(rr, LNh, FMA(re2, Qe, X));
  *E = FMA(FABS(tl), 0x1p-50, 0x1p-61);
  return (FABS(th) < 1012.0) & (FABS(tl) < 0x1p-6);
}

double proto_pow(double x, double y) {
  double T, q, E;
  if (EXP(dom(x, y), 1) && EXP(fast(x, y, &T, &q, &E), 1)) {
    const double res = FMA(T, q, T);
    if (EXP(FMA(T, q - E, T) == FMA(T, q + E, T), 1)) return res;
  }
  return middle(x, y);
}

/* the first stage of the present pow_cr: c/impl/pow_cr.c, with res returned before the test */
extern const uint64_t mathri_tab_log2_inv[], mathri_tab_log2_log_hi[], mathri_tab_log2_log_lo[], mathri_tab_exp2_pow256_pairs[];
double proto_pow_now(double x, double y) {
  if (EXP(dom(x, y), 1)) {
    const uint64_t w = B(x), u = w + UINT64_C(0x19955555555555), k = u >> 52, j = (u >> 45) & 127;
    const double z = D(w - (k << 52) + UINT64_C(0x4000000000000000)), R = D(mathri_tab_log2_inv[j]);
    const double s0 = (D(UINT64_C(0x4338000000000000) + k) - 0x1.8p52) - 0x1p10 + D(mathri_tab_log2_log_hi[j]);
    const double ll = D(mathri_tab_log2_log_lo[j]), Ah = s0 * LNh;
    const double Al = FMA(s0, LNh, -Ah) + (s0 * LNl + ll * LNh);
    const double zr = z * R, zl = FMA(z, R, -zr), wh = zr - 1, rr = wh * wh, hw = -0.5 * wh;
    const double t2 = Ah + wh, e1 = Ah - t2 + wh, hi = FMA(hw, wh, t2), e2 = FMA(hw, wh, t2 - hi);
    const double p = FMA(rr * rr, FMA(rr, 0x1.c71c71c71c71cp-4, FMA(wh, -0.125, 0x1.2492492492492p-3)),
      FMA(rr, FMA(wh, -0x1.5555555555555p-3, 0x1.999999999999ap-3), FMA(wh, -0.25, 0x1.5555555555555p-2)));
    const double lo = FMA(wh * rr, p, Al + e1 + FMA(zl, rr - wh, zl)), H = hi + lo, L = hi - H + lo + e2;
    const double yh = y * C1h, yl = FMA(y, C1h, -yh) + y * C1l, th = yh * H;
    const double tl = FMA(yh, H, -th) + FMA(yh, L, yl * H);
    if (EXP(FABS(th) < 1012.0, 1)) {
      const double v = th + 0x1.8p44, r = th - (v - 0x1.8p44);
      const uint64_t i = (B(v) & 255) << 1;
      const double T = D(mathri_tab_exp2_pow256_pairs[i] + ((B(v) >> 8) << 52)), tr = D(mathri_tab_exp2_pow256_pairs[i + 1]);
      const double E = FMA(FABS(th), 0x1.2p-65, 0x1.ap-62), r2 = r * r;
      const double Q = FMA(r2, FMA(r, 0x1.5d87fe78a6731p-10, 0x1.3b2ab6fba4e77p-7),
                           FMA(r, 0x1.c6b08d704a0cp-5, 0x1.ebfbdff82c58fp-3));
      const double c = FMA(FMA(tr, r, tl), FMA(r, 0x1.ebfbdff82c58fp-2, LNh), tr);
      const double a = FMA(T, FMA(r2, Q, FMA(r, LNh, c - E)), T), b = FMA(T, FMA(r2, Q, FMA(r, LNh, c + E)), T);
      const double res = FMA(T, FMA(r2, Q, FMA(r, LNh, c)), T);
      if (EXP(a == b, 1)) return res;
    }
  }
  return middle(x, y);
}

/* for check_pow.c: the parts (a, b) with x^y ~ (a + b) 2^k, |error| < e */
int proto_pow_dd_mid(double x, double y, double *a, double *b, double *e, int *k) {
  struct dd o;
  if (!dom(x, y) || !mid(x, y, &o)) return 0;
  *a = o.hi, *b = o.lo, *e = o.e, *k = (int)o.k;
  return 1;
}
int proto_pow_dd_fast(double x, double y, double *a, double *b, double *e, int *k) {
  double T, q, E;
  if (!dom(x, y) || !fast(x, y, &T, &q, &E)) return 0;
  *a = T, *b = q, *e = E, *k = 0; /* T(1 + q) */
  return 1;
}
