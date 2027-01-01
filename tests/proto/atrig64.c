/* C prototypes of the two-stage binary64 inverse trigonometric functions (round-to-nearest only):
 * a table-driven first stage whose result is tested in the shadow of the return ("block Z"), and the
 * library's correctly rounded program (mathri_<f>_cr, or SLOW_<f>) from the start when the test fails.
 * Not proved themselves: they state the algorithms so that their speed and rejection rate can be measured
 * apart from the library. The programs in Lean differ in the constants of some tests, set by the error
 * bounds that are proved (atan2, atan2pi: 1 + 2^-9, here 1 + 2^-13). tests/proto/build.sh builds the
 * test and the benchmark; tables: tools/gen/atrig/atrig64_tables.py.
 *
 * Block Z: for |s| >= |L|, y = s + L and r = L - (y - s) exactly. If |s + L - f| <= eps*|y| and
 * c >= 1/(1 - 2^54 eps), then fma(r, c, y) == y implies y = RN(f). */
#include <string.h>
#include "../../c/internal.h"
#include "atrig64_tab.h"
#include "mathri.h"

/* check_proto (build.sh) counts the calls of the second stage. */
#ifdef PROTO_COUNT
unsigned long long proto_slow;
#define COUNTED(e) (__atomic_fetch_add(&proto_slow, 1, __ATOMIC_RELAXED), (e))
#else
#define COUNTED(e) (e)
#endif
#define SLOW1(f) static MATHRI_NOINLINE MATHRI_COLD double slow_##f(double x) { return COUNTED(mathri_##f##_cr(x)); }
#define SLOW2(f) static MATHRI_NOINLINE MATHRI_COLD double slow_##f(double y, double x) { return COUNTED(mathri_##f##_cr(y, x)); }
SLOW1(asin) SLOW1(acos) SLOW1(asinpi) SLOW1(acospi) SLOW1(atan) SLOW1(atanpi) SLOW2(atan2) SLOW2(atan2pi)

#define fma __builtin_fma
#define sel mathri_seld_ltd /* sel(x, y, a, b) = x < y ? a : b, without a branch */
static inline uint64_t bits(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static inline double dbl(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
#define ABSM UINT64_C(0x7fffffffffffffff)
#define SGNM UINT64_C(0x8000000000000000)

/* c = 1/(1 - 2^54 eps), rounded up a little. The arcsine kernel's error is below 1.35*2^-61*|m|, so eps
 * depends on the bound of |m/f(x)| on each side of 1/2. */
#define CZ_LO 0x1.02bb000000000p+0  /* |m/f| <= 1: asin below 1/2, acos from 1/2 up */
#define CZ_HI 0x1.0544000000000p+0  /* 6/pi: asin from 1/2 up */
#define CZ_AC 0x1.014c000000000p+0  /* 3/(2 pi): acos below 1/2 */
#define CZ_ATAN 0x1.0008p+0 /* eps = 1.01*2^-68 */

#define BLOCKZ(s, L, C, slow) do {                                         \
    const double y_ = (s) + (L), r_ = (L) - (y_ - (s));                    \
    if (__builtin_expect(fma(r_, (C), y_) != y_, 0)) return slow;          \
    return y_; } while (0)

/* asin, acos, asinpi, acospi: f(x) = C + m*S(w) (S over pi for the pi versions), w = x^2 below 1/2
 * and (1 - |x|)/2 from there on, S by rows around j/128. */
static MATHRI_ALWAYS_INLINE double arc(double x, const double (*T)[8], int cosine, double c2h, double c2l,
                                       uint64_t tiny, double (*slow)(double)) {
  const uint64_t ax = bits(x) & ABSM;
  if (__builtin_expect(ax - tiny >= UINT64_C(0x3ff0000000000000) - tiny, 0)) return slow(x);
  const double a = dbl(ax);
  const double u = sel(a, 0.5, a, 1 - a), v = sel(a, 0.5, a, 0.5);
  const double s0 = fma(u, v, 0x1.8p45);
  const double jd = s0 - 0x1.8p45;
  const double *R = T[bits(s0) & 63];
  const double t = fma(u, v, -jd);
  const double q = 2 * (1 - a), m0 = __builtin_sqrt(q), g = 0.5 / q;
  const double ml0 = fma(-m0, m0, q) * (m0 * g);
  double m, ml, C, Cl, cz;
  if (cosine) { /* lo: pi/2 - x S; hi: m0 S, or pi - m0 S for x < 0 */
    const double nm = sel(x, 0.0, -m0, m0), nl = sel(x, 0.0, -ml0, ml0);
    const double hC = sel(x, 0.0, 2 * c2h, 0.0), hCl = sel(x, 0.0, 2 * c2l, 0.0);
    m = sel(a, 0.5, -x, nm); ml = sel(a, 0.5, 0.0, nl);
    C = sel(a, 0.5, c2h, hC); Cl = sel(a, 0.5, c2l, hCl);
    cz = sel(x, 0.5, CZ_AC, CZ_LO);
  } else { /* lo: x S; hi: sg (pi/2 - m0 S) */
    const uint64_t sg = bits(x) & SGNM;
    m = sel(a, 0.5, x, dbl(bits(-m0) ^ sg)); ml = sel(a, 0.5, 0.0, dbl(bits(-ml0) ^ sg));
    cz = sel(a, 0.5, CZ_LO, CZ_HI);
    C = sel(a, 0.5, 0.0, dbl(bits(c2h) ^ sg)); Cl = sel(a, 0.5, 0.0, dbl(bits(c2l) ^ sg));
  }
  const double t2 = t * t;
  const double P = fma(t2, fma(t2, fma(t, R[7], R[6]), fma(t, R[5], R[4])), fma(t, R[3], R[2]));
  const double fl = fma(t, P, R[1]);
  const double ph = m * R[0], pl = fma(m, R[0], -ph);
  const double s = C + ph, e = (C - s) + ph;
  const double L = fma(m, fl, (Cl + e) + fma(ml, R[0], pl));
  BLOCKZ(s, L, cz, slow(x));
}
double proto_asin(double x) { return arc(x, asin_rows, 0, PI2H, PI2L, UINT64_C(0x3e50000000000000), slow_asin); }
double proto_acos(double x) { return arc(x, asin_rows, 1, PI2H, PI2L, UINT64_C(0x3c80000000000000), slow_acos); }
double proto_asinpi(double x) { return arc(x, asinpi_rows, 0, 0.5, 0, UINT64_C(0x3e50000000000000), slow_asinpi); }
double proto_acospi(double x) { return arc(x, asinpi_rows, 1, 0.5, 0, UINT64_C(0x3c80000000000000), slow_acospi); }

/* atan, atanpi: arctan a = arctan t + arctan((a - t)/(1 + a t)), t = a to 7 bits. */
double proto_atan(double x) {
  const uint64_t ux = bits(x), ax = ux & ABSM;
  if (__builtin_expect(ax - UINT64_C(0x3f70200000000000) >= UINT64_C(0x406fe00000000000) - UINT64_C(0x3f70200000000000), 0)) return slow_atan(x);
  const uint64_t tw = (ax + (UINT64_C(1) << 45)) & ~((UINT64_C(1) << 46) - 1);
  const double *T = atan_tab[(tw - UINT64_C(0x3f70000000000000)) >> 46], a = dbl(ax), t = dbl(tw);
  const double n = a - t, dh = fma(a, t, 1), dl = fma(a, t, 1 - dh), zh = n / dh, rdh = 1 / dh, S = zh * zh;
  const double P = fma(S * S, fma(S, C9, C7), fma(S, C5, C3));
  const double res = fma(-zh, dl, fma(-zh, dh, n));
  const double s = T[0] + zh, e = zh - (s - T[0]);
  const double L = fma(zh * S, P, fma(rdh, res, T[1])) + e;
  const double y = s + L, r = L - (y - s);
  if (__builtin_expect(fma(r, CZ_ATAN, y) != y, 0)) return slow_atan(x);
  return dbl(bits(y) ^ (ux & SGNM));
}
double proto_atanpi(double x) {
  const uint64_t ux = bits(x), ax = ux & ABSM;
  double s, L;
  const double a = dbl(ax);
  if (__builtin_expect(ax - UINT64_C(0x3e40000000000000) >= UINT64_C(0x406fe00000000000) - UINT64_C(0x3e40000000000000), 0)) return slow_atanpi(x);
  if (__builtin_expect(ax < UINT64_C(0x3f70200000000000), 0)) {
    const double S = a * a, P = fma(S * S, fma(S, C9PI, C7PI), fma(S, C5PI, C3PI));
    s = a * IPIH;
    L = fma(a * S, P, fma(a, IPIL, fma(a, IPIH, -s)));
  } else {
    const uint64_t tw = (ax + (UINT64_C(1) << 45)) & ~((UINT64_C(1) << 46) - 1);
    const double *T = atanpi_tab[(tw - UINT64_C(0x3f70000000000000)) >> 46], t = dbl(tw);
    const double n = a - t, dh = fma(a, t, 1), dl = fma(a, t, 1 - dh), zh = n / dh, rdh = 1 / dh, S = zh * zh;
    const double P = fma(S * S, fma(S, C9PI, C7PI), fma(S, C5PI, C3PI));
    const double res = fma(-zh, dl, fma(-zh, dh, n));
    const double ph = zh * IPIH, pl = fma(zh, IPIH, -ph);
    s = T[0] + ph;
    const double e = ph - (s - T[0]), low = fma(zh, IPIL, T[1]) + pl;
    L = fma(zh * S, P, fma(rdh * IPIH, res, low)) + e;
  }
  const double y = s + L, r = L - (y - s);
  if (__builtin_expect(fma(r, CZ_ATAN, y) != y, 0)) return slow_atanpi(x);
  return dbl(bits(y) ^ (ux & SGNM));
}

/* atan2, atan2pi: the table point from the operands' words, one level of divisions, no branch on the
 * quadrant. */
static const double quad[8][2] = { /* bit 0: |y| > |x|, bit 1: x < 0, bit 2: y < 0 */
  {0, 0}, {PI2H, PI2L}, {2 * PI2H, 2 * PI2L}, {PI2H, PI2L}, {-0.0, -0.0}, {-PI2H, -PI2L}, {-2 * PI2H, -2 * PI2L}, {-PI2H, -PI2L}};
static const double quadpi[8] = {0, 0.5, 1, 0.5, -0.0, -0.5, -1, -0.5};
static inline uint64_t lg(uint64_t w) { return (w >> 42) + atan2_corr[(w >> 45) & 127]; }
#define ATAN2_HEAD(slow, ROWS)                                                                              \
  const uint64_t ux = bits(x), uy = bits(y), wx = ux & ABSM, wy = uy & ABSM;                                \
  if (__builtin_expect((wx >> 52) - 512 > 1022 || (wy >> 52) - 512 > 1022, 0)) return slow(y, x);           \
  const int64_t d = (int64_t)(lg(wy) - lg(wx));                                                             \
  const uint64_t D = (uint64_t)(d < 0 ? -d : d);                                                            \
  if (__builtin_expect(D >= 54 * 1024, 0)) return slow(y, x);                                               \
  uint64_t j = (D + 16) >> 5; j = j < 225 ? j : 225;                                                        \
  const double *R = ROWS[j];                                                                                \
  const double fx = dbl(wx), fy = dbl(wy), A = mathri_mind(fx, fy), B = mathri_maxd(fx, fy);                \
  const uint64_t gt = wy > wx, sg = (ux ^ uy ^ (gt << 63)) & SGNM;                                          \
  const double As = dbl(bits(A) ^ sg), Bs = dbl(bits(B) ^ sg);                                              \
  const uint64_t qi = gt | (ux >> 63) << 1 | (uy >> 63) << 2;                                               \
  const double t = R[0], sTh = dbl(bits(R[1]) ^ sg), sTl = dbl(bits(R[2]) ^ sg);                            \
  const double p = t * Bs, pl0 = fma(t, Bs, -p), nh = fma(-t, Bs, As), nl = ((As - p) - nh) - pl0;          \
  const double dh = fma(t, A, B), dl = fma(t, A, B - dh), zh = nh / dh, rdh = 1 / dh;                       \
  const double res = fma(-zh, dh, nh) + fma(-zh, dl, nl), S = zh * zh
double proto_atan2(double y, double x) {
  ATAN2_HEAD(slow_atan2, atan2_rows);
  const double C = quad[qi][0], Cl = quad[qi][1];
  const double fh = C + sTh, flo = (Cl + sTl) + ((C - fh) + sTh);
  const double P = fma(S * S, fma(S, C9, C7), fma(S, C5, C3));
  const double s = fh + zh, e = zh - (s - fh);
  const double L = fma(zh * S, P, fma(rdh, res, flo)) + e;
  BLOCKZ(s, L, CZ_ATAN, slow_atan2(y, x));
}
double proto_atan2pi(double y, double x) {
  ATAN2_HEAD(slow_atan2pi, atan2pi_rows);
  const double C = quadpi[qi];
  const double fh = C + sTh, flo = sTl + ((C - fh) + sTh);
  const double P = fma(S * S, fma(S, C9PI, C7PI), fma(S, C5PI, C3PI));
  const double ph = zh * IPIH, pl = fma(zh, IPIH, -ph);
  const double s = fh + ph, e = ph - (s - fh), low = fma(zh, IPIL, flo) + pl;
  const double L = fma(zh * S, P, fma(rdh * IPIH, res, low)) + e;
  BLOCKZ(s, L, CZ_ATAN, slow_atan2pi(y, x));
}
