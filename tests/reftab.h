/* Reference tables of binary32 functions: for every input word of a function's domain, the
 * correctly rounded result and the side of the exact value, made once with MPFR
 * (tools/gen_reftab.c) and read by the exhaustive harnesses, which take no reference from libm.
 *
 * A word's entry is against a portable approximation A (reftab_approx_*): with RN the exact value
 * f(x) rounded to nearest-even binary32 (with subnormals and overflow) and s = +1 if f(x) > RN,
 * -1 if f(x) < RN, 0 if f(x) = RN,
 *
 *     c = 3·d + s,  d = ord(RN) - ord(A),
 *
 * ord the binary32 grid as consecutive integers (ord(±0) = 0, so a zero RN is stored as +0: the
 * harnesses check the signed zeros of sinpi, cospi and tanpi apart, and reftab_get gives the zeros
 * of the functions marked zsign, such as expm1 and log1p, the sign of x).  A is accurate enough that
 * d = 0 almost everywhere, and f(x) is exact (s = 0) only at a few words, or at words a rule of the
 * function tells (sinpi and cospi: where 2x is an integer, tanpi: where 4x is; by Niven's theorem
 * these are all, and the generator checks it word by word).  So a word with d = 0 and s = 0 exactly
 * where the rule says stores one bit, s > 0, eight to a byte (word index 8·i + k in bit k of byte
 * i); the others are listed as exceptions (word, c), sorted (their bit is 0 and unused).  A needs no
 * proof of accuracy, only to give the same bits
 * on every machine: it uses integer arithmetic and the IEEE 754 operations +, -, *, / and sqrt of
 * binary64 (build with -ffp-contract=off), no other libm function.  It is within a few 2^-53
 * relative of f (Payne-Hanek reduction with 384 bits of 2/pi for sin, cos and tan, exact reduction
 * mod 2 for sinpi, cospi and tanpi, Taylor series).
 *
 * A table covers the words of one to four segments [lo, lo + n), indexed in order.  For an odd
 * function (f(-x) = -f(x)) or an even one, they are the words of |x|.
 *
 * File (little-endian): a header (reftab_hdr), the exceptions (reftab_exc[nexc]), then the
 * ceil(N/8) bytes of bits, N the words of all segments.
 * Kept as FUNC.rt.xz (tools/reftab.py), which reftab_load decodes in memory with tests/xzdec.h; a
 * plain FUNC.rt is read too.
 */
#ifndef MATHRI_REFTAB_H
#define MATHRI_REFTAB_H

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "xzdec.h"

#define REFTAB_VERSION 4
#define REFTAB_APPROX_VERSION 2

enum { REFTAB_NONE, REFTAB_ODD, REFTAB_EVEN };

typedef struct {
  char magic[8]; /* "MATHRIRT" */
  uint32_t version, approx_version;
  char func[16];
  uint32_t sym, nseg;
  uint32_t seg_lo[4], seg_n[4];
  uint32_t nexc, pad;
  uint64_t hash; /* FNV-1a of the exceptions, then of the packed bytes */
  char mpfr[24]; /* the MPFR version that made it */
} reftab_hdr;

typedef struct { uint32_t w; int32_t c; } reftab_exc;

static uint64_t reftab_fnv(uint64_t h, const void *p, uint64_t n) {
  const uint8_t *b = p;
  for (uint64_t i = 0; i < n; i++) {
    h ^= b[i];
    h *= 0x100000001b3u;
  }
  return h;
}
#define REFTAB_FNV0 0xcbf29ce484222325u

static float reftab_f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t reftab_u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

/* The binary32 grid as consecutive integers. */
static int64_t reftab_ord(float x) {
  uint32_t u = reftab_u(x);
  return (u >> 31) ? -(int64_t)(u & 0x7fffffffu) : (int64_t)u;
}
static float reftab_of_ord(int64_t o) {
  return o < 0 ? reftab_f(0x80000000u | (uint32_t)(-o)) : reftab_f((uint32_t)o);
}

/* ---- 2/pi, 384 bits: 0.A2F9836E... (checked against MPFR by the generator) ---- */

static const uint32_t reftab_2pi[16] = {
    0xA2F983, 0x6E4E44, 0x1529FC, 0x2757D1, 0xF534DD, 0xC0DB62, 0x95993C, 0x439041,
    0xFE5163, 0xABDEBB, 0xC561B7, 0x246E3A, 0x424DD2, 0xE00649, 0x2EEA09, 0xD1921C};

/* Bit i of 2/pi after the point (i = 0: 2^-1). */
static int reftab_bit(int i) { return (reftab_2pi[i / 24] >> (23 - i % 24)) & 1; }

/* W[i0] = the 192 bits i0 .. i0 + 191 of 2/pi, most significant limb first, for i0 <= 102. */
static uint64_t reftab_W[103][3];
static int reftab_W_ready;

static void reftab_init(void) {
  if (reftab_W_ready) return;
  for (int i0 = 0; i0 < 103; i0++)
    for (int l = 0; l < 3; l++) {
      uint64_t v = 0;
      for (int b = 0; b < 64; b++) v = (v << 1) | (uint64_t)reftab_bit(i0 + 64 * l + b);
      reftab_W[i0][l] = v;
    }
  reftab_W_ready = 1;
}

/* 256-bit integers, limb 0 least significant. */
typedef struct { uint64_t l[4]; } reftab_u256;

static int reftab_getbit(const reftab_u256 *a, int i) {
  return i < 256 ? (int)((a->l[i / 64] >> (i % 64)) & 1) : 0;
}

static int reftab_top(const reftab_u256 *a) {
  for (int k = 3; k >= 0; k--)
    if (a->l[k]) return 64 * k + 63 - __builtin_clzll(a->l[k]);
  return -1;
}

/* The 64 bits of a from bit lo up (bits below 0 read as 0). */
static uint64_t reftab_bits64(const reftab_u256 *a, int lo) {
  uint64_t v = 0;
  for (int b = 63; b >= 0; b--) {
    int i = lo + b;
    v = (v << 1) | (uint64_t)(i >= 0 ? reftab_getbit(a, i) : 0);
  }
  return v;
}

/* a mod 2^s (s < 256). */
static void reftab_mask(reftab_u256 *a, int s) {
  for (int k = 0; k < 4; k++) {
    int lo = 64 * k;
    if (s <= lo) a->l[k] = 0;
    else if (s < lo + 64) a->l[k] &= (((uint64_t)1 << (s - lo)) - 1);
  }
}

/* 2^s - a, for 0 < a < 2^s, s < 256. */
static void reftab_neg(reftab_u256 *a, int s) {
  uint64_t borrow = 0;
  for (int k = 0; k < 4; k++) {
    uint64_t pk = (s / 64 == k) ? ((uint64_t)1 << (s % 64)) : 0;
    unsigned __int128 d = (unsigned __int128)pk - a->l[k] - borrow;
    a->l[k] = (uint64_t)d;
    borrow = (uint64_t)(d >> 64) ? 1 : 0;
  }
}

/* F·2^-s as a double (F < 2^256), within 2^-52 relative. */
static double reftab_scaled(const reftab_u256 *F, int s) {
  int h = reftab_top(F);
  if (h < 0) return 0;
  int lo = h >= 63 ? h - 63 : 0;
  double d = (double)reftab_bits64(F, lo);
  /* d·2^(lo - s), by exact multiplications by powers of two */
  int e = lo - s;
  while (e <= -512) { d *= 0x1p-512; e += 512; }
  while (e >= 512) { d *= 0x1p512; e -= 512; }
  union { uint64_t u; double d; } p;
  p.u = (uint64_t)(e + 1023) << 52;
  return d * p.d;
}

static double reftab_sin_poly(double t) { /* sin t, 0 <= t <= pi/4 */
  double t2 = t * t;
  double p = 1.0 / 1307674368000.0;            /* 1/15! */
  p = p * t2 - 1.0 / 6227020800.0;             /* 1/13! */
  p = p * t2 + 1.0 / 39916800.0;               /* 1/11! */
  p = p * t2 - 1.0 / 362880.0;                 /* 1/9! */
  p = p * t2 + 1.0 / 5040.0;                   /* 1/7! */
  p = p * t2 - 1.0 / 120.0;
  p = p * t2 + 1.0 / 6.0;
  return t - t * t2 * p;
}

static double reftab_cos_poly(double t) { /* cos t, 0 <= t <= pi/4 */
  double t2 = t * t;
  double p = 1.0 / 20922789888000.0;           /* 1/16! */
  p = p * t2 - 1.0 / 87178291200.0;            /* 1/14! */
  p = p * t2 + 1.0 / 479001600.0;              /* 1/12! */
  p = p * t2 - 1.0 / 3628800.0;                /* 1/10! */
  p = p * t2 + 1.0 / 40320.0;                  /* 1/8! */
  p = p * t2 - 1.0 / 720.0;
  p = p * t2 + 1.0 / 24.0;
  p = p * t2 - 1.0 / 2.0;
  return 1.0 + t2 * p;
}

/* sin(|x| + shift·pi/2) in double, for finite x. */
static double reftab_sin_shift(float x, int shift) {
  uint32_t u = reftab_u(x) & 0x7fffffffu;
  if (u == 0) return shift & 1 ? (shift & 2 ? -1.0 : 1.0) : 0.0;
  int ex = (int)(u >> 23);
  uint64_t m = ex ? (u & 0x7fffffu) | 0x800000u : u;
  int E = (ex ? ex : 1) - 150; /* |x| = m·2^E */
  int i0 = E >= 2 ? E - 2 : 0;
  const uint64_t *W = reftab_W[i0];
  /* P = m·W, 216 bits */
  reftab_u256 P = {{0, 0, 0, 0}};
  unsigned __int128 c = 0;
  for (int k = 0; k < 3; k++) {
    c += (unsigned __int128)m * W[2 - k];
    P.l[k] = (uint64_t)c;
    c >>= 64;
  }
  P.l[3] = (uint64_t)c;
  int s = 192 - (E - i0); /* |x|·2/pi mod 4 = P·2^-s mod 4 */
  int q = reftab_getbit(&P, s) | (reftab_getbit(&P, s + 1) << 1);
  q = (q + shift) & 3;
  int flip = 0;
  if (s < 256) {
    reftab_mask(&P, s);
    if (reftab_getbit(&P, s - 1)) { /* fraction >= 1/2: take 1 - fraction */
      reftab_neg(&P, s);
      flip = 1;
    }
  }
  double t = reftab_scaled(&P, s) * 0x1.921fb54442d18p0; /* pi/2 */
  /* angle q·pi/2 + t, or (q+1)·pi/2 - t when flipped */
  int useCos, neg;
  if (!flip) { /* sin(q·pi/2 + t): sin t, cos t, -sin t, -cos t */
    useCos = q & 1;
    neg = q >= 2;
  } else { /* sin(r·pi/2 - t), r = q + 1: -sin t, cos t, sin t, -cos t */
    int r = (q + 1) & 3;
    useCos = r & 1;
    neg = r == 0 || r == 3;
  }
  double v = useCos ? reftab_cos_poly(t) : reftab_sin_poly(t);
  return neg ? -v : v;
}

/* ---- binary64 building blocks ---- */

#define RT_PIO2 0x1.921fb54442d18p0
#define RT_PIO4 0x1.921fb54442d18p-1
#define RT_PI 0x1.921fb54442d18p1
#define RT_LN2 0x1.62e42fefa39efp-1
#define RT_LN2HI 0x1.62e42feep-1 /* 32 bits: k·RT_LN2HI is exact for |k| < 2^21 */
#define RT_LN2LO 0x1.a39ef35793c76p-33
#define RT_INVLN2 0x1.71547652b82fep0
#define RT_LN10 0x1.26bb1bbb55516p1
#define RT_L2_10HI 0x1.a934f09p1 /* 29 bits: x·RT_L2_10HI is exact for a binary32 x */
#define RT_L2_10LO 0x1.e68dc57f2496p-29

static double rt_bits(uint64_t u) { double d; memcpy(&d, &u, 8); return d; }

/* d·2^k */
static double rt_scale(double d, int k) {
  while (k > 1000) { d *= 0x1p1000; k -= 1000; }
  while (k < -1000) { d *= 0x1p-1000; k += 1000; }
  return d * rt_bits((uint64_t)(k + 1023) << 52);
}

static int64_t rt_round(double v) { return (int64_t)(v < 0 ? v - 0.5 : v + 0.5); }

/* e^r for |r| <= 0.36 */
static double rt_expr(double r) {
  double q = 1;
  for (int k = 16; k >= 1; k--) q = 1 + q * r / k;
  return q;
}

static double rt_exp(double t) {
  if (t > 710) return __builtin_inf();
  if (t < -750) return 0;
  int64_t k = rt_round(t * RT_INVLN2);
  double r = t - (double)k * RT_LN2HI - (double)k * RT_LN2LO;
  return rt_scale(rt_expr(r), (int)k);
}

/* e^t - 1, relatively accurate near 0 */
static double rt_expm1(double t) {
  if (t > -0.36 && t < 0.36) {
    double q = 1;
    for (int k = 20; k >= 2; k--) q = 1 + q * t / k;
    return t * q;
  }
  return rt_exp(t) - 1;
}

/* 2^x and 10^x for a binary32 x */
static double rt_exp2(float x) {
  if (x >= 129) return __builtin_inf();
  if (x <= -200) return 0;
  int64_t n = rt_round(x);
  return rt_scale(rt_expr(((double)x - (double)n) * RT_LN2), (int)n);
}
static double rt_exp10(float x) {
  if (x >= 39) return __builtin_inf();
  if (x <= -61) return 0;
  double h = (double)x * RT_L2_10HI; /* exact */
  int64_t n = rt_round(h);
  return rt_scale(rt_expr(((h - (double)n) + (double)x * RT_L2_10LO) * RT_LN2), (int)n);
}

/* 2 atanh s = log((1 + s)/(1 - s)) for |s| <= 0.18 */
static double rt_atanh2(double s) {
  double s2 = s * s, p = 1.0 / 31;
  for (int k = 14; k >= 0; k--) p = 1.0 / (2 * k + 1) + s2 * p;
  return 2 * s * p;
}

/* x = 2^e·m, log m, for a positive normal x */
static double rt_logparts(double x, int *e) {
  uint64_t u;
  memcpy(&u, &x, 8);
  int ex = (int)(u >> 52) - 1023;
  double m = rt_bits((u & 0xfffffffffffffu) | 0x3ff0000000000000u);
  if (m > 0x1.6a09e667f3bcdp0) { m /= 2; ex++; }
  *e = ex;
  return rt_atanh2((m - 1) / (m + 1));
}

static double rt_log(double x) {
  if (x == 0) return -__builtin_inf();
  int e;
  double lm = rt_logparts(x, &e);
  return e * RT_LN2HI + (e * RT_LN2LO + lm);
}

/* log(1 + u), u > -1 */
static double rt_log1p(double u) {
  if (u > -0.25 && u < 0.25) return rt_atanh2(u / (2 + u));
  return rt_log(1 + u);
}

/* atan t, |t| <= 0.42 */
static double rt_atans(double t) {
  double t2 = t * t, p = 0;
  for (int k = 24; k >= 0; k--) p = ((k & 1) ? -1.0 : 1.0) / (2 * k + 1) + t2 * p;
  return t * p;
}

/* atan x, x >= 0 (+inf included) */
static double rt_atan(double x) {
  int big = x > 1;
  if (big) x = 1 / x;
  double a = x > 0.4142 ? RT_PIO4 + rt_atans((x - 1) / (x + 1)) : rt_atans(x);
  return big ? RT_PIO2 - a : a;
}

/* sinh x by its Taylor series, 0 <= x < 1 */
static double rt_sinhs(double x) {
  double x2 = x * x, p = 1;
  for (int k = 12; k >= 1; k--) p = 1 + p * x2 / ((2 * k) * (2 * k + 1));
  return x * p;
}

/* sin(pi r), cos(pi r) for 0 <= r < 2, exact r */
static double rt_sinpi(double r) {
  double sg = 1;
  if (r >= 1) { r -= 1; sg = -1; }
  double v = r <= 0.25 ? reftab_sin_poly(RT_PI * r)
           : r <= 0.75 ? reftab_cos_poly(RT_PI * (0.5 - r)) : reftab_sin_poly(RT_PI * (1 - r));
  return sg * v;
}
static double rt_cospi(double r) {
  double sg = 1;
  if (r >= 1) { r -= 1; sg = -1; }
  double v = r <= 0.25 ? reftab_cos_poly(RT_PI * r)
           : r <= 0.75 ? reftab_sin_poly(RT_PI * (0.5 - r)) : -reftab_cos_poly(RT_PI * (1 - r));
  return sg * v;
}

/* |x| mod 2, exactly, for finite x */
static double rt_mod2(float x) {
  uint32_t u = reftab_u(x) & 0x7fffffffu;
  int ex = (int)(u >> 23);
  uint64_t m = ex ? (u & 0x7fffffu) | 0x800000u : u;
  int E = (ex ? ex : 1) - 150; /* |x| = m·2^E */
  if (E >= 1) return 0;
  if (1 - E >= 63) return (double)reftab_f(u);
  uint64_t r = m & (((uint64_t)1 << (1 - E)) - 1);
  return rt_scale((double)r, E);
}

/* ---- the approximations: of |x| for the odd and even functions ---- */

static float reftab_approx_sinf(float a) { return (float)reftab_sin_shift(a, 0); }
static float reftab_approx_cosf(float a) { return (float)reftab_sin_shift(a, 1); }
static float reftab_approx_tanf(float a) {
  return (float)(reftab_sin_shift(a, 0) / reftab_sin_shift(a, 1));
}
static float reftab_approx_expf(float x) { return (float)rt_exp(x); }
static float reftab_approx_exp2f(float x) { return (float)rt_exp2(x); }
static float reftab_approx_logf(float x) { return (float)rt_log(x); }
static float reftab_approx_log2f(float x) {
  if (x == 0) return -__builtin_inff();
  int e;
  double lm = rt_logparts(x, &e);
  return (float)(e + lm / RT_LN2);
}
static float reftab_approx_atanf(float a) { return (float)rt_atan(a); }
static float reftab_approx_asinf(float a) {
  if (a == 1) return (float)RT_PIO2;
  return (float)rt_atan(a / sqrt((1 - (double)a) * (1 + (double)a)));
}
static float reftab_approx_atanpif(float a) { return (float)(rt_atan(a) / RT_PI); }
static float reftab_approx_asinpif(float a) {
  return (float)(rt_atan(a / sqrt((1 - (double)a) * (1 + (double)a))) / RT_PI);
}
static float reftab_approx_acospif(float x) {
  return (float)(2 * rt_atan(sqrt((1 - (double)x) / (1 + (double)x))) / RT_PI);
}
static float reftab_approx_acosf(float x) {
  if (x == -1) return (float)RT_PI;
  return (float)(2 * rt_atan(sqrt((1 - (double)x) / (1 + (double)x))));
}
static float reftab_approx_sinhf(float a) {
  if (a < 1) return (float)rt_sinhs(a);
  double e = rt_exp(a);
  return (float)((e - 1 / e) / 2);
}
static float reftab_approx_coshf(float a) {
  double e = rt_exp(a);
  return (float)((e + 1 / e) / 2);
}
static float reftab_approx_tanhf(float a) {
  if (a < 0.55f) {
    double e = rt_exp(a);
    return (float)(rt_sinhs(a) / ((e + 1 / e) / 2));
  }
  return (float)(1 - 2 / (rt_exp(2 * (double)a) + 1));
}
static float reftab_approx_asinhf(float a) {
  double x = a;
  return (float)rt_log1p(x + x * x / (1 + sqrt(1 + x * x)));
}
static float reftab_approx_acoshf(float x) {
  double u = (double)x - 1;
  return (float)rt_log1p(u + sqrt(u * (u + 2)));
}
static float reftab_approx_atanhf(float a) {
  double x = a;
  return (float)(rt_log1p(2 * x / (1 - x)) / 2);
}
static float reftab_approx_sinpif(float a) { return (float)rt_sinpi(rt_mod2(a)); }
static float reftab_approx_cospif(float a) { return (float)rt_cospi(rt_mod2(a)); }
static float reftab_approx_tanpif(float a) {
  double r = rt_mod2(a), s = rt_sinpi(r), c = rt_cospi(r);
  if (c == 0) return s > 0 ? __builtin_inff() : -__builtin_inff(); /* tanpi(n + 1/2), IEEE 754 */
  return (float)(s / c);
}

static float reftab_approx_exp10f(float x) { return (float)rt_exp10(x); }
static float reftab_approx_expm1f(float x) { return (float)rt_expm1(x); }
static float reftab_approx_exp2m1f(float x) {
  return (float)(fabsf(x) < 0.5f ? rt_expm1((double)x * RT_LN2) : rt_exp2(x) - 1);
}
static float reftab_approx_exp10m1f(float x) {
  return (float)(fabsf(x) < 0.15f ? rt_expm1((double)x * RT_LN10) : rt_exp10(x) - 1);
}
static float reftab_approx_log10f(float x) { return (float)(rt_log(x) / RT_LN10); }
static float reftab_approx_log1pf(float x) { return (float)rt_log1p(x); }
static float reftab_approx_log2p1f(float x) { return (float)(rt_log1p(x) / RT_LN2); }
static float reftab_approx_log10p1f(float x) { return (float)(rt_log1p(x) / RT_LN10); }
/* erf a = 2/sqrt(pi)·e^(-a²)·sum 2^n a^(2n+1)/(1·3·…·(2n+1)), a sum of positive terms; 1 from 4 on */
static float reftab_approx_erff(float a) {
  double x = a, x2 = x * x, t = x, s = x;
  if (a >= 4) return 1;
  for (int n = 1; t > s * 0x1p-60; n++) {
    t *= 2 * x2 / (2 * n + 1);
    s += t;
  }
  return (float)(1.1283791670955126 * rt_exp(-x2) * s);
}
/* cbrt a, a >= 0: Newton's iteration y - (y³ - a)/(3y²) from an estimate within 4% (a third of the
 * word, rebiased), to within a few 2^-53 */
static float reftab_approx_cbrtf(float a) {
  double x = a, y;
  uint64_t u;
  if (a == 0) return a;
  memcpy(&u, &x, 8);
  u = u / 3 + 0x2a9f7893782da1ceu;
  memcpy(&y, &u, 8);
  for (int k = 0; k < 6; k++) y -= (y * y * y - x) / (3 * y * y);
  return (float)y;
}

/* Whether a binary32 x is an integer. */
static int rt_isint(float x) { return fabsf(x) >= 0x1p23f || (float)(int32_t)x == x; }

/* ln Gamma(z) for z >= 16 by Stirling's series (error term below 10^-18) */
static double rt_stirling(double z) {
  double w = 1 / (z * z), p = -3617.0 / 122400;
  p = p * w + 1.0 / 156;
  p = p * w - 691.0 / 360360;
  p = p * w + 1.0 / 1188;
  p = p * w - 1.0 / 1680;
  p = p * w + 1.0 / 1260;
  p = p * w - 1.0 / 360;
  p = p * w + 1.0 / 12;
  return (z - 0.5) * rt_log(z) - z + 0.9189385332046727 + p / z;
}

/* ln Gamma(x) for x > 0, by Stirling's series at x + n >= 16 and the product x(x+1)...(x+n-1) */
static double rt_lgamma_pos(double x) {
  double z = x, p = 1;
  while (z < 16) { p *= z; z += 1; }
  return rt_stirling(z) - rt_log(p);
}

/* Gamma(x) for x > 0 (inf from 172 on) */
static double rt_gamma(double x) {
  double z = x, p = 1;
  while (z < 16) { p *= z; z += 1; }
  return rt_exp(rt_stirling(z)) / p;
}

/* erfc a: 1 - erf for |a| < 1 (the series of erff), else the continued fraction
 * e^(-a²)/sqrt(pi) / (a + (1/2)/(a + 1/(a + (3/2)/(a + ...)))), cut after enough terms; 2 - erfc|a|
 * for a < 0.  a² is exact in binary64. */
static float reftab_approx_erfcf(float a) {
  double x = fabsf(a), x2 = x * x, c;
  if (x < 1) {
    double t = x, s = x;
    for (int n = 1; t > s * 0x1p-60; n++) {
      t *= 2 * x2 / (2 * n + 1);
      s += t;
    }
    c = 1 - 1.1283791670955126 * rt_exp(-x2) * s;
  } else {
    int n = x < 1.5 ? 1000 : x < 3 ? 300 : x < 6 ? 100 : 40;
    double t = x;
    for (int k = n; k >= 1; k--) t = x + (0.5 * k) / t;
    c = rt_exp(-x2) / (1.7724538509055159 * t);
  }
  return (float)(a < 0 ? 2 - c : c);
}
/* 1/sqrt x for x >= 0 */
static float reftab_approx_rsqrtf(float x) { return (float)(1.0 / sqrt((double)x)); }
/* Gamma(x): the poles (+inf at 0 as in the table; NaN at the negative integers, stored as +inf and
 * not in the table), x >= 36 is +inf, and Gamma(x) = -pi / (sin(pi|x|) Gamma(1 + |x|)) for x < 0,
 * which is 0 from -60 on */
static float reftab_approx_tgammaf(float x) {
  if (x == 0) return 1.0f / x;
  if (x < 0 && rt_isint(x)) return __builtin_inff();
  if (x > 0) return x >= 36 ? __builtin_inff() : (float)rt_gamma(x);
  double a = -(double)x;
  if (a >= 60) return 0;
  return (float)(-RT_PI / (rt_sinpi(rt_mod2(x)) * rt_gamma(1 + a)));
}
/* ln|Gamma(x)|; +inf at the non-positive integers */
static float reftab_approx_lgammaf(float x) {
  if (x <= 0 && rt_isint(x)) return __builtin_inff();
  if (x == 1 || x == 2) return 0;
  if (x > 0) return (float)rt_lgamma_pos(x);
  return (float)(rt_log(RT_PI / fabs(rt_sinpi(rt_mod2(x)))) - rt_lgamma_pos(1 - (double)x));
}

/* ---- the functions ---- */

typedef struct {
  const char *func;
  int sym, nseg;
  uint32_t lo[4], n[4];
  float (*approx)(float);
  int exact_k; /* f(x) is exact where x·2^k is an integer (|x| here); -1: no rule;
                  RT_POLES: where x is a non-positive integer (a pole, ±inf stored); RT_POLES_NAN:
                  the same, but the negative integers are NaN: reftab_get says they are not in the
                  table */
  int zsign;   /* a zero f(x) has the sign of x (f(-0) = -0, and the negative x whose f(x) rounds
                  to zero): the table stores +0, reftab_get gives the sign back; 2: the sign of
                  Gamma(x), negative where floor(|x|) is even (x < 0) */
} reftab_spec;
#define RT_POLES 1000
#define RT_POLES_NAN 1001

#define RT_FULL {0}, {0x7f800000u}
#define RT_ALL {0, 0x80000000u}, {0x7f800000u, 0x7f800000u} /* every finite word */
#define RT_P1 {0, 0x80000000u}, {0x7f800000u, 0x3f800001u} /* x >= -1 */
static const reftab_spec reftab_specs[] = {
    {"sinf", REFTAB_ODD, 1, RT_FULL, reftab_approx_sinf, -1, 0},
    {"cosf", REFTAB_EVEN, 1, RT_FULL, reftab_approx_cosf, -1, 0},
    {"tanf", REFTAB_ODD, 1, RT_FULL, reftab_approx_tanf, -1, 0},
    {"expf", REFTAB_NONE, 2, {0, 0x80000000u}, {0x7f800000u, 0x7f800000u}, reftab_approx_expf, -1, 0},
    {"exp2f", REFTAB_NONE, 2, {0, 0x80000000u}, {0x7f800000u, 0x7f800000u}, reftab_approx_exp2f, -1, 0},
    {"logf", REFTAB_NONE, 1, RT_FULL, reftab_approx_logf, -1, 0},
    {"log2f", REFTAB_NONE, 1, RT_FULL, reftab_approx_log2f, -1, 0},
    {"atanf", REFTAB_ODD, 1, RT_FULL, reftab_approx_atanf, -1, 0},
    {"asinf", REFTAB_ODD, 1, {0}, {0x3f800001u}, reftab_approx_asinf, -1, 0},
    {"acosf", REFTAB_NONE, 2, {0, 0x80000000u}, {0x3f800001u, 0x3f800001u}, reftab_approx_acosf, -1, 0},
    {"sinhf", REFTAB_ODD, 1, RT_FULL, reftab_approx_sinhf, -1, 0},
    {"coshf", REFTAB_EVEN, 1, RT_FULL, reftab_approx_coshf, -1, 0},
    {"tanhf", REFTAB_ODD, 1, RT_FULL, reftab_approx_tanhf, -1, 0},
    {"asinhf", REFTAB_ODD, 1, RT_FULL, reftab_approx_asinhf, -1, 0},
    {"acoshf", REFTAB_NONE, 1, {0x3f800000u}, {0x7f800000u - 0x3f800000u}, reftab_approx_acoshf, -1, 0},
    {"atanhf", REFTAB_ODD, 1, {0}, {0x3f800000u}, reftab_approx_atanhf, -1, 0},
    {"sinpif", REFTAB_ODD, 1, RT_FULL, reftab_approx_sinpif, 1, 0},
    {"cospif", REFTAB_EVEN, 1, RT_FULL, reftab_approx_cospif, 1, 0},
    {"tanpif", REFTAB_ODD, 1, RT_FULL, reftab_approx_tanpif, 2, 0},
    {"exp10f", REFTAB_NONE, 2, RT_ALL, reftab_approx_exp10f, -1, 0},
    {"expm1f", REFTAB_NONE, 2, RT_ALL, reftab_approx_expm1f, -1, 1},
    {"exp2m1f", REFTAB_NONE, 2, RT_ALL, reftab_approx_exp2m1f, -1, 1},
    {"exp10m1f", REFTAB_NONE, 2, RT_ALL, reftab_approx_exp10m1f, -1, 1},
    {"log10f", REFTAB_NONE, 1, RT_FULL, reftab_approx_log10f, -1, 0},
    {"log1pf", REFTAB_NONE, 2, RT_P1, reftab_approx_log1pf, -1, 1},
    {"log2p1f", REFTAB_NONE, 2, RT_P1, reftab_approx_log2p1f, -1, 1},
    {"log10p1f", REFTAB_NONE, 2, RT_P1, reftab_approx_log10p1f, -1, 1},
    {"atanpif", REFTAB_ODD, 1, RT_FULL, reftab_approx_atanpif, -1, 0},
    {"asinpif", REFTAB_ODD, 1, {0}, {0x3f800001u}, reftab_approx_asinpif, -1, 0},
    {"acospif", REFTAB_NONE, 2, {0, 0x80000000u}, {0x3f800001u, 0x3f800001u}, reftab_approx_acospif, -1, 0},
    {"erff", REFTAB_ODD, 1, RT_FULL, reftab_approx_erff, -1, 0},
    {"cbrtf", REFTAB_ODD, 1, RT_FULL, reftab_approx_cbrtf, -1, 0},
    {"erfcf", REFTAB_NONE, 2, RT_ALL, reftab_approx_erfcf, -1, 0},
    {"rsqrtf", REFTAB_NONE, 1, RT_FULL, reftab_approx_rsqrtf, -1, 0},
    {"tgammaf", REFTAB_NONE, 2, {0, 0x80000000u}, {0x42100000u, 0x42400000u}, reftab_approx_tgammaf, RT_POLES_NAN, 2},
    {"lgammaf", REFTAB_NONE, 2, RT_ALL, reftab_approx_lgammaf, RT_POLES, 0},
};
#undef RT_FULL
#undef RT_ALL
#undef RT_P1

static const reftab_spec *reftab_find(const char *func) {
  for (size_t k = 0; k < sizeof reftab_specs / sizeof *reftab_specs; k++)
    if (!strcmp(reftab_specs[k].func, func)) return &reftab_specs[k];
  return NULL;
}

/* The index of word a among the words of the segments, or -1. */
static int64_t reftab_index(const reftab_hdr *h, uint32_t a) {
  uint64_t base = 0;
  for (uint32_t k = 0; k < h->nseg; k++) {
    if (a - h->seg_lo[k] < h->seg_n[k]) return (int64_t)(base + (a - h->seg_lo[k]));
    base += h->seg_n[k];
  }
  return -1;
}

static uint64_t reftab_words(const reftab_hdr *h) {
  uint64_t n = 0;
  for (uint32_t k = 0; k < h->nseg; k++) n += h->seg_n[k];
  return n;
}

/* Whether a·2^k is an integer, for a finite a >= 0. */
static int reftab_int_scaled(float a, int k) {
  uint32_t u = reftab_u(a);
  if (u == 0) return 1;
  int ex = (int)(u >> 23);
  uint32_t m = ex ? (u & 0x7fffffu) | 0x800000u : u;
  int E = (ex ? ex : 1) - 150; /* a = m·2^E */
  return __builtin_ctz(m) + E + k >= 0;
}

/* Whether the rule of the function says f(x) is exact, for the word a of the table. */
static int reftab_exact(const reftab_spec *sp, uint32_t a) {
  if (sp->exact_k >= RT_POLES) return a == 0 || ((a >> 31) && reftab_int_scaled(reftab_f(a & 0x7fffffffu), 0));
  return sp->exact_k >= 0 && reftab_int_scaled(reftab_f(a & 0x7fffffffu), sp->exact_k);
}

/* Whether a zero f(x) is -0 for the word x of a function marked zsign. */
static int reftab_zneg(const reftab_spec *sp, float x) {
  if (sp->zsign == 2) return x < 0 && fabsf(x) < 0x1p23f && !((int64_t)fabsf(x) & 1);
  return sp->zsign && signbit(x);
}

/* ---- reading ---- */

typedef struct {
  reftab_hdr h;
  reftab_exc *exc;
  uint8_t *pk;
  const reftab_spec *spec;
} reftab;

/* The file at path in memory (NULL if it cannot be opened), its size in *n. */
static inline uint8_t *reftab_slurp(const char *path, size_t *n) {
  FILE *f = fopen(path, "rb");
  if (!f) return NULL;
  uint8_t *b = NULL;
  long len = fseek(f, 0, SEEK_END) == 0 ? ftell(f) : -1;
  if (len >= 0 && fseek(f, 0, SEEK_SET) == 0 && (b = malloc((size_t)len + 1)) &&
      fread(b, 1, (size_t)len, f) == (size_t)len) {
    fclose(f);
    *n = (size_t)len;
    return b;
  }
  fprintf(stderr, "reftab: cannot read %s\n", path);
  exit(2);
}

static inline void reftab_check_hdr(const reftab *t, const char *path, const char *func) {
  if (memcmp(t->h.magic, "MATHRIRT", 8) || t->h.version != REFTAB_VERSION ||
      t->h.approx_version != REFTAB_APPROX_VERSION || strcmp(t->h.func, func) || t->h.nseg > 4 ||
      t->h.sym != (uint32_t)t->spec->sym) {
    fprintf(stderr, "reftab: %s is not a version-%d/%d table of %s\n", path, REFTAB_VERSION,
            REFTAB_APPROX_VERSION, func);
    exit(2);
  }
}

static inline void reftab_check_hash(const reftab *t, const char *path, uint64_t np) {
  uint64_t h = reftab_fnv(REFTAB_FNV0, t->exc, sizeof *t->exc * t->h.nexc);
  if (reftab_fnv(h, t->pk, np) != t->h.hash) {
    fprintf(stderr, "reftab: %s: hash mismatch\n", path);
    exit(2);
  }
}

/* Load the table of FUNC from DIR/FUNC.rt.xz (the release file, decoded in memory), or else from
   DIR/FUNC.rt (DIR: $MATHRI_REFTAB); exits on any failure. */
static inline void reftab_load(reftab *t, const char *func) {
  reftab_init();
  const char *dir = getenv("MATHRI_REFTAB");
  if (!dir) { fprintf(stderr, "reftab: set MATHRI_REFTAB to the directory of the tables\n"); exit(2); }
  char path[4096];
  t->spec = reftab_find(func);
  snprintf(path, sizeof path, "%s/%s.rt.xz", dir, func);
  size_t xn;
  uint8_t *xz = t->spec ? reftab_slurp(path, &xn) : NULL;
  if (xz) {
    uint64_t total;
    const char *e = xzdec_size(xz, xn, &total);
    uint8_t *buf = NULL;
    if (!e && total >= sizeof t->h && total < ((uint64_t)1 << 36)) {
      buf = malloc((size_t)total);
      e = buf ? xzdec_decode(xz, xn, buf, (size_t)total) : "out of memory";
    } else if (!e) e = "too small or too large for a table";
    if (e) { fprintf(stderr, "reftab: %s: %s\n", path, e); exit(2); }
    free(xz);
    memcpy(&t->h, buf, sizeof t->h);
    reftab_check_hdr(t, path, func);
    uint64_t np = (reftab_words(&t->h) + 7) / 8;
    if (total != sizeof t->h + (uint64_t)sizeof *t->exc * t->h.nexc + np) {
      fprintf(stderr, "reftab: %s: wrong size\n", path);
      exit(2);
    }
    t->exc = (reftab_exc *)(buf + sizeof t->h);
    t->pk = buf + sizeof t->h + sizeof *t->exc * t->h.nexc;
    reftab_check_hash(t, path, np);
    return;
  }
  snprintf(path, sizeof path, "%s/%s.rt", dir, func);
  FILE *f = fopen(path, "rb");
  if (!t->spec || !f) { fprintf(stderr, "reftab: no table %s(.xz)\n", path); exit(2); }
  if (fread(&t->h, sizeof t->h, 1, f) != 1) memset(&t->h, 0, sizeof t->h);
  reftab_check_hdr(t, path, func);
  uint64_t np = (reftab_words(&t->h) + 7) / 8;
  t->exc = malloc(sizeof *t->exc * (t->h.nexc + 1));
  t->pk = malloc(np);
  if (!t->exc || !t->pk || fread(t->exc, sizeof *t->exc, t->h.nexc, f) != t->h.nexc ||
      fread(t->pk, 1, np, f) != np) {
    fprintf(stderr, "reftab: %s: short read\n", path);
    exit(2);
  }
  fclose(f);
  reftab_check_hash(t, path, np);
}

/* The first exception at or after word a.  *cur is a position to try first (that of the previous word, when
   the words ascend), 0 if there is none. */
static inline uint32_t reftab_seek(const reftab *t, uint32_t a, uint32_t cur) {
  if (cur && cur <= t->h.nexc && t->exc[cur - 1].w < a)
    for (int k = 0; k < 8; k++, cur++)
      if (cur == t->h.nexc || t->exc[cur].w >= a) return cur;
  uint32_t lo = 0, hi = t->h.nexc;
  while (lo < hi) {
    uint32_t mid = (lo + hi) / 2;
    if (t->exc[mid].w < a) lo = mid + 1; else hi = mid;
  }
  return lo;
}

/* The entry c of word a, at index i; *cur as for reftab_seek, which it moves. */
static inline int reftab_c(const reftab *t, uint32_t a, uint64_t i, uint32_t *cur) {
  uint32_t lo = *cur = reftab_seek(t, a, *cur);
  if (lo < t->h.nexc && t->exc[lo].w == a) return t->exc[lo].c;
  if (reftab_exact(t->spec, a)) return 0;
  return (t->pk[i / 8] >> (i % 8)) & 1 ? 1 : -1;
}

/* RN(f(x)) and the side s of f(x) against it (+1: f(x) above RN). Returns 0 if x is not in the
   table.  *cur: 0, or what the call for the previous word left there. */
static inline int reftab_next(const reftab *t, float x, float *rn, int *side, uint32_t *cur) {
  uint32_t u = reftab_u(x), a = t->h.sym ? (u & 0x7fffffffu) : u;
  int64_t i = reftab_index(&t->h, a);
  if (i < 0) return 0;
  if (t->spec->exact_k == RT_POLES_NAN && (u >> 31) && u != 0x80000000u &&
      reftab_int_scaled(reftab_f(a & 0x7fffffffu), 0))
    return 0;
  int c = reftab_c(t, a, (uint64_t)i, cur);
  int s = ((c % 3) + 3) % 3; /* 0, 1, 2 */
  if (s == 2) s = -1;
  int d = (c - s) / 3;
  float r = reftab_of_ord(reftab_ord(t->spec->approx(reftab_f(a))) + d);
  if (t->h.sym == REFTAB_ODD && (u >> 31)) { r = -r; s = -s; }
  if (r == 0 && reftab_zneg(t->spec, reftab_f(a))) r = -r;
  *rn = r;
  *side = s;
  return 1;
}
static inline int reftab_get(const reftab *t, float x, float *rn, int *side) {
  uint32_t cur = 0;
  return reftab_next(t, x, rn, side, &cur);
}

/* RD and RU of f(x): with s = 0 both RN; a zero below a positive value is +0, above a negative one
   -0. */
static inline void reftab_dir(float rn, int side, float *rd, float *ru) {
  if (side == 0) { *rd = *ru = rn; return; }
  float o = reftab_of_ord(reftab_ord(rn) + side);
  *rd = side > 0 ? rn : o;
  *ru = side > 0 ? o : rn;
  if (*rd == 0) *rd = 0.0f;
  if (*ru == 0) *ru = -0.0f;
}

/* Whether y is within 2^p ulp of f(x) (Flocq's ulp: the grid spacing at f(x), 2^-149 below the
   normal range): 1 surely, -1 surely not, 0 if RN and the side do not tell.  *err: an upper bound
   of the error in ulp. */
static inline int reftab_within(float rn, int side, float y, int p, double *err) {
  if (isinf(rn)) { *err = y == rn ? 0 : INFINITY; return y == rn ? 1 : 0; }
  if (!isfinite(y)) { *err = INFINITY; return -1; }
  double ar = fabs((double)rn), u;
  if (ar < 0x1p-126) u = 0x1p-149;
  else {
    int e;
    frexp(ar, &e);
    u = ldexp(1.0, e - 24);
    if ((reftab_u(rn) & 0x7fffffu) == 0 && ar > 0x1p-126 && side != 0 && (side > 0) != (rn > 0))
      u /= 2; /* f(x) lies below the power of two |RN|, in the binade below */
  }
  double half = side ? fabs((double)reftab_of_ord(reftab_ord(rn) + side) - (double)rn) / 2 : 0;
  double D = fabs((double)y - (double)rn), B = ldexp(u, p), hi;
  int ok, bad;
  /* |f(x) - RN| lies in (0, half] (0 if side = 0) */
  if (side == 0) { hi = D; ok = D <= B; bad = !ok; }
  else if (D == 0) { hi = half; ok = half <= B; bad = 0; }
  else if (((double)y > (double)rn) == (side > 0)) { hi = D; ok = D <= B; bad = D - half > B; }
  else { hi = D + half; ok = hi <= B; bad = D >= B; }
  *err = hi / u;
  return ok ? 1 : bad ? -1 : 0;
}

#endif
