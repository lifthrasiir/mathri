/* compoundnf_cr (FN) in every rounding mode around (1 + x)^n = 2^128 for |x| < 2^-29 and odd n,
 * where a directed mode rounding toward zero returns the largest finite value and must raise
 * overflow only when (1 + x)^n reaches 2^128 (MathriEmit.dirOverflow).
 *
 * There the C decides n·ln(1 + x) ≥ 128 ln 2 as |n|·m ≥ Θ(x), with |x| = m 2^-k (m < 2^24) and
 * Θ(x) = 128 ln 2 · 2^k · x/ln(1 + x) = 128 ln 2 · 2^k (1 + x/2 - x^2/12 + x^3/24 - ...). It
 * computes floor(Θ) from the bits of 128 ln 2 and the series, within 2^-48 of Θ; that is exact
 * when Θ is farther than 2^-48 from every integer. This program:
 *   1. computes the distance of Θ(x) to the nearest integer for every binary32 x with
 *      2^-60 ≤ |x| < 2^-29 (both signs; below 2^-60 no n reaches 2^128), in 64-bit fixed point
 *      (within 2^-58), and fails unless the least is above 2^-40;
 *   2. confirms the closest ones, and a sample, against MPFR at 320 bits (x/log1p(x)), within
 *      2^-52 (the distances are printed as doubles);
 *   3. runs FN on the odd n around 128/log2(1 + x) for the closest x and for random x, in the
 *      four modes, against MPFR's pow on 1 + x (exact): the value bit for bit and the overflow
 *      flag exactly; and a few pairs with |x| ≥ 2^-29 and |n| ≥ 2^53 (overflow when past the
 *      largest finite value at all).
 *
 * Build: -DFN=name -frounding-math, MPFR, a host with 128-bit integers (tools/checklib.py, check2).
 * Usage: compoundn_window
 */
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MPFR_USE_INTMAX_T 1
#include <mpfr.h>

#include "mathri.h"

#ifndef FN
#error "build with -DFN=<function name>"
#endif
#define STR2(x) #x
#define STR(x) STR2(x)

typedef unsigned __int128 u128;
float FN(float, int64_t);

/* 128 ln 2 = 88 + F/2^128 */
static const u128 F = ((u128)0xb90bfbe8e7bcd5e4u << 64) | 0xf1d9cc01f97b57a0u;
/* floor(128 ln 2 · 2^147) = [0x2c5c85f:C1:C0] */
static const uint64_t C1 = 0xdf473de6af278eceu, C0 = 0x600fcbdabd03cd0cu;

/* frac(Θ(x)) · 2^64 for |x| = m 2^-k (53 ≤ k ≤ 83), s the sign of x */
static uint64_t theta_frac(uint64_t m, int k, int s) {
  int j = 83 - k;
  uint64_t f0 = (C0 >> j) | (j ? C1 << (64 - j) : 0); /* frac(128 ln 2 · 2^k) */
  /* 128 ln 2 · m/2, in units of 2^-64 (mod 2^64 integer part): (88 m + F m/2^128) / 2 */
  u128 t1 = (u128)(88 * m) << 63;
  t1 += (F >> 32) * m >> 33;
  /* 128 ln 2 · m · |x|^i, in units of 2^-64 */
  u128 c64m = ((u128)88 << 64 | (uint64_t)(F >> 64)) * m; /* < 2^95 */
  u128 y1 = (c64m * m) >> k, y2 = (y1 * m) >> k, y3 = (y2 * m) >> k;
  uint64_t t2 = (uint64_t)(y1 >> 2) / 3, t3 = (uint64_t)y2 / 24, t4 = (uint64_t)y3 * 19 / 720;
  return f0 + (s > 0 ? (uint64_t)t1 : -(uint64_t)t1) - t2 + (s > 0 ? t3 : -t3) - t4;
}

static double dist(uint64_t fr) { return ldexp((double)(fr < (1ull << 63) ? fr : -fr), -64); }

/* Θ(x) mod 1 to 320 bits with MPFR, as a distance to the nearest integer */
static double theta_mpfr(float x) {
  mpfr_t a, l, t;
  mpfr_inits2(320, a, l, t, (mpfr_ptr)0);
  mpfr_set_flt(a, x, MPFR_RNDN);
  mpfr_log1p(l, a, MPFR_RNDN);
  mpfr_div(t, a, l, MPFR_RNDN);
  mpfr_const_log2(l, MPFR_RNDN);
  mpfr_mul(t, t, l, MPFR_RNDN);
  int e;
  frexpf(fabsf(x), &e);
  mpfr_mul_2si(t, t, 7 + (24 - e), MPFR_RNDN); /* 2^k = 2^(24 - e) for m = |x| 2^k in [2^23, 2^24) */
  mpfr_rint(l, t, MPFR_RNDN);
  mpfr_sub(t, t, l, MPFR_RNDN);
  double d = fabs(mpfr_get_d(t, MPFR_RNDN));
  mpfr_clears(a, l, t, (mpfr_ptr)0);
  return d;
}

static const int modes[4] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const mpfr_rnd_t rnds[4] = {MPFR_RNDN, MPFR_RNDD, MPFR_RNDU, MPFR_RNDZ};
static const char *mode_name[4] = {"RN", "RD", "RU", "RZ"};
static mpfr_exp_t emin0, emax0;
static long ncase, nwindow, nbad;

/* FN(x, n) in the four modes against MPFR: the value, and overflow exactly */
static void one(float x, int64_t n) {
  mpfr_t a, v, h, mx;
  mpfr_inits2(320, a, h, (mpfr_ptr)0);
  mpfr_inits2(24, v, mx, (mpfr_ptr)0);
  mpfr_set_flt(a, x, MPFR_RNDN);
  mpfr_add_ui(a, a, 1, MPFR_RNDN); /* exact */
  mpfr_set_flt(mx, FLT_MAX, MPFR_RNDN);
  mpfr_pow_sj(h, a, (intmax_t)n, MPFR_RNDN);
  nwindow += mpfr_cmp(h, mx) > 0 && mpfr_cmp_ui_2exp(h, 1, 128) < 0;
  ncase++;
  for (int i = 0; i < 4; i++) {
    mpfr_pow_sj(v, a, (intmax_t)n, rnds[i]); /* 24 bits, unbounded exponent */
    int of = mpfr_inf_p(v) || mpfr_cmp(v, mx) > 0;
    mpfr_set_emin(-148);
    mpfr_set_emax(128);
    int t = mpfr_pow_sj(v, a, (intmax_t)n, rnds[i]);
    t = mpfr_check_range(v, t, rnds[i]);
    mpfr_subnormalize(v, t, rnds[i]);
    float want = mpfr_get_flt(v, rnds[i]);
    mpfr_set_emin(emin0);
    mpfr_set_emax(emax0);
    fesetround(modes[i]);
    feclearexcept(FE_ALL_EXCEPT);
    volatile float xv = x;
    float y = FN(xv, n);
    int fl = fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW);
    fesetround(FE_TONEAREST);
    int bad = memcmp(&y, &want, sizeof y) != 0 || (fl & (FE_INVALID | FE_DIVBYZERO)) ||
              !(fl & FE_OVERFLOW) != !of;
    if (bad && nbad++ < 10)
      printf("  %s(%a, %lld) in %s: %a (want %a), overflow %s (want %s)\n", STR(FN), (double)x,
             (long long)n, mode_name[i], (double)y, (double)want,
             fl & FE_OVERFLOW ? "raised" : "not raised", of ? "raised" : "not");
  }
  mpfr_clears(a, h, v, mx, (mpfr_ptr)0);
}

/* FN on the odd n around 128/log2(1 + x), where |n| < 2^63 */
static void around(float x) {
  mpfr_t l, q;
  mpfr_inits2(320, l, q, (mpfr_ptr)0);
  mpfr_set_flt(l, x, MPFR_RNDN);
  mpfr_log1p(l, l, MPFR_RNDN);
  mpfr_const_log2(q, MPFR_RNDN);
  mpfr_mul_ui(q, q, 128, MPFR_RNDN);
  mpfr_div(q, q, l, MPFR_RNDN);
  if (mpfr_cmpabs_ui(q, 1) > 0 && mpfr_get_exp(q) < 63) {
    __int128 c = mpfr_get_sj(q, MPFR_RNDD);
    for (int d = -2; d <= 3; d++)
      if (((c + d) & 1) && c + d > INT64_MIN && c + d <= INT64_MAX) one(x, (int64_t)(c + d));
  }
  mpfr_clears(l, q, (mpfr_ptr)0);
}

#define K 16
int main(void) {
  emin0 = mpfr_get_emin();
  emax0 = mpfr_get_emax();
  /* 1. every x: the K closest Θ to an integer */
  float best[K];
  double bd[K];
  for (int i = 0; i < K; i++) best[i] = 0, bd[i] = 1;
  long nx = 0;
  for (int e = 67; e <= 96; e++) { /* |x| in [2^(e-127), 2^(e-126)), k = 150 - e */
    for (uint32_t mm = 0; mm < (1u << 23); mm++)
      for (int s = -1; s <= 1; s += 2) {
        double d = dist(theta_frac((1u << 23) | mm, 150 - e, s));
        nx++;
        if (d < bd[K - 1]) {
          int i = K - 1;
          for (; i > 0 && bd[i - 1] > d; i--) bd[i] = bd[i - 1], best[i] = best[i - 1];
          uint32_t w = (uint32_t)e << 23 | mm | (s < 0 ? 0x80000000u : 0);
          float x;
          memcpy(&x, &w, sizeof x);
          bd[i] = d, best[i] = x;
        }
      }
    if ((e - 66) % 10 == 0)
      fprintf(stderr, "compoundn_window: binades to 2^%d done, least distance so far %a\n",
              e - 126, bd[0]);
  }
  /* 2. the closest against MPFR, and a sample */
  int ok = 1;
  for (int i = 0; i < K; i++) {
    double dm = theta_mpfr(best[i]);
    if (fabs(dm - bd[i]) > 0x1p-52) ok = 0, printf("  x=%a: distance %a, MPFR %a\n",
                                                   (double)best[i], bd[i], dm);
  }
  srand(1);
  for (int i = 0; i < 20000; i++) {
    uint32_t w = (uint32_t)(67 + rand() % 30) << 23 | (uint32_t)(rand() & 0x7fffff) |
                 (rand() & 1 ? 0x80000000u : 0);
    float x;
    memcpy(&x, &w, sizeof x);
    int s = x < 0 ? -1 : 1;
    double d = dist(theta_frac((w & 0x7fffff) | 0x800000, 150 - (int)(w >> 23 & 0xff), s));
    double dm = theta_mpfr(x);
    if (fabs(dm - d) > 0x1p-52) {
      ok = 0;
      if (nbad++ < 10) printf("  x=%a: distance %a, MPFR %a\n", (double)x, d, dm);
    }
  }
  printf("%ld x: least distance of Θ(x) to an integer %a at x = %a (MPFR %s)\n", nx, bd[0],
         (double)best[0], ok ? "agrees" : "DISAGREES");
  if (!ok || bd[0] < 0x1p-40) nbad++;
  /* 3. FN around the threshold */
  for (int i = 0; i < K; i++) around(best[i]);
  for (int i = 0; i < 4000; i++) {
    uint32_t w = (uint32_t)(67 + rand() % 30) << 23 | (uint32_t)(rand() & 0x7fffff) |
                 (rand() & 1 ? 0x80000000u : 0);
    float x;
    memcpy(&x, &w, sizeof x);
    around(x);
  }
  float xs[] = {0x1p-29f, 0x1.000002p-29f, 0x1p-20f, 0x1p-2f};
  int64_t ns[] = {(1LL << 53) + 1, (1LL << 62) + 1, INT64_MAX};
  for (size_t i = 0; i < sizeof xs / sizeof xs[0]; i++)
    for (size_t j = 0; j < sizeof ns / sizeof ns[0]; j++) one(xs[i], ns[j]), one(-xs[i], -ns[j]);
  printf("%s: %ld pairs (%ld in the overflow window), %ld bad\n", STR(FN), ncase, nwindow, nbad);
  return nbad != 0;
}
