/* pown_cr and pownf_cr (FN) in every rounding mode around |x^n| = 2^1024 (binary64, with
 * -DMATHRI_TEST_F64) or 2^128 (binary32), where a directed mode rounding toward zero returns the
 * largest finite value and must raise overflow only when |x^n| reaches that power of two
 * (MathriEmit.dirOverflow): the value against MPFR bit for bit, overflow exactly (raised where the
 * result rounded to the format's precision with an unbounded exponent passes the largest finite
 * value, not raised elsewhere), and no invalid or divide-by-zero.
 *
 * The pairs: |x| = 1 + k 2^(1-p) and 1 - k 2^(-p) (p the precision) with every n within 3 of the
 * n where |x|^n = 2^E, for both signs of x. For binary64 k runs to 1100, past 355 and 710: that is
 * every x with |log2 |x|| < 1024 / 2^53, the only ones where an n with |n| > 2^53 can put |x^n|
 * between the largest finite value and 2^1024, so the run covers all of those (the two odd ones are
 * listed in MathriEmit.dirOverflow). For binary32, k up to 3000, and a few large x and n.
 *
 * Build: -DFN=name [-DMATHRI_TEST_F64] -frounding-math, MPFR (tools/checklib.py, check2).
 * Usage: pown_window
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

#ifdef MATHRI_TEST_F64
typedef double T;
#define PREC 53
#define EMAX 1024 /* 2^EMAX is past the largest finite value */
#define EMIN_SUB (-1073)
#define KMAX 1100
#define MAXF DBL_MAX
#define SET(m, v) mpfr_set_d(m, v, MPFR_RNDN)
#define GET(m, r) mpfr_get_d(m, r)
#else
typedef float T;
#define PREC 24
#define EMAX 128
#define EMIN_SUB (-148)
#define KMAX 3000
#define MAXF FLT_MAX
#define SET(m, v) mpfr_set_flt(m, v, MPFR_RNDN)
#define GET(m, r) mpfr_get_flt(m, r)
#endif

T FN(T, long long);

static const int modes[4] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const mpfr_rnd_t rnds[4] = {MPFR_RNDN, MPFR_RNDD, MPFR_RNDU, MPFR_RNDZ};
static const char *mode_name[4] = {"RN", "RD", "RU", "RZ"};
static mpfr_exp_t emin0, emax0;
static long ncase, nwindow, nbad;

static void one(T x, long long n) {
  mpfr_t a, v, u;
  mpfr_inits2(PREC, a, v, u, (mpfr_ptr)0);
  SET(a, x);
  ncase++;
  for (int m = 0; m < 4; m++) {
    /* overflow: x^n rounded in the mode with an unbounded exponent is past the largest finite */
    mpfr_pown(u, a, (intmax_t)n, rnds[m]);
    mpfr_t mx;
    mpfr_init2(mx, PREC);
#ifdef MATHRI_TEST_F64
    mpfr_set_d(mx, MAXF, MPFR_RNDN);
#else
    mpfr_set_flt(mx, MAXF, MPFR_RNDN);
#endif
    int of = mpfr_inf_p(u) || mpfr_cmpabs(u, mx) > 0;
    if (m == 0) {
      /* the window: the largest finite value < |x^n| < 2^EMAX */
      mpfr_t h;
      mpfr_init2(h, 256);
      mpfr_pown(h, a, (intmax_t)n, MPFR_RNDN);
      nwindow += mpfr_cmpabs(h, mx) > 0 && mpfr_cmp_ui_2exp(h, 1, EMAX) < 0 &&
                 mpfr_cmp_si_2exp(h, -1, EMAX) > 0;
      mpfr_clear(h);
    }
    mpfr_clear(mx);
    /* the value: rounded in the mode with the format's exponent range */
    mpfr_set_emin(EMIN_SUB);
    mpfr_set_emax(EMAX);
    int t = mpfr_pown(v, a, (intmax_t)n, rnds[m]);
    mpfr_subnormalize(v, t, rnds[m]);
    T want = GET(v, rnds[m]);
    mpfr_set_emin(emin0);
    mpfr_set_emax(emax0);
    fesetround(modes[m]);
    feclearexcept(FE_ALL_EXCEPT);
    volatile T xv = x;
    T y = FN(xv, n);
    int fl = fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW);
    fesetround(FE_TONEAREST);
    int bad = memcmp(&y, &want, sizeof y) != 0 || (fl & (FE_INVALID | FE_DIVBYZERO)) ||
              !(fl & FE_OVERFLOW) != !of;
    if (bad && nbad++ < 10)
      printf("  %s(%a, %lld) in %s: %a (want %a), overflow %s (want %s)\n", STR(FN), (double)x, n,
             mode_name[m], (double)y, (double)want, fl & FE_OVERFLOW ? "raised" : "not raised",
             of ? "raised" : "not");
  }
  mpfr_clears(a, v, u, (mpfr_ptr)0);
}

int main(void) {
  emin0 = mpfr_get_emin();
  emax0 = mpfr_get_emax();
  mpfr_t L, q;
  mpfr_inits2(200, L, q, (mpfr_ptr)0);
  for (int side = 0; side < 2; side++)
    for (long k = 1; k <= KMAX; k++) {
      T x = side ? (T)1 - (T)k * (T)ldexp(1, -PREC) : (T)1 + (T)k * (T)ldexp(1, 1 - PREC);
      SET(L, x);
      mpfr_log2(L, L, MPFR_RNDN);
      mpfr_ui_div(q, EMAX, L, MPFR_RNDN); /* the n where |x|^n = 2^EMAX */
      long long nc = (long long)mpfr_get_sj(q, MPFR_RNDZ);
      for (long long d = -3; d <= 3; d++) {
        one(x, nc + d);
        one(-x, nc + d);
      }
    }
  T xs[] = {(T)0x1p64, MAXF, (T)2, (T)0.5, (T)1 + (T)ldexp(1, 1 - PREC), (T)1 - (T)ldexp(1, -PREC)};
  long long ns[] = {1, 2, 3, 127, 128, 129, 1023, 1024, 1025, (1LL << 31) + 1, (1LL << 53) + 1,
                    (1LL << 62) + 1, INT64_MAX, -1, -129, -1025, -((1LL << 53) + 1), INT64_MIN,
                    INT64_MIN + 1};
  for (size_t i = 0; i < sizeof xs / sizeof xs[0]; i++)
    for (size_t j = 0; j < sizeof ns / sizeof ns[0]; j++) {
      one(xs[i], ns[j]);
      one(-xs[i], ns[j]);
    }
  mpfr_clears(L, q, (mpfr_ptr)0);
  printf("%s: %ld pairs (%ld in the overflow window), %ld bad\n", STR(FN), ncase, nwindow, nbad);
  return nbad != 0;
}
