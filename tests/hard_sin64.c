/* The hard-to-round inputs of binary64 sin (CORE-MATH's src/binary64/sin/sin.wc, one input per line,
 * `#` starts a comment), both signs, against MPFR: the result must be sin(x) rounded to nearest-even.
 * With -DMATHRI_TEST_COS, those of cos (src/binary64/cos/cos.wc) and cos(x); with -DMATHRI_TEST_TAN,
 * those of tan (src/binary64/tan/tan.wc) and tan(x); with -DMATHRI_TEST_SINPI (-DMATHRI_TEST_COSPI,
 * -DMATHRI_TEST_TANPI), those of sinpi (cospi, tanpi) in src/binary64/sinpi/sinpi.wc
 * (cospi/cospi.wc, tanpi/tanpi.wc) and sin(πx) (cos(πx), tan(πx)); with -DMATHRI_TEST_EXP2, those of
 * exp2 (src/binary64/exp2/exp2.wc) and 2^x; with -DMATHRI_TEST_EXP, those of exp (src/binary64/exp/exp.wc)
 * and e^x; with -DMATHRI_TEST_LOG2 (-DMATHRI_TEST_LOG), those of log2 (src/binary64/log2/log2.wc;
 * log/log.wc) and log2(x) (log x), positive inputs only; with -DMATHRI_TEST_SINH (COSH, TANH, ASINH,
 * ACOSH, ATANH), those of sinh (src/binary64/sinh/sinh.wc, and so on) and sinh(x), acosh on positive
 * inputs only; with -DMATHRI_TEST_EXP10 (EXPM1, EXP2M1, EXP10M1, LOG10, LOG1P, LOG2P1, LOG10P1, RSQRT,
 * CBRT, ERF, ERFC, TGAMMA, LGAMMA), those of exp10 (src/binary64/exp10/exp10.wc, and so on) and 10^x,
 * log10 and rsqrt on positive inputs only; lgamma(x) is log|Γ(x)|.
 * With -DMATHRI_TEST_IN, FN is an interval version (mathri_f64_in): on each input and its two
 * neighbours, lo must be f(x) rounded down and hi f(x) rounded up (hi the next binary64 above lo
 * when f(x) is no binary64 but within 2^-256 of one).
 * With -DMATHRI_TEST_DIR (and -frounding-math), FN is also called in round-down, round-up and
 * round-toward-zero on each input and its two neighbours, and must give f(x) rounded in that mode.
 *
 * Usage: hard_sin64 < sin.wc
 * Build: see tools/check_c64.py (FN names the function).
 */
#include <fenv.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>
#include "mathri.h"

#if defined MATHRI_TEST_LOG2
#define MPFR_F mpfr_log2
#define SIGNS 1
#elif defined MATHRI_TEST_EXP10
#define MPFR_F mpfr_exp10
#elif defined MATHRI_TEST_EXPM1
#define MPFR_F mpfr_expm1
#elif defined MATHRI_TEST_EXP2M1
#define MPFR_F mpfr_exp2m1
#elif defined MATHRI_TEST_EXP10M1
#define MPFR_F mpfr_exp10m1
#elif defined MATHRI_TEST_LOG10
#define MPFR_F mpfr_log10
#define SIGNS 1
#elif defined MATHRI_TEST_LOG1P
#define MPFR_F mpfr_log1p
#elif defined MATHRI_TEST_LOG2P1
#define MPFR_F mpfr_log2p1
#elif defined MATHRI_TEST_LOG10P1
#define MPFR_F mpfr_log10p1
#elif defined MATHRI_TEST_LOG
#define MPFR_F mpfr_log
#define SIGNS 1
#elif defined MATHRI_TEST_RSQRT
/* mpfr_rec_sqrt gives +Inf at -0; C23 (F.10.4.9) gives -Inf */
static int rsqrt_mpfr(mpfr_ptr y, mpfr_srcptr x, mpfr_rnd_t r) {
  if (mpfr_zero_p(x) && mpfr_signbit(x)) {
    mpfr_set_inf(y, -1);
    return 0;
  }
  return mpfr_rec_sqrt(y, x, r);
}
#define MPFR_F rsqrt_mpfr
#define SIGNS 1
#elif defined MATHRI_TEST_CBRT
#define MPFR_F mpfr_cbrt
#elif defined MATHRI_TEST_ERF
#define MPFR_F mpfr_erf
#elif defined MATHRI_TEST_ERFC
#define MPFR_F mpfr_erfc
#elif defined MATHRI_TEST_TGAMMA
#define MPFR_F mpfr_gamma
#elif defined MATHRI_TEST_LGAMMA
/* log|Γ(x)|: mpfr_lgamma also gives the sign of Γ(x), dropped */
static int lgamma_mpfr(mpfr_ptr y, mpfr_srcptr x, mpfr_rnd_t r) {
  int s;
  return mpfr_lgamma(y, &s, x, r);
}
#define MPFR_F lgamma_mpfr
#elif defined MATHRI_TEST_EXP
#define MPFR_F mpfr_exp
#elif defined MATHRI_TEST_EXP2
#define MPFR_F mpfr_exp2
#elif defined MATHRI_TEST_SINPI
#define MPFR_F mpfr_sinpi
#elif defined MATHRI_TEST_COSPI
#define MPFR_F mpfr_cospi
#elif defined MATHRI_TEST_TANPI
#define MPFR_F mpfr_tanpi
#elif defined MATHRI_TEST_COS
#define MPFR_F mpfr_cos
#elif defined(MATHRI_TEST_TAN)
#define MPFR_F mpfr_tan
#elif defined MATHRI_TEST_SINH
#define MPFR_F mpfr_sinh
#elif defined MATHRI_TEST_COSH
#define MPFR_F mpfr_cosh
#elif defined MATHRI_TEST_TANH
#define MPFR_F mpfr_tanh
#elif defined MATHRI_TEST_ASINH
#define MPFR_F mpfr_asinh
#elif defined MATHRI_TEST_ACOSH
#define MPFR_F mpfr_acosh
#define SIGNS 1
#elif defined MATHRI_TEST_ATANH
#define MPFR_F mpfr_atanh
#elif defined MATHRI_TEST_ATAN
#define MPFR_F mpfr_atan
#elif defined MATHRI_TEST_ASIN
#define MPFR_F mpfr_asin
#elif defined MATHRI_TEST_ACOS
#define MPFR_F mpfr_acos
#elif defined MATHRI_TEST_ATANPI
#define MPFR_F mpfr_atanpi
#elif defined MATHRI_TEST_ASINPI
#define MPFR_F mpfr_asinpi
#elif defined MATHRI_TEST_ACOSPI
#define MPFR_F mpfr_acospi
#else
#define MPFR_F mpfr_sin
#endif
#ifndef SIGNS
#define SIGNS 2
#endif

static uint64_t u_of(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }

int main(void) {
  mpfr_t x, s;
  mpfr_inits2(256, x, s, (mpfr_ptr)0);
  char line[256];
  unsigned long n = 0, bad = 0, nd = 0, dbad = 0;
  while (fgets(line, sizeof line, stdin)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double xd = strtod(line, &end);
    if (end == line || !isfinite(xd)) continue;
    for (int sg = 0; sg < SIGNS; sg++, xd = -xd) {
#ifdef MATHRI_TEST_IN
      for (int k = -1; k <= 1; k++) {
        double xk = nextafter(xd, k < 0 ? -INFINITY : INFINITY);
        if (k == 0) xk = xd;
        mpfr_set_d(x, xk, MPFR_RNDN);
        int inex = MPFR_F(s, x, MPFR_RNDD);
        double lo = mpfr_get_d(s, MPFR_RNDD), hi = mpfr_get_d(s, MPFR_RNDU);
        if (inex != 0 && lo == hi) hi = nextafter(hi, INFINITY);
        mathri_f64_in y = FN(xk);
        n++;
        if ((u_of(y.lo) != u_of(lo) || u_of(y.hi) != u_of(hi)) && !(isnan(y.lo) && isnan(lo)) &&
            bad++ < 10)
          printf("  %a: [%a, %a], not [%a, %a]\n", xk, y.lo, y.hi, lo, hi);
      }
#else
      mpfr_set_d(x, xd, MPFR_RNDN);
      MPFR_F(s, x, MPFR_RNDN);
      double r = mpfr_get_d(s, MPFR_RNDN), y = FN(xd);
      n++;
      if (u_of(y) != u_of(r) && !(isnan(y) && isnan(r)) && bad++ < 10) printf("  %a: %a, not %a\n", xd, y, r);
#endif
#ifdef MATHRI_TEST_DIR
      for (int k = -1; k <= 1; k++) {
        double xk = k == 0 ? xd : nextafter(xd, k < 0 ? -INFINITY : INFINITY);
        mpfr_set_d(x, xk, MPFR_RNDN);
        int inex = MPFR_F(s, x, MPFR_RNDD);
        double lo = mpfr_get_d(s, MPFR_RNDD), hi = mpfr_get_d(s, MPFR_RNDU);
        if (inex != 0 && lo == hi) hi = nextafter(hi, INFINITY);
        static const int modes[3] = {FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
        static const char *mn[3] = {"RD", "RU", "RZ"};
        double want[3] = {lo, hi, signbit(lo) ? hi : lo};
        for (int m = 0; m < 3; m++) {
          fesetround(modes[m]);
          double yk = FN(xk);
          fesetround(FE_TONEAREST);
          nd++;
          if (u_of(yk) != u_of(want[m]) && !(isnan(yk) && isnan(want[m])) && dbad++ < 10)
            printf("  %a in %s: %a, not %a\n", xk, mn[m], yk, want[m]);
        }
      }
#endif
    }
  }
#ifdef MATHRI_TEST_IN
  printf("hard cases and neighbours  %10lu inputs, %lu not [RD, RU]\n", n, bad);
#else
  printf("hard cases                 %10lu inputs, %lu not correctly rounded\n", n, bad);
#endif
#ifdef MATHRI_TEST_DIR
  printf("directed, with neighbours  %10lu calls, %lu not correctly rounded\n", nd, dbad);
  bad += dbad;
#else
  (void)nd; (void)dbad;
#endif
  mpfr_clears(x, s, (mpfr_ptr)0);
  return bad != 0;
}
