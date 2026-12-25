/* logistic, log1pexp and logit against MPFR (tests/ext.h). The binary32 functions, correctly rounded:
 * random inputs, and the zones where the programs change paths. -DMATHRI_LOGISTIC64=1 (CFLAGS) also tests
 * the binary64 functions, whose families (`Mathri.Registry.logistic64Fams`) the printer does not take
 * yet. */
#include "ext.h"

/* Below 2^-10000 the modes ask only for a positive value: e^x itself would underflow MPFR's
 * exponents far below. */
static int tiny(mpfr_t y, const mpfr_t x) {
  if (mpfr_cmp_si(x, -10000) > 0) return 0;
  mpfr_set_ui_2exp(y, 1, -10000, MPFR_RNDN);
  return 1;
}
/* 1/(1 + e^-x): no cancellation; from 220 on it is above 1 - 2^-317, and must stay below 1. */
static void ref_logistic(mpfr_t y, const mpfr_t x) {
  if (tiny(y, x)) return;
  if (mpfr_cmp_si(x, 220) > 0) {
    mpfr_set_ui(y, 1, MPFR_RNDN);
    mpfr_nextbelow(y);
    return;
  }
  mpfr_neg(y, x, MPFR_RNDN);
  mpfr_exp(y, y, MPFR_RNDN);
  mpfr_add_ui(y, y, 1, MPFR_RNDN);
  mpfr_ui_div(y, 1, y, MPFR_RNDN);
}
/* log(1 + e^x), with the bits that 1 + e^x needs. */
static void ref_log1pexp(mpfr_t y, const mpfr_t x) {
  if (tiny(y, x)) return;
  if (mpfr_cmp_si(x, 200) > 0) { /* x + log(1 + e^-x), the second term below 2^-288: just above x */
    mpfr_set(y, x, MPFR_RNDN);
    mpfr_nextabove(y);
    return;
  }
  mpfr_exp(y, x, MPFR_RNDN);
  mpfr_log1p(y, y, MPFR_RNDN);
}
/* log(x) - log(1 - x), with the bits that cancel. */
static void ref_logit(mpfr_t y, const mpfr_t x) {
  mpfr_t a, b;
  mpfr_init2(a, 520); mpfr_init2(b, 520);
  mpfr_ui_sub(b, 1, x, MPFR_RNDN);
  mpfr_div(a, x, b, MPFR_RNDN);
  mpfr_log(a, a, MPFR_RNDN);
  if (mpfr_cmp_d(x, 0x1p-300) < 0) { mpfr_log(a, x, MPFR_RNDN); mpfr_add(a, a, x, MPFR_RNDN); }
  mpfr_set(y, a, MPFR_RNDN);
  mpfr_clears(a, b, (mpfr_ptr)0);
}

#define CR(f, ref, lo, hi, n) do { \
    EXT1V(32, mathri_##f##_cr, ref, EXT_CR, lo, hi, n); EXT1IN(32, mathri_##f##_in, ref, lo, hi, n); \
  } while (0)

int main(void) {
  CR(logisticf, ref_logistic, -110, 20, 200000);
  CR(logisticf, ref_logistic, -0x1p-14, 0x1p-14, 200000);
  CR(logisticf, ref_logistic, -0x1p-24, 0x1p-23, 20000);
  CR(logisticf, ref_logistic, -0x1p-15, -0x1.fff8p-16, 5000);
  CR(logisticf, ref_logistic, 0x1.fff8p-16, 0x1.0004p-15, 5000);
  CR(logisticf, ref_logistic, -104.01, -103.9, 20000);
  CR(logisticf, ref_logistic, -0x1.fffffep127, 0x1.fffffep127, 50000);
  CR(log1pexpf, ref_log1pexp, -110, 40, 200000);
  CR(log1pexpf, ref_log1pexp, -1, 1, 50000);
  CR(log1pexpf, ref_log1pexp, 23.9, 24.1, 50000);
  CR(log1pexpf, ref_log1pexp, -104.01, -103.9, 20000);
  CR(log1pexpf, ref_log1pexp, -0x1.fffffep127, 0x1.fffffep127, 50000);
  CR(logitf, ref_logit, 0x1p-149, 0x1.fffffep-1, 200000);
  CR(logitf, ref_logit, 0.4999, 0.5001, 100000);
  CR(logitf, ref_logit, 0x1p-149, 0x1p-126, 20000);
  CR(logitf, ref_logit, 0.999, 0x1.fffffep-1, 50000);
#if MATHRI_LOGISTIC64
  EXT1V(64, mathri_logistic_p2, ref_logistic, 2, -760, 50, 200000);
  EXT1V(64, mathri_logistic_p2, ref_logistic, 2, -3, 3, 200000);
  EXT1V(64, mathri_logistic_p2, ref_logistic, 2, -601, -599, 20000);
  EXT1V(64, mathri_logistic_p2, ref_logistic, 2, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 20000);
  EXT1V(64, mathri_log1pexp_p2, ref_log1pexp, 2, -760, 60, 200000);
  EXT1V(64, mathri_log1pexp_p2, ref_log1pexp, 2, -3, 3, 200000);
  EXT1V(64, mathri_log1pexp_p2, ref_log1pexp, 2, 39.9, 40.1, 20000);
  EXT1V(64, mathri_log1pexp_p2, ref_log1pexp, 2, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 20000);
  EXT1V(64, mathri_logit_p2, ref_logit, 2, 0x1p-1074, 0x1.fffffffffffffp-1, 200000);
  EXT1V(64, mathri_logit_p2, ref_logit, 2, 0.499, 0.501, 200000);
  EXT1V(64, mathri_logit_p2, ref_logit, 2, 0x1p-1001, 0x1p-999, 20000);
  EXT1V(64, mathri_logit_p2, ref_logit, 2, 0x1.fffffffffff00p-2, 0x1.00000000000ffp-1, 1000);
#endif
  EXT_BITS(mathri_logisticf_cr(NAN), NAN);
  EXT_BITS(mathri_logisticf_cr(INFINITY), 1);
  EXT_BITS(mathri_logisticf_cr(-INFINITY), 0.0);
  EXT_BITS(mathri_logisticf_cr(0.0f), 0.5);
  EXT_BITS(mathri_logisticf_cr(-0.0f), 0.5);
  EXT_BITS(mathri_log1pexpf_cr(NAN), NAN);
  EXT_BITS(mathri_log1pexpf_cr(INFINITY), INFINITY);
  EXT_BITS(mathri_log1pexpf_cr(-INFINITY), 0.0);
  static const float bad[] = {NAN, INFINITY, -INFINITY, -1, -0x1p-149f, 0x1.000002p0f, 2};
  for (unsigned i = 0; i < sizeof bad / sizeof *bad; i++) {
    EXT_BITS(mathri_logitf_cr(bad[i]), NAN);
    EXT_BITS(mathri_logitf_in(bad[i]).lo, NAN);
    EXT_BITS(mathri_logitf_in(bad[i]).hi, NAN);
#if MATHRI_LOGISTIC64
    EXT_BITS(mathri_logit_p2(bad[i]), NAN);
#endif
  }
  EXT_BITS(mathri_logitf_cr(0.0f), -INFINITY);
  EXT_BITS(mathri_logitf_cr(-0.0f), -INFINITY);
  EXT_BITS(mathri_logitf_cr(1.0f), INFINITY);
  EXT_BITS(mathri_logitf_cr(0.5f), 0.0);
#if MATHRI_LOGISTIC64
  EXT_BITS(mathri_logistic_p2(NAN), NAN);
  EXT_BITS(mathri_logistic_p2(INFINITY), 1);
  EXT_BITS(mathri_logistic_p2(-INFINITY), 0.0);
  EXT_BITS(mathri_log1pexp_p2(NAN), NAN);
  EXT_BITS(mathri_log1pexp_p2(INFINITY), INFINITY);
  EXT_BITS(mathri_log1pexp_p2(-INFINITY), 0.0);
  EXT_BITS(mathri_logit_p2(0.0), -INFINITY);
  EXT_BITS(mathri_logit_p2(-0.0), -INFINITY);
  EXT_BITS(mathri_logit_p2(1.0), INFINITY);
  EXT_BITS(mathri_logit_p2(0.5), 0.0);
#endif
  return ext_done();
}
