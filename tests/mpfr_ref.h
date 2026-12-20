/* MPFR_REF: the MPFR function of the family a test is built for (-DMATHRI_TEST_COS, ...; sin by
 * default), as tools/check_c.py names it (TEST_DEF). */
#ifndef MATHRI_TESTS_MPFR_REF_H
#define MATHRI_TESTS_MPFR_REF_H
#if defined MATHRI_TEST_COS
#define MPFR_REF mpfr_cos
#elif defined MATHRI_TEST_TAN
#define MPFR_REF mpfr_tan
#elif defined MATHRI_TEST_EXP2
#define MPFR_REF mpfr_exp2
#elif defined MATHRI_TEST_EXP
#define MPFR_REF mpfr_exp
#elif defined MATHRI_TEST_LOG2
#define MPFR_REF mpfr_log2
#elif defined MATHRI_TEST_LOG
#define MPFR_REF mpfr_log
#elif defined MATHRI_TEST_ATAN
#define MPFR_REF mpfr_atan
#elif defined MATHRI_TEST_ASIN
#define MPFR_REF mpfr_asin
#elif defined MATHRI_TEST_ACOS
#define MPFR_REF mpfr_acos
#elif defined MATHRI_TEST_SINH
#define MPFR_REF mpfr_sinh
#elif defined MATHRI_TEST_COSH
#define MPFR_REF mpfr_cosh
#elif defined MATHRI_TEST_TANH
#define MPFR_REF mpfr_tanh
#elif defined MATHRI_TEST_ASINH
#define MPFR_REF mpfr_asinh
#elif defined MATHRI_TEST_CBRT
#define MPFR_REF mpfr_cbrt
#elif defined MATHRI_TEST_RSQRT
/* mpfr_rec_sqrt gives +Inf at -0; C23 (F.10.4.9) gives -Inf */
static inline int mathri_mpfr_rsqrt(mpfr_ptr y, mpfr_srcptr x, mpfr_rnd_t r) {
  if (mpfr_zero_p(x) && mpfr_signbit(x)) {
    mpfr_set_inf(y, -1);
    return 0;
  }
  return mpfr_rec_sqrt(y, x, r);
}
#define MPFR_REF mathri_mpfr_rsqrt
#elif defined MATHRI_TEST_ACOSH
#define MPFR_REF mpfr_acosh
#elif defined MATHRI_TEST_ATANH
#define MPFR_REF mpfr_atanh
#elif defined MATHRI_TEST_SINPI
#define MPFR_REF mpfr_sinpi
#elif defined MATHRI_TEST_COSPI
#define MPFR_REF mpfr_cospi
#elif defined MATHRI_TEST_TANPI
#define MPFR_REF mpfr_tanpi
#elif defined MATHRI_TEST_EXP10
#define MPFR_REF mpfr_exp10
#elif defined MATHRI_TEST_EXPM1
#define MPFR_REF mpfr_expm1
#elif defined MATHRI_TEST_EXP2M1
#define MPFR_REF mpfr_exp2m1
#elif defined MATHRI_TEST_EXP10M1
#define MPFR_REF mpfr_exp10m1
#elif defined MATHRI_TEST_LOG10
#define MPFR_REF mpfr_log10
#elif defined MATHRI_TEST_LOG1P
#define MPFR_REF mpfr_log1p
#elif defined MATHRI_TEST_LOG2P1
#define MPFR_REF mpfr_log2p1
#elif defined MATHRI_TEST_LOG10P1
#define MPFR_REF mpfr_log10p1
#elif defined MATHRI_TEST_ATANPI
#define MPFR_REF mpfr_atanpi
#elif defined MATHRI_TEST_ERF
#define MPFR_REF mpfr_erf
#elif defined MATHRI_TEST_ERFC
#define MPFR_REF mpfr_erfc
#elif defined MATHRI_TEST_TGAMMA
#define MPFR_REF mpfr_gamma
#elif defined MATHRI_TEST_LGAMMA
/* mpfr_lngamma is NaN where Γ < 0: log|Γ| is mpfr_lgamma's, which also gives the sign */
static inline int mathri_mpfr_lgamma(mpfr_ptr y, mpfr_srcptr x, mpfr_rnd_t r) {
  int s;
  return mpfr_lgamma(y, &s, x, r);
}
#define MPFR_REF mathri_mpfr_lgamma
#elif defined MATHRI_TEST_ASINPI
#define MPFR_REF mpfr_asinpi
#elif defined MATHRI_TEST_ACOSPI
#define MPFR_REF mpfr_acospi
#else
#define MPFR_REF mpfr_sin
#endif
#endif
