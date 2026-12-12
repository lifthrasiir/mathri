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
#else
#define MPFR_REF mpfr_sin
#endif
#endif
