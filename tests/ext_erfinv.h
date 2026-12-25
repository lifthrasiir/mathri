/* The reference of tests/ext_erfinv.c, ext_erfcinv.c and ext_ndtri.c: the inverses of erf and erfc,
 * by Newton's method in MPFR on the forward function, from a start in double. Independent of the
 * programs: only erf, erfc and exp of MPFR. */
#ifndef MATHRI_TESTS_EXT_ERFINV_H
#define MATHRI_TESTS_EXT_ERFINV_H
#include "ext.h"

#define INV_PREC 480

/* y = erf^-1(t) for |t| <= 1/2 (odd = 1), or erfc^-1(t) for 0 < t <= 1/2 (odd = 0) */
static void inv_newton(mpfr_t r, const mpfr_t t, int odd) {
  if (mpfr_zero_p(t)) { mpfr_set(r, t, MPFR_RNDN); return; }
  mpfr_t y, e, d, c;
  mpfr_inits2(INV_PREC, y, e, d, c, (mpfr_ptr)0);
  mpfr_const_pi(c, MPFR_RNDN);
  mpfr_sqrt(c, c, MPFR_RNDN);
  mpfr_div_2ui(c, c, 1, MPFR_RNDN); /* sqrt(pi)/2 */
  if (odd) mpfr_mul(y, t, c, MPFR_RNDN); /* within 7% */
  else {                                 /* sqrt(-log t), an upper bound */
    mpfr_log(y, t, MPFR_RNDN);
    mpfr_neg(y, y, MPFR_RNDN);
    mpfr_sqrt(y, y, MPFR_RNDN);
  }
  for (int i = 0; i < 100; i++) {
    /* the step: (f(y) - t)/f'(y), on log f for erfc so that it converges from afar */
    mpfr_sqr(d, y, MPFR_RNDN);
    mpfr_exp(d, d, MPFR_RNDN);
    mpfr_mul(d, d, c, MPFR_RNDN); /* 1/|f'| */
    if (odd) {
      mpfr_erf(e, y, MPFR_RNDN);
      mpfr_sub(e, t, e, MPFR_RNDN);
    } else {
      mpfr_t l;
      mpfr_init2(l, INV_PREC);
      mpfr_erfc(e, y, MPFR_RNDN);
      mpfr_div(l, e, t, MPFR_RNDN);
      mpfr_log(l, l, MPFR_RNDN);
      mpfr_mul(e, e, l, MPFR_RNDN);
      mpfr_clear(l);
    }
    mpfr_mul(d, d, e, MPFR_RNDN);
    mpfr_add(y, y, d, MPFR_RNDN);
    /* quadratic: a relative step below 2^-90 leaves an error below 2^-170 */
    if (mpfr_zero_p(d) || mpfr_get_exp(d) < mpfr_get_exp(y) - 90) break;
  }
  mpfr_set(r, y, MPFR_RNDN);
  mpfr_clears(y, e, d, c, (mpfr_ptr)0);
}

/* erfc^-1(u), 0 < u < 2, u exact in x's precision; its ends and NaN outside */
static void ref_erfcinv(mpfr_t r, const mpfr_t u) {
  if (mpfr_nan_p(u) || mpfr_sgn(u) < 0 || mpfr_cmp_ui(u, 2) > 0) { mpfr_set_nan(r); return; }
  if (mpfr_zero_p(u)) { mpfr_set_inf(r, 1); return; }
  if (mpfr_cmp_ui(u, 2) == 0) { mpfr_set_inf(r, -1); return; }
  mpfr_t v;
  mpfr_init2(v, INV_PREC);
  if (mpfr_cmp_d(u, 0.5) < 0) inv_newton(r, u, 0);
  else if (mpfr_cmp_d(u, 1.5) > 0) {
    mpfr_ui_sub(v, 2, u, MPFR_RNDN);
    inv_newton(r, v, 0);
    mpfr_neg(r, r, MPFR_RNDN);
  } else {
    mpfr_ui_sub(v, 1, u, MPFR_RNDN);
    inv_newton(r, v, 1);
  }
  mpfr_clear(v);
}

/* erf^-1(x) */
static void ref_erfinv(mpfr_t r, const mpfr_t x) {
  if (mpfr_nan_p(x) || mpfr_cmpabs_ui(x, 1) > 0) { mpfr_set_nan(r); return; }
  if (mpfr_cmp_d(x, 0.5) <= 0 && mpfr_cmp_d(x, -0.5) >= 0) { inv_newton(r, x, 1); return; }
  mpfr_t v;
  mpfr_init2(v, INV_PREC);
  mpfr_ui_sub(v, 1, x, MPFR_RNDN);
  ref_erfcinv(r, v);
  mpfr_clear(v);
}

/* the x-quantile of the standard normal law, -sqrt(2) erfc^-1(2x) */
static void ref_ndtri(mpfr_t r, const mpfr_t x) {
  mpfr_t v;
  mpfr_init2(v, INV_PREC);
  mpfr_mul_2ui(v, x, 1, MPFR_RNDN);
  ref_erfcinv(r, v);
  mpfr_sqrt_ui(v, 2, MPFR_RNDN);
  mpfr_mul(r, r, v, MPFR_RNDN);
  mpfr_neg(r, r, MPFR_RNDN);
  mpfr_clear(v);
}
#endif
