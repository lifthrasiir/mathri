/* The reference of tests/ext_lambertw0.c and ext_lambertwm1.c: the real branches of Lambert's W, by
 * Newton's method in MPFR on log|y| + y = log|x| away from the branch point -1/e and on
 * y e^y = x near it. Independent of the programs: only exp and log of MPFR. */
#ifndef MATHRI_TESTS_EXT_LAMBERTW_H
#define MATHRI_TESTS_EXT_LAMBERTW_H
#include "ext.h"
#include <math.h>

/* y -= (y e^y - x)/(e^y (y + 1)) at the precision p; the exponent of the step relative to y */
static long lambertw_step(mpfr_t y, const mpfr_t x, mpfr_prec_t p) {
  mpfr_t e, d;
  mpfr_inits2(p, e, d, (mpfr_ptr)0);
  mpfr_prec_round(y, p, MPFR_RNDN);
  mpfr_neg(e, y, MPFR_RNDN);
  mpfr_exp(e, e, MPFR_RNDN);
  mpfr_mul(e, e, x, MPFR_RNDN); /* x e^-y */
  mpfr_sub(e, y, e, MPFR_RNDN);
  mpfr_add_ui(d, y, 1, MPFR_RNDN);
  mpfr_div(e, e, d, MPFR_RNDN);
  mpfr_sub(y, y, e, MPFR_RNDN);
  long r = mpfr_zero_p(e) ? -10000 : (long)mpfr_get_exp(e) - (long)mpfr_get_exp(y);
  mpfr_clears(e, d, (mpfr_ptr)0);
  return r;
}

/* W_0 (lower = 0) or W_-1 (lower = 1) of x inside the open domain, x != 0 */
static void lambertw_newton(mpfr_t r, const mpfr_t x, int lower) {
  double w, d = mpfr_get_d(x, MPFR_RNDN);
  mpfr_t y, t;
  mpfr_inits2(200, y, t, (mpfr_ptr)0);
  if (d < -0.25) { /* -1 +- sqrt(2(e x + 1)) + ... */
    mpfr_set_ui(t, 1, MPFR_RNDN);
    mpfr_exp(t, t, MPFR_RNDN);
    mpfr_mul(t, t, x, MPFR_RNDN);
    mpfr_add_ui(t, t, 1, MPFR_RNDN);
    double s = sqrt(2 * mpfr_get_d(t, MPFR_RNDN));
    if (lower) s = -s;
    w = -1 + s * (1 - s / 3 * (1 - s * 11 / 24));
  } else {
    /* log|x|, also for the least subnormal numbers */
    mpfr_abs(t, x, MPFR_RNDN);
    mpfr_log(t, t, MPFR_RNDN);
    double l = mpfr_get_d(t, MPFR_RNDN);
    if (lower) { /* w = l - log(-w) */
      w = l - 1;
      for (int i = 0; i < 60; i++) w = l - log(-w);
    } else if (d < 2) w = d < 0 ? d * (1 - d) : log1p(d) * 0.8;
    else { /* on log w + w = l */
      w = l > 1 ? l : 1;
      for (int i = 0; i < 60; i++) w -= (log(w) + w - l) / (1 / w + 1);
    }
  }
  if (!lower && fabs(d) < 1e-30) mpfr_set(y, x, MPFR_RNDN);
  else mpfr_set_d(y, w, MPFR_RNDN);
  for (int i = 0; lambertw_step(y, x, 200) > -60; i++)
    if (i == 100) { fprintf(stderr, "ext_lambertw: no convergence\n"); exit(2); }
  if (lambertw_step(y, x, 400) > -90) { fprintf(stderr, "ext_lambertw: no convergence\n"); exit(2); }
  mpfr_set(r, y, MPFR_RNDN);
  mpfr_clears(y, t, (mpfr_ptr)0);
}

/* the sign of e x + 1 */
static int lambertw_inside(const mpfr_t x) {
  mpfr_t t;
  mpfr_init2(t, 400);
  mpfr_set_si(t, -1, MPFR_RNDN);
  mpfr_exp(t, t, MPFR_RNDN);
  mpfr_add(t, t, x, MPFR_RNDN);
  int s = mpfr_sgn(t);
  mpfr_clear(t);
  return s > 0;
}

static void ref_lambertw0(mpfr_t r, const mpfr_t x) {
  if (mpfr_nan_p(x)) { mpfr_set_nan(r); return; }
  if (mpfr_zero_p(x) || (mpfr_inf_p(x) && mpfr_sgn(x) > 0)) { mpfr_set(r, x, MPFR_RNDN); return; }
  if (mpfr_inf_p(x) || !lambertw_inside(x)) { mpfr_set_nan(r); return; }
  lambertw_newton(r, x, 0);
}

static void ref_lambertwm1(mpfr_t r, const mpfr_t x) {
  if (mpfr_zero_p(x) && mpfr_signbit(x)) { mpfr_set_inf(r, -1); return; }
  if (mpfr_nan_p(x) || mpfr_inf_p(x) || mpfr_sgn(x) >= 0 || !lambertw_inside(x)) { mpfr_set_nan(r); return; }
  lambertw_newton(r, x, 1);
}
#endif
