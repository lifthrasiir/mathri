/* The reference of tests/ext_gammainc.c, tests/ext_gammaincinv.c and tests/ext_gammaincinv64.c: P(a, x) and Q(a, x) in MPFR, from the
   power series and from the integral. */
#ifndef MATHRI_TESTS_EXT_GAMMAINC_H
#define MATHRI_TESTS_EXT_GAMMAINC_H
#include "ext.h"

static long PREC = 560;   /* the bits of the sums; `both64` sets it by the arguments */

/* P by its power series x^a e^-x/Gamma(a+1) (1 + x/(a+1) + x^2/((a+1)(a+2)) + ...), whose terms are positive. */
static void series(mpfr_t p, const mpfr_t a, const mpfr_t x) {
  mpfr_t d, s, t, k;
  mpfr_inits2(PREC + 150, d, s, t, k, (mpfr_ptr)0);
  mpfr_log(d, x, MPFR_RNDN);
  mpfr_mul(d, d, a, MPFR_RNDN);
  mpfr_sub(d, d, x, MPFR_RNDN);
  mpfr_add_ui(k, a, 1, MPFR_RNDN);
  mpfr_lngamma(t, k, MPFR_RNDN);
  mpfr_sub(d, d, t, MPFR_RNDN);
  mpfr_exp(d, d, MPFR_RNDN);
  mpfr_set_prec(s, PREC); mpfr_set_prec(t, PREC);
  mpfr_set_ui(s, 1, MPFR_RNDN);
  mpfr_set_ui(t, 1, MPFR_RNDN);
  for (; mpfr_cmp(k, x) <= 0 || mpfr_get_exp(t) > mpfr_get_exp(s) - PREC - 30; mpfr_add_ui(k, k, 1, MPFR_RNDN)) {
    mpfr_mul(t, t, x, MPFR_RNDN);
    mpfr_div(t, t, k, MPFR_RNDN);
    mpfr_add(s, s, t, MPFR_RNDN);
  }
  mpfr_mul(p, d, s, MPFR_RNDN);
  mpfr_clears(d, s, t, k, (mpfr_ptr)0);
}

/* The integral from x away from the mean, P for x < a and Q for x >= a, for a large a. With t = a (1 + s) the integrand is
   C a/(1 + s) exp(-a (s - log(1 + s))) ds, C = a^a e^-a/Gamma(a+1), and it is summed by the tanh-sinh rule over 90 of the lengths
   in which it falls; what lies beyond is below 2^-110 of it. */
static void integral(mpfr_t y, const mpfr_t a, const mpfr_t x) {
  enum { P = 440 };
  const long P2 = 200 + (mpfr_get_exp(a) > 500 ? mpfr_get_exp(a) : 500);
  mpfr_t c, s0, l, m, t, u, v, w, s, sum;
  mpfr_inits2(P2, c, s0, l, m, t, (mpfr_ptr)0);
  mpfr_inits2(P, u, v, w, s, sum, (mpfr_ptr)0);
  int low = mpfr_cmp(x, a) < 0;
  mpfr_log(c, a, MPFR_RNDN); mpfr_mul(c, c, a, MPFR_RNDN); mpfr_sub(c, c, a, MPFR_RNDN);
  mpfr_add_ui(t, a, 1, MPFR_RNDN); mpfr_lngamma(t, t, MPFR_RNDN); mpfr_sub(c, c, t, MPFR_RNDN);
  mpfr_exp(c, c, MPFR_RNDN);
  mpfr_sub(s0, x, a, MPFR_RNDN); mpfr_div(s0, s0, a, MPFR_RNDN);
  /* the length: 1/sqrt(a), or 1/|slope| = (1 + s0)/(a |s0|) where that is shorter */
  mpfr_rec_sqrt(l, a, MPFR_RNDN);
  if (!mpfr_zero_p(s0)) {
    mpfr_div(t, x, a, MPFR_RNDN); mpfr_div(t, t, a, MPFR_RNDN); mpfr_div(t, t, s0, MPFR_RNDN); mpfr_abs(t, t, MPFR_RNDN);
    if (mpfr_cmp(t, l) < 0) mpfr_set(l, t, MPFR_RNDN);
  }
  mpfr_mul_ui(l, l, 90, MPFR_RNDN);
  mpfr_set_ui(sum, 0, MPFR_RNDN);
  for (int i = -4 * 64; i <= 4 * 64; i++) {
    double h = i / 64.0;
    mpfr_set_d(u, h, MPFR_RNDN);
    mpfr_sinh_cosh(v, w, u, MPFR_RNDN);        /* node 1/(1 + exp(-pi sinh h)), weight pi/2 cosh h/(1 + cosh(pi sinh h)) h */
    mpfr_const_pi(u, MPFR_RNDN); mpfr_mul(v, v, u, MPFR_RNDN); mpfr_mul(w, w, u, MPFR_RNDN);
    mpfr_neg(s, v, MPFR_RNDN); mpfr_exp(s, s, MPFR_RNDN); mpfr_add_ui(s, s, 1, MPFR_RNDN); mpfr_ui_div(s, 1, s, MPFR_RNDN);
    mpfr_cosh(v, v, MPFR_RNDN); mpfr_add_ui(v, v, 1, MPFR_RNDN); mpfr_div(w, w, v, MPFR_RNDN); mpfr_div_2ui(w, w, 1, MPFR_RNDN);
    mpfr_mul(t, s, l, MPFR_RNDN);
    if (low) mpfr_sub(t, s0, t, MPFR_RNDN); else mpfr_add(t, s0, t, MPFR_RNDN);
    if (mpfr_cmp_si(t, -1) <= 0) continue;
    mpfr_log1p(m, t, MPFR_RNDN); mpfr_sub(m, m, t, MPFR_RNDN); mpfr_mul(m, m, a, MPFR_RNDN);
    mpfr_set(v, m, MPFR_RNDN); mpfr_exp(v, v, MPFR_RNDN); mpfr_mul(v, v, w, MPFR_RNDN);
    mpfr_add_ui(t, t, 1, MPFR_RNDN); mpfr_div(v, v, t, MPFR_RNDN);
    mpfr_add(sum, sum, v, MPFR_RNDN);
  }
  mpfr_div_2ui(sum, sum, 6, MPFR_RNDN);
  mpfr_mul(sum, sum, l, MPFR_RNDN); mpfr_mul(sum, sum, a, MPFR_RNDN);
  mpfr_mul(y, sum, c, MPFR_RNDN);
  mpfr_clears(c, s0, l, m, t, u, v, w, s, sum, (mpfr_ptr)0);
}

static double big = 1e5;   /* the integral from this a on */

/* P (q = 0) or Q (q = 1). */
static void both(mpfr_t y, const mpfr_t a, const mpfr_t x, int q) {
  mpfr_t p, e, t;
  mpfr_inits2(PREC, p, e, t, (mpfr_ptr)0);
  int low = mpfr_cmp(x, a) < 0;
  /* the exponent x - a - a log(x/a): from 400 on (and x > 400) the smaller of the two is below 2^-500 */
  mpfr_div(t, x, a, MPFR_RNDN); mpfr_log(t, t, MPFR_RNDN); mpfr_mul(t, t, a, MPFR_RNDN);
  mpfr_sub(e, x, a, MPFR_RNDN); mpfr_sub(e, e, t, MPFR_RNDN);
  if (mpfr_cmp_ui(e, 400) > 0 && (low ? mpfr_cmp_ui(a, 8) >= 0 : mpfr_cmp_ui(x, 400) > 0)) {
    mpfr_set_ui_2exp(p, 1, -500, MPFR_RNDN);
    if (low == q) mpfr_ui_sub(p, 1, p, MPFR_RNDN);
  } else if (mpfr_cmp_d(a, big) < 0) {
    series(p, a, x);
    if (q) mpfr_ui_sub(p, 1, p, MPFR_RNDN);
  } else {
    integral(p, a, x);
    if (low == q) mpfr_ui_sub(p, 1, p, MPFR_RNDN);
  }
  mpfr_set(y, p, MPFR_RNDN);
  mpfr_clears(p, e, t, (mpfr_ptr)0);
}

/* As `both`, for the results of binary64: down to 2^-1074, relative to them. The smaller of the two at an exponent E is e^-E over
   a few powers of a, or about a for a tiny a, so that 1 - P needs as many bits more. */
static void both64(mpfr_t y, const mpfr_t a, const mpfr_t x, int q) {
  mpfr_t e, t;
  mpfr_inits2(200 + (mpfr_get_exp(a) > 0 ? 2 * mpfr_get_exp(a) : 0), e, t, (mpfr_ptr)0);
  int low = mpfr_cmp(x, a) < 0;
  double E, la = (double)mpfr_get_exp(a);
  if (la > 0) {
    mpfr_div(t, x, a, MPFR_RNDN); mpfr_log(t, t, MPFR_RNDN); mpfr_mul(t, t, a, MPFR_RNDN);
    mpfr_sub(e, x, a, MPFR_RNDN); mpfr_sub(e, e, t, MPFR_RNDN);
    E = mpfr_get_d(e, MPFR_RNDN);
  } else E = mpfr_get_d(x, MPFR_RNDN);
  if (E > 800 && (low ? la >= 4 : 1)) {   /* the smaller below 2^-1110 */
    mpfr_set_ui_2exp(y, 1, -1110, MPFR_RNDN);
    if (low == q) mpfr_ui_sub(y, 1, y, MPFR_RNDN);
  } else {
    PREC = 260 + (long)(1.45 * (E > 0 && E < 800 ? E : E > 0 ? 800 : 0)) + (la < 0 ? (long)-la : 0);
    if (mpfr_cmp_d(a, big) < 0) {
      mpfr_t p;
      mpfr_init2(p, PREC);
      series(p, a, x);
      if (q) mpfr_ui_sub(p, 1, p, MPFR_RNDN);
      mpfr_set(y, p, MPFR_RNDN);
      mpfr_clear(p);
    } else {
      integral(y, a, x);
      if (low == q) mpfr_ui_sub(y, 1, y, MPFR_RNDN);
    }
    PREC = 560;
  }
  mpfr_clears(e, t, (mpfr_ptr)0);
}

#endif
