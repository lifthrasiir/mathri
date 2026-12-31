/* gamma_p_inv and gamma_q_inv, the x with P(a, x) = p or Q(a, x) = p, against MPFR (tests/ext.h). */
#include "ext_gammainc.h"

/* log of the root, by Newton's method on the logarithm of the smaller of P and Q as a function of log x; from w, or for a
   large a or w = 0 from the normal distribution, beyond the root. There is one root, and where the last step is not small the answer is -1, which no result agrees with. */
static void root(mpfr_t y, const mpfr_t a, const mpfr_t p, int q, double w) {
  mpfr_t m, l, x, f, d, t, lg, v;
  long ea = mpfr_get_exp(a) > 0 ? mpfr_get_exp(a) : -mpfr_get_exp(a), P = 500 + 2 * ea;
  mpfr_inits2(P, m, l, x, f, d, t, lg, v, (mpfr_ptr)0);
  /* where 1 - p has few digits left the given one is kept: v is the given value, of P or of Q as q says */
  mpfr_set(v, p, MPFR_RNDN);
  mpfr_add_ui(t, a, 1, MPFR_RNDN);
  mpfr_lngamma(lg, t, MPFR_RNDN);                                     /* log Gamma(a+1) */
  if (q) mpfr_ui_sub(t, 1, v, MPFR_RNDN); else mpfr_set(t, v, MPFR_RNDN);
  mpfr_log(l, t, MPFR_RNDN); mpfr_add(l, l, lg, MPFR_RNDN); mpfr_div(l, l, a, MPFR_RNDN);
  if (mpfr_cmp_si(l, -300) < 0) {                                    /* x = (P Gamma(a+1))^(1/a) (1 + O(x)) */
    if (mpfr_cmp_si(l, -100000) < 0) mpfr_set_si(l, -100000, MPFR_RNDN);
    mpfr_exp(y, l, MPFR_RNDN);
  } else {
    int ok = 0, s = mpfr_cmp_d(v, 0.5) > 0 ? !q : q;                 /* the smaller of the two, m */
    if (s == q) mpfr_set(m, v, MPFR_RNDN); else mpfr_ui_sub(m, 1, v, MPFR_RNDN);
    if (mpfr_get_exp(a) < 60 && w > 0 && isfinite(w)) mpfr_set_d(x, w, MPFR_RNDN);
    else {
      mpfr_log(t, m, MPFR_RNDN); mpfr_mul_si(t, t, -2, MPFR_RNDN); mpfr_mul(t, t, a, MPFR_RNDN); mpfr_sqrt(t, t, MPFR_RNDN);
      if (s) mpfr_add(x, a, t, MPFR_RNDN); else mpfr_sub(x, a, t, MPFR_RNDN);
    }
    mpfr_log(l, x, MPFR_RNDN);
    for (int i = 0; i < 30 && !ok; i++) {
      mpfr_exp(x, l, MPFR_RNDN);
      both64(f, a, x, s);
      mpfr_mul(d, a, l, MPFR_RNDN); mpfr_sub(d, d, x, MPFR_RNDN); mpfr_sub(d, d, lg, MPFR_RNDN);
      mpfr_exp(d, d, MPFR_RNDN); mpfr_mul(d, d, a, MPFR_RNDN); mpfr_div(d, d, f, MPFR_RNDN);        /* |d log F/d log x| */
      mpfr_div(t, f, m, MPFR_RNDN); mpfr_log(t, t, MPFR_RNDN); mpfr_div(t, t, d, MPFR_RNDN);
      if (s) mpfr_add(l, l, t, MPFR_RNDN); else mpfr_sub(l, l, t, MPFR_RNDN);
      ok = mpfr_zero_p(t) || (mpfr_number_p(t) && mpfr_get_exp(t) < -44 - (mpfr_cmp_ui(a, 1) > 0 ? ea / 2 : 0));   /* against the width 1/sqrt(a); the next is about its square */
    }
    if (ok) mpfr_exp(y, l, MPFR_RNDN); else mpfr_set_si(y, -1, MPFR_RNDN);
  }
  mpfr_clears(m, l, x, f, d, t, lg, v, (mpfr_ptr)0);
}

/* The errors in RN, for the report: for P and Q, with a below 1, below 16, and above. */
static double worst[2][3], worst_a[2][3], worst_p[2][3];
static void one(double a, double p, int q) {
  mpfr_t u, v, y, d;
  if (!(a > 0 && p > 0 && p < 1 && isfinite(a))) return;
  mpfr_inits2(64, u, v, (mpfr_ptr)0); mpfr_init2(y, 400); mpfr_init2(d, 300);
  mpfr_set_d(u, a, MPFR_RNDN); mpfr_set_d(v, p, MPFR_RNDN);
  volatile double A = a, X = p;
  double s = q ? mathri_gamma_q_inv_p2(a, p) : mathri_gamma_p_inv_p2(a, p);
  root(y, u, v, q, s);
  EXT_MODES(volatile double w = q ? mathri_gamma_q_inv_p2(A, X) : mathri_gamma_p_inv_p2(A, X); fesetround(FE_TONEAREST);
            ext_one(q ? "mathri_gamma_q_inv_p2" : "mathri_gamma_p_inv_p2", 64, 2, ext_m, a, p, w, y);
            if (ext_m == 0) {
              long e = mpfr_get_exp(y) - 53 < -1074 ? -1074 : (long)mpfr_get_exp(y) - 53;
              mpfr_sub_d(d, y, w, MPFR_RNDN); mpfr_div_2si(d, d, e, MPFR_RNDN);
              double r = fabs(mpfr_get_d(d, MPFR_RNDA)); int k = a < 1 ? 0 : a < 16 ? 1 : 2;
              if (r > worst[q][k]) { worst[q][k] = r; worst_a[q][k] = a; worst_p[q][k] = p; }
            })
  mpfr_clears(u, v, y, d, (mpfr_ptr)0);
}
static double unif(double lo, double hi) { return lo + (hi - lo) * ((double)(ext_next() >> 11) * 0x1p-53); }
static double pow2(double lo, double hi) { return exp2(unif(lo, hi)); }
/* a given value: uniform, small, very small, near 1, about a (the Q of a small a) or near a bound of the paths */
static double val(double a) {
  switch (ext_next() % 7) {
    case 0: return unif(0, 1);
    case 1: return pow2(-30, 0);
    case 2: return pow2(-1074, 0);
    case 3: return 1 - pow2(-53, -1);
    case 4: return a < 1 ? a * pow2(-12, 5) : pow2(-300, 0);
    case 5: return a < 1 ? exp(-a * pow2(-3, 9.6)) : pow2(-4, 0);
    default: return ext_f64(0x3fe0000000000000u + ext_next() % 9 - 4);
  }
}
static void range(double lo, double hi, long n) { for (long i = 0; i < n; i++) { double a = pow2(lo, hi); one(a, val(a), (int)(i & 1)); } }

#define ENDS(a, p, x, y) \
  EXT_BITS(mathri_gamma_p_inv_p2(a, p), x); \
  EXT_BITS(mathri_gamma_q_inv_p2(a, p), y)

int main(void) {
  const double inf = INFINITY, top = 0x1.fffffffffffffp1023, sub = 0x1p-1074, one_ = 0x1.fffffffffffffp-1;
  big = 3000;
  range(-1074, -900, 1200); range(-780, -760, 400); range(-470, -450, 400); range(-900, -45, 1500); range(-45, -30, 1500);
  range(-30, -8, 2000); range(-8, 0, 6000);
  range(0, 1, 2500); range(1, 2, 2000); range(2, 3, 2000); range(3, 4, 2000); range(4, 7, 2000); range(7, 11, 800);
  range(11, 40, 400); range(40, 84, 200); range(83.9, 84.1, 60); range(84, 114, 100); range(113.9, 114.1, 40); range(114, 1023.9, 40);
  for (int i = 0; i < 12; i++) {
    const double a[12] = {1, 2, 4, 8, 16, 0x1p84, 0x1p-460, 0x1p-770, 0x1p-40, 0x1p-30, 3000, 0x1p114};
    for (int k = 0; k < 4; k++) for (int q = 0; q < 2; q++) { one(a[i], val(a[i]), q); one(nextafter(a[i], 0), val(a[i]), q); }
    for (int q = 0; q < 2; q++) { one(a[i], sub, q); one(a[i], one_, q); one(a[i], 0.5, q); }
  }
  for (int q = 0; q < 2; q++) { one(sub, sub, q); one(sub, one_, q); one(sub, 0.5, q); one(top, sub, q); one(top, one_, q); one(top, 0.5, q); }
  for (int q = 0; q < 2; q++) for (int k = 0; k < 3; k++) if (worst[q][k])
    printf("%s, a %s: at most %.3f ulp, at (%a, %a)\n", q ? "gamma_q_inv" : "gamma_p_inv", k == 0 ? "< 1" : k == 1 ? "in [1, 16)" : ">= 16", worst[q][k],
           worst_a[q][k], worst_p[q][k]);
  for (int i = 0; i < 4; i++) {
    const double a[4] = {sub, 0.75, 20.0, top};
    ENDS(a[i], 0.0, 0.0, inf); ENDS(a[i], -0.0, 0.0, inf); ENDS(a[i], 1.0, inf, 0.0); ENDS(a[i], 0x1.0000000000001p0, NAN, NAN);
    ENDS(a[i], -sub, NAN, NAN); ENDS(a[i], -1.0, NAN, NAN); ENDS(a[i], inf, NAN, NAN); ENDS(a[i], -inf, NAN, NAN); ENDS(a[i], NAN, NAN, NAN);
  }
  for (int i = 0; i < 7; i++) {
    const double a[7] = {0.0, -0.0, -sub, -2.0, inf, -inf, NAN};
    ENDS(a[i], 0.5, NAN, NAN); ENDS(a[i], 0.0, NAN, NAN); ENDS(a[i], 1.0, NAN, NAN); ENDS(a[i], NAN, NAN, NAN);
  }
  /* the SPMD versions run the same program: the same results as the scalar one */
#define SAME(l1, h1, l2, h2, n) EXTSAME2_64(mathri_gamma_p_inv_p2, l1, h1, l2, h2, n); EXTSAME2_64(mathri_gamma_q_inv_p2, l1, h1, l2, h2, n)
  SAME(-top, top, -top, top, 20000);
  SAME(sub, top, sub, one_, 20000);
  SAME(0.01, 100, sub, one_, 50000);
  SAME(0.01, 2, 0.001, one_, 50000);
  return ext_done();
}
