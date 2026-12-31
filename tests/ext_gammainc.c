/* gamma_pf, gamma_qf, gamma_p and gamma_q, P(a, x) = (integral of t^(a-1) e^-t from 0 to x)/Gamma(a) and Q = 1 - P, against MPFR (tests/ext.h). */
#include "ext_gammainc.h"

static void ref_p(mpfr_t y, const mpfr_t a, const mpfr_t x) { both(y, a, x, 0); }
static void ref_q(mpfr_t y, const mpfr_t a, const mpfr_t x) { both(y, a, x, 1); }

/* The two references against each other. */
static void self(void) {
  mpfr_t a, x, y, z;
  mpfr_inits2(200, a, x, y, z, (mpfr_ptr)0);
  for (int i = 0; i < 60; i++) {
    double A = 20000 * (1 + (double)(ext_next() >> 11) * 0x1p-53), X = A + ((double)(ext_next() >> 11) * 0x1p-53 - 0.5) * 30 * sqrt(A);
    mpfr_set_d(a, A, MPFR_RNDN); mpfr_set_d(x, X, MPFR_RNDN);
    big = 1e9; both(y, a, x, X >= A); big = 1; both(z, a, x, X >= A); big = 1e5;
    mpfr_sub(z, z, y, MPFR_RNDN); mpfr_div(z, z, y, MPFR_RNDN);
    ext_n++;
    if (!(fabs(mpfr_get_d(z, MPFR_RNDN)) < 0x1p-90) && ext_nbad++ < 40) printf("BAD reference (%a, %a): %g\n", A, X, mpfr_get_d(z, MPFR_RNDN));
  }
  mpfr_clears(a, x, y, z, (mpfr_ptr)0);
}

/* x within 14 widths sqrt(a) of the mean, a from lo to hi, every exponent alike. */
static void near32(double lo, double hi, long n) {
  mpfr_t a, x, y;
  mpfr_inits2(64, a, x, (mpfr_ptr)0); mpfr_init2(y, 400);
  for (long i = 0; i < n; i++) {
    volatile float A = (float)ext_input(32, 2 * i, lo, hi);
    double r = ((double)(ext_next() >> 11) * 0x1p-53 - 0.5) * (i & 4 ? 28 : 6);
    volatile float X = (float)(A + r * sqrt(A));
    if (i % 16 == 3) X = A; else if (i % 16 == 5) X = nextafterf(A, INFINITY); else if (i % 16 == 7) X = nextafterf(A, 0);
    if (!(X > 0) || !isfinite(X)) continue;
    mpfr_set_d(a, A, MPFR_RNDN); mpfr_set_d(x, X, MPFR_RNDN);
    ref_p(y, a, x);
    EXT_MODES(volatile float w = mathri_gamma_pf_p0(A, X); fesetround(FE_TONEAREST); ext_one("mathri_gamma_pf_p0", 32, 0, ext_m, A, X, w, y))
    ref_q(y, a, x);
    EXT_MODES(volatile float w = mathri_gamma_qf_p0(A, X); fesetround(FE_TONEAREST); ext_one("mathri_gamma_qf_p0", 32, 0, ext_m, A, X, w, y))
  }
  mpfr_clears(a, x, y, (mpfr_ptr)0);
}

#define BOTH(l1, h1, l2, h2, n) \
  EXT2(32, mathri_gamma_pf_p0, ref_p, 0, l1, h1, l2, h2, n); \
  EXT2(32, mathri_gamma_qf_p0, ref_q, 0, l1, h1, l2, h2, n)
#define ENDS(a, x, p) \
  EXT_BITS(mathri_gamma_pf_p0(a, x), p); \
  EXT_BITS(mathri_gamma_qf_p0(a, x), isnan((float)(p)) ? NAN : 1 - (p))

static void f32(void) {
  const float inf = INFINITY, top = 0x1.fffffep127f, sub = 0x1p-149f;
  BOTH(0x1p-149, 1, 0x1p-149, 4, 10000);
  BOTH(0x1p-20, 1, 0.01, 4, 10000);
  BOTH(1, 8, 0x1p-149, 8, 10000);
  BOTH(0x1p-10, 8, 4, 170, 10000);
  BOTH(8, 40, 0.5, 100, 10000);
  BOTH(8, 800, 1, 1500, 10000);
  BOTH(8, 0x1.fffffep127, 0x1p-149, 0x1.fffffep127, 5000);
  BOTH(0x1p-149, 0x1.fffffep127, 0x1p-149, 0x1.fffffep127, 5000);
  near32(8, 100, 10000);
  near32(100, 100000, 3000);
  near32(100000, 0x1p60, 3000);
  near32(0x1p50, 0x1.fffffep127, 500);
  EXT2(32, mathri_gamma_pf_p1, ref_p, 1, 0.01, 90, 0.01, 90, 1000);
  EXT2(32, mathri_gamma_qf_p1, ref_q, 1, 0.01, 90, 0.01, 90, 1000);
  ENDS(1.0f, 0.0f, 0.0f);
  ENDS(sub, -0.0f, 0.0f);
  ENDS(top, 0.0f, 0.0f);
  ENDS(inf, 0.0f, 0.0f);
  ENDS(inf, sub, 0.0f);
  ENDS(inf, top, 0.0f);
  ENDS(0.0f, sub, 1.0f);
  ENDS(-0.0f, top, 1.0f);
  ENDS(0.0f, inf, 1.0f);
  ENDS(sub, inf, 1.0f);
  ENDS(top, inf, 1.0f);
  ENDS(0.0f, 0.0f, NAN);
  ENDS(-0.0f, 0.0f, NAN);
  ENDS(inf, inf, NAN);
  ENDS(-1.5f, 2.0f, NAN);
  ENDS(2.0f, -sub, NAN);
  ENDS(-sub, 0.0f, NAN);
  ENDS(-inf, 2.0f, NAN);
  ENDS(2.0f, -inf, NAN);
  ENDS(NAN, 1.0f, NAN);
  ENDS(0.0f, NAN, NAN);
  /* the SPMD versions run the same program: the same results as the scalar one */
  EXTSAME2_32(mathri_gamma_pf_p0, -0x1.fffffep127, 0x1.fffffep127, -0x1.fffffep127, 0x1.fffffep127, 100000);
  EXTSAME2_32(mathri_gamma_qf_p0, -0x1.fffffep127, 0x1.fffffep127, -0x1.fffffep127, 0x1.fffffep127, 100000);
  EXTSAME2_32(mathri_gamma_pf_p0, 0x1p-149, 0x1.fffffep127, 0x1p-149, 0x1.fffffep127, 100000);
  EXTSAME2_32(mathri_gamma_qf_p0, 0x1p-149, 0x1.fffffep127, 0x1p-149, 0x1.fffffep127, 100000);
  EXTSAME2_32(mathri_gamma_pf_p0, 0.01, 100, 0.01, 100, 100000);
  EXTSAME2_32(mathri_gamma_qf_p0, 0.01, 100, 0.01, 100, 100000);
  for (int i = 0; i < 20000; i++) {
    mathri_f32x8 a, x, p, q;
    for (int k = 0; k < 8; k++) {
      a[k] = (float)ext_input(32, 2 + (long)(ext_next() >> 2), 0x1p-140, i & 1 ? 120 : 0x1p100);
      x[k] = i & 2 ? a[k] * (float)(1 + ((double)(ext_next() >> 11) * 0x1p-52 - 1) * 0.9)
                   : (float)ext_input(32, 2 + (long)(ext_next() >> 2), i % 16 ? 0x1p-140 : -10, 120);
    }
    p = mathri_gamma_pf_p0_x8(a, x);
    q = mathri_gamma_qf_p0_x8(a, x);
    for (int k = 0; k < 8; k++) {
      float v = mathri_gamma_pf_p0(a[k], x[k]), w = mathri_gamma_qf_p0(a[k], x[k]);
      ext_n++;
      if (!((isnan(v) ? isnan(p[k]) : ext_b32(v) == ext_b32(p[k])) && (isnan(w) ? isnan(q[k]) : ext_b32(w) == ext_b32(q[k]))) && ext_nbad++ < 40)
        printf("BAD x8: (%a, %a) gives %a, %a, want %a, %a\n", a[k], x[k], p[k], q[k], v, w);
    }
  }
}

/* The errors in RN, for the report: for P and Q, with a below 1, below 16, and above. */
static double worst[2][3], worst_a[2][3], worst_x[2][3];
static void one64(double a, double x) {
  mpfr_t u, v, y, d;
  if (!(a > 0 && x > 0 && isfinite(a) && isfinite(x))) return;
  mpfr_inits2(64, u, v, (mpfr_ptr)0); mpfr_init2(y, 2400); mpfr_init2(d, 300);
  mpfr_set_d(u, a, MPFR_RNDN); mpfr_set_d(v, x, MPFR_RNDN);
  volatile double A = a, X = x;
  for (int q = 0; q < 2; q++) {
    both64(y, u, v, q);
    EXT_MODES(volatile double w = q ? mathri_gamma_q_p3(A, X) : mathri_gamma_p_p3(A, X); fesetround(FE_TONEAREST);
              ext_one(q ? "mathri_gamma_q_p3" : "mathri_gamma_p_p3", 64, 3, ext_m, a, x, w, y);
              if (ext_m == 0) {
                long e = mpfr_get_exp(y) - 53 < -1074 ? -1074 : (long)mpfr_get_exp(y) - 53;
                mpfr_sub_d(d, y, w, MPFR_RNDN); mpfr_div_2si(d, d, e, MPFR_RNDN);
                double r = fabs(mpfr_get_d(d, MPFR_RNDA)); int k = a < 1 ? 0 : a < 16 ? 1 : 2;
                if (r > worst[q][k]) { worst[q][k] = r; worst_a[q][k] = a; worst_x[q][k] = x; }
              })
  }
  mpfr_clears(u, v, y, d, (mpfr_ptr)0);
}
static double unif(double lo, double hi) { return lo + (hi - lo) * ((double)(ext_next() >> 11) * 0x1p-53); }
static double pow2(double lo, double hi) { return exp2(unif(lo, hi)); }
static double subn(void) {
  switch (ext_next() % 6) {
    case 0: return 0x1p-1074;
    case 1: return 0x1p-1073;
    case 2: return 0x1p-1022;
    case 3: return 0x0.fffffffffffffp-1022;
    case 4: return ext_f64(1 + ext_next() % 0xfffffffffffffu);
    default: return pow2(-1022, -900);
  }
}
#define ENDS64(a, x, p) \
  EXT_BITS(mathri_gamma_p_p3(a, x), p); \
  EXT_BITS(mathri_gamma_q_p3(a, x), isnan((double)(p)) ? NAN : 1 - (p))

static void f64(void) {
  const double inf = INFINITY, top = 0x1.fffffffffffffp1023, sub = 0x1p-1074, lim = 0x1p-460;
  for (int i = 0; i < 20000; i++) {   /* by x/a, for a up to 2^12 */
    double a = pow2(0, i % 3 ? 12 : 5);
    switch (i % 4) {
      case 0: one64(a, a * unif(0.2, 4.05)); break;
      case 1: one64(a, a * unif(0.001, 0.5)); break;
      case 2: one64(a, a * 4 * pow2(0, 4)); break;
      default: one64(a, fabs(a + unif(-6, 6) * sqrt(a)) + 1e-3);
    }
  }
  for (int i = 0; i < 4000; i++) {    /* x = a and next to it */
    static const long k[8] = {0, 1, -1, 2, -3, 1024, -1048576, 1L << 27};
    double a = i < 200 ? 1 + i / 8 : pow2(0, 11);
    one64(a, a + (double)k[i % 8] * (nextafter(a, inf) - a));
  }
  for (int i = 0; i < 20000; i++) {   /* a < 1 */
    double a = i % 2 ? unif(0, 1) : pow2(i % 4 ? -60 : -500, 0);
    double x[5] = {unif(0, 1), pow2(-900, 0), unif(1, 12), pow2(0, 9.6), 1};
    one64(a, x[i % 5]);
  }
  for (int i = 0; i < 4000; i++)      /* a < 1 and a tiny Q, to its underflow */
    one64(i & 1 ? unif(0, 1) : i & 2 ? pow2(-60, 0) : pow2(-1074, -400), i % 3 ? unif(20, 760) : pow2(-60, 3));
  for (int i = 0; i < 6000; i++) {    /* the bounds of the rows and of the parts */
    static const double b[8] = {1, 2, 4, 8, 16, 1, 1, 16}, c[8] = {0.25, 0.5, 1, 4, 0.5, 4, 1, 0.25};
    double a = b[ext_next() % 8] * (1 + unif(-1, 1) * (i & 1 ? 0x1p-50 : 0x1p-8)), r = c[ext_next() % 8] * (1 + unif(-1, 1) * (i & 2 ? 0x1p-50 : 0x1p-8));
    one64(a, i & 4 ? r : a * r);
  }
  for (int i = 0; i < 1500; i++) {    /* large a, x within 38 widths */
    double a = i % 3 ? pow2(12, 100) : pow2(100, 1023);
    one64(a, a + (i % 8 ? unif(-38, 38) : 0) * sqrt(a));
  }
  for (int i = 0; i < 300; i++) {     /* the ends of the range */
    one64(pow2(-3, .1), subn()); one64(unif(1, 1.06), subn()); one64(unif(1, 3.2), pow2(-480, -300)); one64(unif(.9, 2.9), pow2(-470, -450));
    one64(subn(), pow2(-3, 9)); one64(subn(), unif(0, 2)); one64(subn(), subn()); one64(pow2(-470, -450), pow2(-3, 9));
    one64(pow2(-470, -450), pow2(-600, 2)); one64(pow2(-780, -760), pow2(-9, 9)); one64(pow2(-60, 1), pow2(-1074, 2)); one64(unif(1, 40), unif(600, 820));
  }
  static const double e[6] = {497.9, 498, 498.01, 499, 1000, 1023.9};
  for (int i = 0; i < 6; i++) {
    double a = exp2(e[i]), x[7] = {a, nextafter(a, 0), nextafter(a, inf), a / 2, 1, sub, lim};
    for (int j = 0; j < 7; j++) { one64(a, x[j]); one64(x[j], a); }
  }
  one64(lim, 1); one64(nextafter(lim, 0), 1); one64(1, lim); one64(1, nextafter(lim, 0)); one64(3, nextafter(lim, 0)); one64(2.9999, nextafter(lim, 0));
  one64(top, top); one64(top, sub); one64(sub, top); one64(sub, sub);
  static const char *const nm[3] = {"a < 1", "1 <= a < 16", "a >= 16"};
  for (int q = 0; q < 2; q++) for (int k = 0; k < 3; k++)
    printf("gamma_%c_p3 in RN, %s: worst %.4f ulp at (%a, %a)\n", q ? 'q' : 'p', nm[k], worst[q][k], worst_a[q][k], worst_x[q][k]);
  ENDS64(1.0, 0.0, 0.0); ENDS64(sub, -0.0, 0.0); ENDS64(top, 0.0, 0.0); ENDS64(inf, 0.0, 0.0); ENDS64(inf, sub, 0.0); ENDS64(inf, top, 0.0);
  ENDS64(0.0, sub, 1.0); ENDS64(-0.0, top, 1.0); ENDS64(0.0, inf, 1.0); ENDS64(sub, inf, 1.0); ENDS64(top, inf, 1.0);
  ENDS64(0.0, 0.0, NAN); ENDS64(-0.0, 0.0, NAN); ENDS64(inf, inf, NAN); ENDS64(-1.5, 2.0, NAN); ENDS64(2.0, -sub, NAN); ENDS64(-sub, 0.0, NAN);
  ENDS64(-inf, 2.0, NAN); ENDS64(2.0, -inf, NAN); ENDS64(NAN, 1.0, NAN); ENDS64(0.0, NAN, NAN);
#define SAME64(l1, h1, l2, h2, n) EXTSAME2_64(mathri_gamma_p_p3, l1, h1, l2, h2, n); EXTSAME2_64(mathri_gamma_q_p3, l1, h1, l2, h2, n)
  SAME64(-top, top, -top, top, 50000);
  SAME64(sub, top, sub, top, 50000);
  SAME64(0.01, 100, 0.01, 100, 100000);
  SAME64(0x1p-20, 1, 0x1p-20, 8, 50000);
}

int main(void) {
  self();
  f32();
  f64();
  return ext_done();
}
