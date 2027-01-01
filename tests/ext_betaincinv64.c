/* betainc_reg_inv and betaincc_reg_inv, the x with I_x(a, b) = p or 1 - I_x(a, b) = p, against MPFR (tests/ext_betainc_reg_ref.h): the function
   at the two ends of the interval that a result within 8 ulp leaves for the root must have p between them. */
#include "ext_betainc_reg_ref.h"

/* From 2^lo to 2^hi, every exponent alike. */
static double lu(double lo, double hi) { return exp2(lo + unif() * (hi - lo)); }

static mpfr_t A_, B_, X_, V_, D_;
/* The sign of x less the root, x that of X_: 1 - I_x(a, b) is taken as I_(1-x)(b, a). */
static int side(int c, double a, double b, double p) {
  if (mpfr_sgn(X_) <= 0) return -1;
  if (mpfr_cmp_ui(X_, 1) >= 0) return 1;
  mpfr_set_d(A_, a, MPFR_RNDN); mpfr_set_d(B_, b, MPFR_RNDN);
  if (!c) { bi_ref(V_, A_, B_, X_); return mpfr_cmp_d(V_, p); }
  mpfr_ui_sub(D_, 1, X_, MPFR_RNDN);
  bi_ref(V_, B_, A_, D_);
  return -mpfr_cmp_d(V_, p);
}
/* Whether the root is within e ulp of y; the ulp is that of the root, half as large below a power of two. */
static int within(int c, double a, double b, double p, double y, double e) {
  if (!(y >= 0 && y <= 1)) return 0;
  int k; double m = frexp(y, &k);
  double u = y < 0x1p-1022 ? 0x1p-1074 : ldexp(1, k - 53), l = m == 0.5 && y > 0x1p-1022 ? u / 2 : u;
  mpfr_set_d(X_, l, MPFR_RNDN); mpfr_mul_d(X_, X_, -e, MPFR_RNDN); mpfr_add_d(X_, X_, y, MPFR_RNDN);
  if (side(c, a, b, p) > 0) return 0;
  mpfr_set_d(X_, u, MPFR_RNDN); mpfr_mul_d(X_, X_, e, MPFR_RNDN); mpfr_add_d(X_, X_, y, MPFR_RNDN);
  return side(c, a, b, p) >= 0;
}

static long over; /* roots farther than 1.5 ulp, to nearest */
static void one(double a, double b, double p) {
  if (!(a > 0 && b > 0 && p > 0 && p < 1) || !isfinite(a) || !isfinite(b)) return;
  volatile double A = a, B = b, P = p;
  for (int c = 0; c < 2; c++) {
    double last = -1;
    EXT_MODES(volatile double y = c ? mathri_betaincc_reg_inv_p3(A, B, P) : mathri_betainc_reg_inv_p3(A, B, P); fesetround(FE_TONEAREST);
      ext_n++;
      if (y != last) {
        if (!within(c, a, b, p, y, 8) && ext_nbad++ < 40) printf("BAD betainc%s_reg_inv_p3 %s: (%a, %a, %a) gives %a\n", c ? "c" : "", ext_mname[ext_m], a, b, p, y);
        if (ext_m == 0 && !within(c, a, b, p, y, 1.5) && over++ < 8) printf("over 1.5 ulp: betainc%s (%a, %a, %a) gives %a\n", c ? "c" : "", a, b, p, y);
        last = y; })
  }
}

/* a and b log-uniform in their exponents; p uniform, log-uniform towards 0 or 1, and near the mean's. */
static void box(double la, double ha, double lb, double hb, long n) {
  for (long i = 0; i < n; i++) {
    double a = lu(la, ha), b = lu(lb, hb), p;
    if (i % 6 == 1) { double t = a * lu(-2, 2); if (log2(t) >= lb && log2(t) <= hb) b = t; }
    switch (ext_next() % 6) {
      case 0: p = lu(-1074, 0); break;
      case 1: p = lu(-60, 0); break;
      case 2: p = unif(); break;
      case 3: p = 1 - lu(-53, 0); break;
      case 4: p = b / (a + b) * (1 + (unif() - 0.5) * lu(-40, 0)); break;
      default: p = lu(-10, 0);
    }
    one(a, b, p);
  }
}

/* p = I_x(a, b) or 1 - I for x log-uniform down to 2^-40 over the mean's scale. */
static void back(double la, double ha, double lb, double hb, long n) {
  for (long i = 0; i < n; i++) {
    double a = lu(la, ha), b = lu(lb, hb), x = lu(-40, 0) * 4 / (a + b);
    if (!(x < 0.9)) x = unif();
    if (!(x > 0)) continue;
    mpfr_set_d(A_, a, MPFR_RNDN); mpfr_set_d(B_, b, MPFR_RNDN); mpfr_set_d(X_, x, MPFR_RNDN);
    bi_ref(V_, A_, B_, X_);
    if (i & 1) mpfr_ui_sub(V_, 1, V_, MPFR_RNDN);
    one(a, b, mpfr_get_d(V_, MPFR_RNDN));
  }
}

/* Both parameters below 2^-100, where bi_ref has too few digits: log(x/(1-x)) = (a I - b (1 - I))/(a b) but for a term of the order of (a + b) t^2.
   a = f b^2 or so for p = a/b, and p next to b/(a+b), so that the root is neither 0 nor 1. */
static void small_one(double a, double b, double p) {
  if (!(a > 0 && b > 0 && p > 0 && p < 1 && a < 0x1p-100 && b < 0x1p-100)) return;
  mpfr_t t, u, r; mpfr_inits2(6000, t, u, r, (mpfr_ptr)0);
  volatile double A = a, B = b, P = p;
  for (int c = 0; c < 2; c++) {
    mpfr_set_d(t, p, MPFR_RNDN); mpfr_ui_sub(u, 1, t, MPFR_RNDN); if (c) mpfr_swap(t, u);
    mpfr_mul_d(t, t, a, MPFR_RNDN); mpfr_mul_d(u, u, b, MPFR_RNDN); mpfr_sub(t, t, u, MPFR_RNDN); mpfr_div_d(t, t, a, MPFR_RNDN); mpfr_div_d(t, t, b, MPFR_RNDN);
    if (mpfr_cmp_d(t, 800) > 0) mpfr_set_d(t, 800, MPFR_RNDN); if (mpfr_cmp_d(t, -800) < 0) mpfr_set_d(t, -800, MPFR_RNDN);
    mpfr_set_prec(r, 300); mpfr_neg(r, t, MPFR_RNDN); mpfr_exp(r, r, MPFR_RNDN); mpfr_add_ui(r, r, 1, MPFR_RNDN); mpfr_ui_div(r, 1, r, MPFR_RNDN);
    double w = mpfr_get_d(r, MPFR_RNDN), e = w < 0x1p-1022 ? 0x1p-1074 : ldexp(1, ilogb(w) - 52);
    EXT_MODES(volatile double y = c ? mathri_betaincc_reg_inv_p3(A, B, P) : mathri_betainc_reg_inv_p3(A, B, P); fesetround(FE_TONEAREST);
      ext_n++;
      if (!(fabs(y - w) <= 8 * e) && ext_nbad++ < 40) printf("BAD betainc%s_reg_inv_p3 %s: (%a, %a, %a) gives %a, not %a\n", c ? "c" : "", ext_mname[ext_m], a, b, p, y, w))
  }
  mpfr_clears(t, u, r, (mpfr_ptr)0);
}
static void small(long n) {
  for (long i = 0; i < n; i++) {
    double b = i & 1 ? lu(-536, -100) : ldexp(1, -101 - (int)(ext_next() % 430)), f = i & 2 ? lu(-3, 9) : (double)(1 + ext_next() % 64) / 8, a = f * b * b;
    small_one(a, b, a / b); small_one(b, a, a / b);
    a = lu(-1074, -100); b = lu(-1074, -100); small_one(a, b, b / (a + b)); small_one(a, b, a / (a + b)); small_one(a, b, unif());
    b = a; small_one(a, b, 0.5); small_one(a, b, 0.5 + 0x1p-53); small_one(a, b, 0.5 - 0x1p-54);
    a = lu(-130, -100); b = lu(-130, -100); small_one(a, b, b / (a + b)); small_one(a, b, nextafter(a / (a + b), 0));
  }
}

#define SAME3L(L, fn, l1, h1, l2, h2, l3, h3, n) do { \
    for (long i = 0; i < (n); i += L) { \
      mathri_f64x##L a, b, x, y; volatile double w[L], p[L], q[L], r[L]; \
      for (int k = 0; k < L; k++) { \
        a[k] = p[k] = ext_input(64, 2 + (long)(ext_next() >> 2), l1, h1); \
        b[k] = q[k] = ext_input(64, 2 + (long)(ext_next() >> 2), l2, h2); \
        x[k] = r[k] = ext_input(64, 2 + (long)(ext_next() >> 2), l3, h3); } \
      EXT_MODES(y = fn##_x##L(a, b, x); for (int k = 0; k < L; k++) w[k] = fn(p[k], q[k], r[k]); \
        fesetround(FE_TONEAREST); for (int k = 0; k < L; k++) ext_same(#fn, L, ext_m, p[k], r[k], y[k], w[k])) \
    } \
  } while (0)
#define SAME3F(fn, l1, h1, l2, h2, l3, h3, n) SAME3L(2, fn, l1, h1, l2, h2, l3, h3, n); SAME3L(4, fn, l1, h1, l2, h2, l3, h3, n); SAME3L(8, fn, l1, h1, l2, h2, l3, h3, n)
#define SAME3(l1, h1, l2, h2, l3, h3, n) \
  SAME3F(mathri_betainc_reg_inv_p3, l1, h1, l2, h2, l3, h3, n); SAME3F(mathri_betaincc_reg_inv_p3, l1, h1, l2, h2, l3, h3, n)
/* The SPMD versions run the same program: the same results as the scalar one. */
static void same(void) {
  const double top = 0x1.fffffffffffffp1023, sub = 0x1p-1074, one_ = 0x1.fffffffffffffp-1;
  SAME3(-top, top, -top, top, -2, 2, 20000);
  SAME3(sub, top, sub, top, sub, one_, 20000);
  SAME3(0.01, 100, 0.01, 100, 0.001, 0.999, 20000);
  SAME3(6, 1000, 6, 1000, 0.001, 0.999, 20000);
}

static void ends(void) {
  const double inf = INFINITY, top = 0x1.fffffffffffffp1023, sub = 0x1p-1074, ok[] = {sub, 0.75, 20.0, top}, no[] = {0.0, -0.0, -sub, -2.0, inf, -inf, NAN};
#define E(a, b, p, x, y) do { EXT_BITS(mathri_betainc_reg_inv_p3(a, b, p), x); EXT_BITS(mathri_betaincc_reg_inv_p3(a, b, p), y); } while (0)
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) {
    E(ok[i], ok[j], 0.0, 0.0, 1.0); E(ok[i], ok[j], -0.0, 0.0, 1.0); E(ok[i], ok[j], 1.0, 1.0, 0.0);
    E(ok[i], ok[j], 0x1.0000000000001p0, NAN, NAN); E(ok[i], ok[j], -sub, NAN, NAN); E(ok[i], ok[j], inf, NAN, NAN); E(ok[i], ok[j], -inf, NAN, NAN);
    E(ok[i], ok[j], NAN, NAN, NAN);
  }
  for (int i = 0; i < 7; i++) for (int j = 0; j < 4; j++) for (int k = 0; k < 3; k++) {
    E(no[i], ok[j], k * 0.5, NAN, NAN); E(ok[j], no[i], k * 0.5, NAN, NAN); E(no[i], no[j], k * 0.5, NAN, NAN);
  }
}

#ifndef SCALE
#define SCALE 1
#endif
int main(int argc, char **argv) {
  static const double R[][4] = {{0, 3, 0, 3}, {0, 3, 3, 20}, {3, 10, 3, 10}, {-20, 0, -20, 3}, {-20, 0, 3, 40}, {0, 1, 3, 90}, {10, 60, 10, 60}, {0, 8, 20, 90},
    {60, 122, 60, 122}, {-170, 0, -170, 3}, {-1074, 0, -1074, 0}, {-1074, 0, 0, 1024}, {-4, 3, 60, 1024}, {3, 120, 200, 1024}, {-1074, 1024, -1074, 1024}, {0, 0.2, 3, 90}};
  mpfr_inits2(1200, A_, B_, X_, V_, D_, (mpfr_ptr)0);
  bi_self(10);
  int one_ = argc > 1 ? atoi(argv[1]) : -1; /* one box alone, for runs side by side */
  for (long i = 0; i < 1000003L * (one_ + 1); i++) ext_next();
  if (one_ <= 0) { ends(); small(1000 * SCALE); same(); }
  for (int m = 0; m < 16; m++) if (one_ < 0 || m == one_) { box(R[m][0], R[m][1], R[m][2], R[m][3], 300 * SCALE); box(R[m][2], R[m][3], R[m][0], R[m][1], 200 * SCALE); }
  for (int m = 0; m < 10; m++) if (one_ < 0 || m == one_) { back(R[m][0], R[m][1], R[m][2], R[m][3], 200 * SCALE); back(R[m][2], R[m][3], R[m][0], R[m][1], 100 * SCALE); }
  printf("to nearest: %ld roots farther than 1.5 ulp\n", over);
  return ext_done();
}
