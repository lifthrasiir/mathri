/* ellint_3f_p0k(k, nu, phi) against MPFR (tests/ext.h). With phi = j pi + r, |r| <= pi/2, Pi(phi) = 2j Pi(pi/2) + Pi(r), and
 * Pi(r) by Carlson's duplication (DLMF 19.25.14, 19.36.1, 19.36.2), where 1 - nu sin^2 r > 0:
 *   Pi(r) = s RF(c^2, 1 - m s^2, 1) + nu s^3/3 RJ(c^2, 1 - m s^2, 1, 1 - nu s^2);
 * past the pole by DLMF 19.7.8, Pi(nu) = F - Pi(m/nu) + a term of logarithms, the principal value.
 * `self` compares all of it with sums over the definition.
 *
 * The promise is an error of at most ulp(Pi) + 2^-24 D. The test asks for more: D = |phi dPi/dphi| alone, and D = 0 where the
 * theorem `p0_ulp` says so. */
#include "ext.h"
#include <float.h>
#include <math.h>

static mpfr_t cD;   /* D of the last reference, and its phi */
static double cphi;
static double worst[2]; /* of the errors over their bound, without D and with */
static void one(const char *name, int m, double a, double b, double y, const mpfr_t v) {
  ext_n++;
  double want = mpfr_get_flt(v, MPFR_RNDN), err = 0;
  int ok;
  if (mpfr_nan_p(v)) ok = isnan(y);
  else if (mpfr_inf_p(v)) ok = y == want;
  else if (isnan(y)) ok = 0;
  else {
    mpfr_t d, u;
    mpfr_inits2(320, d, u, (mpfr_ptr)0);
    long e = mpfr_zero_p(v) ? -149 : (long)mpfr_get_exp(v) - 24;
    mpfr_set_ui_2exp(u, 1, e < -149 ? -149 : e, MPFR_RNDN);
    mpfr_mul_2si(d, cD, -24, MPFR_RNDN); mpfr_add(u, u, d, MPFR_RNDN);
    if (isinf(y)) { mpfr_abs(d, v, MPFR_RNDN); mpfr_add(d, d, u, MPFR_RNDN); ok = (y < 0) == (mpfr_sgn(v) < 0) && mpfr_cmp_d(d, 0x1.fffffep127) > 0; }
    else {
      mpfr_sub_d(d, v, y, MPFR_RNDN); mpfr_div(d, d, u, MPFR_RNDN);
      err = fabs(mpfr_get_d(d, MPFR_RNDA)); ok = err <= 1;
      double *w = &worst[!mpfr_zero_p(cD)];
      if (err > *w) *w = err;
    }
    mpfr_clears(d, u, (mpfr_ptr)0);
  }
  if (!ok && ext_nbad++ < 40) printf("BAD %s %s: (%a, %a, %a) gives %a, want %a (%.4g of the bound)\n", name, ext_mname[m], a, b, cphi, y, want, err);
}
#define ext_one(name, bits, acc, m, a, b, y, v) one(name, m, a, b, y, v)

#define P 700
#define Q 256 /* after the reduction */
/* RC(x, y), y != 0; for y < 0 the principal value */
static void rc(mpfr_t z, const mpfr_t x, const mpfr_t y) {
  mpfr_t a, b, d, t;
  mpfr_inits2(Q, a, b, d, t, (mpfr_ptr)0);
  if (mpfr_sgn(y) < 0) { mpfr_sub(a, x, y, MPFR_RNDN); mpfr_neg(b, y, MPFR_RNDN); mpfr_div(t, x, a, MPFR_RNDN); mpfr_sqrt(t, t, MPFR_RNDN); }
  else { mpfr_set(a, x, MPFR_RNDN); mpfr_set(b, y, MPFR_RNDN); mpfr_set_ui(t, 1, MPFR_RNDN); }
  mpfr_sub(d, b, a, MPFR_RNDN);
  if (mpfr_zero_p(d)) mpfr_rec_sqrt(z, a, MPFR_RNDN);
  else if (mpfr_sgn(d) > 0) { /* atan(sqrt(d/a))/sqrt(d) */
    mpfr_sqrt(d, d, MPFR_RNDN); mpfr_sqrt(a, a, MPFR_RNDN); mpfr_atan2(a, d, a, MPFR_RNDN); mpfr_div(z, a, d, MPFR_RNDN);
  } else { /* asinh(sqrt(-d/b))/sqrt(-d) */
    mpfr_neg(d, d, MPFR_RNDN); mpfr_div(b, d, b, MPFR_RNDN); mpfr_sqrt(b, b, MPFR_RNDN); mpfr_asinh(b, b, MPFR_RNDN);
    mpfr_sqrt(d, d, MPFR_RNDN); mpfr_div(z, b, d, MPFR_RNDN);
  }
  mpfr_mul(z, z, t, MPFR_RNDN);
  mpfr_clears(a, b, d, t, (mpfr_ptr)0);
}
/* f = RF(x, y, 1), j = RJ(x, y, 1, p), p > 0, to about 2^-80 */
static void rfj(mpfr_t f, mpfr_t j, const mpfr_t x0, const mpfr_t y0, const mpfr_t p0) {
  mpfr_t x, y, z, p, l, a, b, s, t, u, v, e, f4;
  mpfr_inits2(Q, x, y, z, p, l, a, b, s, t, u, v, e, f4, (mpfr_ptr)0);
  mpfr_set(x, x0, MPFR_RNDN); mpfr_set(y, y0, MPFR_RNDN); mpfr_set_ui(z, 1, MPFR_RNDN); mpfr_set(p, p0, MPFR_RNDN);
  mpfr_set_ui(s, 0, MPFR_RNDN); mpfr_set_ui(f4, 1, MPFR_RNDN);
  for (int i = 0; i < 400; i++) {
    /* the means, and how far apart the four are */
    mpfr_add(a, x, y, MPFR_RNDN); mpfr_add(a, a, z, MPFR_RNDN); mpfr_add(b, a, p, MPFR_RNDN); mpfr_add(b, b, p, MPFR_RNDN);
    mpfr_div_ui(a, a, 3, MPFR_RNDN); mpfr_div_ui(b, b, 5, MPFR_RNDN);
    mpfr_sub(t, x, b, MPFR_RNDN); mpfr_sub(u, z, b, MPFR_RNDN); mpfr_sub(v, p, b, MPFR_RNDN); mpfr_sub(e, y, b, MPFR_RNDN);
    long g = mpfr_get_exp(b) - 42; /* the error of the means is a square */
#define SMALL(q) (mpfr_zero_p(q) || mpfr_get_exp(q) < g)
    if (SMALL(t) && SMALL(u) && SMALL(v) && SMALL(e)) break;
    mpfr_sqrt(t, x, MPFR_RNDN); mpfr_sqrt(u, y, MPFR_RNDN); mpfr_sqrt(v, z, MPFR_RNDN);
    mpfr_mul(l, t, u, MPFR_RNDN); mpfr_mul(e, t, v, MPFR_RNDN); mpfr_add(l, l, e, MPFR_RNDN); mpfr_mul(e, u, v, MPFR_RNDN); mpfr_add(l, l, e, MPFR_RNDN);
    /* s += 3 4^-i RC(alpha, beta), alpha = (p (sum of roots) + product)^2, beta = p (p + l)^2 */
    mpfr_mul(e, t, u, MPFR_RNDN); mpfr_mul(e, e, v, MPFR_RNDN); mpfr_add(t, t, u, MPFR_RNDN); mpfr_add(t, t, v, MPFR_RNDN); mpfr_mul(t, t, p, MPFR_RNDN);
    mpfr_add(e, e, t, MPFR_RNDN); mpfr_sqr(e, e, MPFR_RNDN); mpfr_add(t, p, l, MPFR_RNDN); mpfr_sqr(t, t, MPFR_RNDN); mpfr_mul(t, t, p, MPFR_RNDN);
    rc(u, e, t); mpfr_mul(u, u, f4, MPFR_RNDN); mpfr_mul_ui(u, u, 3, MPFR_RNDN); mpfr_add(s, s, u, MPFR_RNDN);
    mpfr_div_2ui(f4, f4, 2, MPFR_RNDN);
    mpfr_ptr q[] = {x, y, z, p};
    for (int k = 0; k < 4; k++) { mpfr_add(q[k], q[k], l, MPFR_RNDN); mpfr_div_2ui(q[k], q[k], 2, MPFR_RNDN); }
  }
  mpfr_rec_sqrt(f, a, MPFR_RNDN);
  mpfr_rec_sqrt(t, b, MPFR_RNDN); mpfr_div(t, t, b, MPFR_RNDN); mpfr_mul(t, t, f4, MPFR_RNDN); mpfr_add(j, s, t, MPFR_RNDN);
  mpfr_clears(x, y, z, p, l, a, b, s, t, u, v, e, f4, (mpfr_ptr)0);
}
/* Pi(r) for 0 < |r| <= pi/2 of the sine s, the squared cosine c2 and q = 1 - m s^2; *w = 1 - n s^2 != 0. */
static void arc(mpfr_t z, const mpfr_t n, const mpfr_t m, const mpfr_t s, const mpfr_t c2, const mpfr_t q, const mpfr_t w) {
  mpfr_t f, j, t, u, n2, w2;
  mpfr_inits2(Q, f, j, t, u, n2, w2, (mpfr_ptr)0);
  if (mpfr_sgn(w) > 0) { mpfr_set(n2, n, MPFR_RNDN); mpfr_set(w2, w, MPFR_RNDN); }
  else { mpfr_div(n2, m, n, MPFR_RNDN); mpfr_sqr(t, s, MPFR_RNDN); mpfr_mul(t, t, n2, MPFR_RNDN); mpfr_ui_sub(w2, 1, t, MPFR_RNDN); }
  rfj(f, j, c2, q, w2);
  mpfr_sqr(t, s, MPFR_RNDN); mpfr_mul(t, t, n2, MPFR_RNDN); mpfr_mul(t, t, j, MPFR_RNDN); mpfr_div_ui(t, t, 3, MPFR_RNDN);
  if (mpfr_sgn(w) > 0) mpfr_add(z, f, t, MPFR_RNDN);
  else { /* over s: F - (F + t) + RC(c2 q, w w2), 19.7.8 with c = 1/s^2 */
    mpfr_mul(u, c2, q, MPFR_RNDN); mpfr_mul(w2, w, w2, MPFR_RNDN); rc(j, u, w2); mpfr_sub(z, j, t, MPFR_RNDN);
  }
  mpfr_mul(z, z, s, MPFR_RNDN);
  mpfr_clears(f, j, t, u, n2, w2, (mpfr_ptr)0);
}
static void ref(mpfr_t z, const mpfr_t k, const mpfr_t n, const mpfr_t x) {
  mpfr_set_ui(cD, 0, MPFR_RNDN); cphi = mpfr_get_d(x, MPFR_RNDN);
  if (mpfr_nan_p(k) || mpfr_nan_p(n) || mpfr_nan_p(x) || mpfr_cmpabs_ui(k, 1) > 0) { mpfr_set_nan(z); return; }
  if (mpfr_zero_p(x)) { mpfr_set(z, x, MPFR_RNDN); return; }
  mpfr_t pi, j, r, s, c2, q, w, m, t, one_, o, wc, qc;
  mpfr_inits2(P, pi, j, r, s, c2, q, w, m, t, one_, o, wc, qc, (mpfr_ptr)0);
  int k1 = mpfr_cmpabs_ui(k, 1) == 0, sx = mpfr_sgn(x), g = mpfr_cmp_ui(n, 1);
  mpfr_const_pi(pi, MPFR_RNDN); mpfr_div_2ui(t, pi, 1, MPFR_RNDN);
  int far = mpfr_cmpabs(x, t) > 0;
  if (mpfr_inf_p(n)) { if (mpfr_inf_p(x) || (k1 && far)) mpfr_set_nan(z); else mpfr_set_zero(z, -sx * mpfr_sgn(n)); goto end; }
  if (mpfr_inf_p(x) || (far && (k1 || g == 0))) {
    if (mpfr_inf_p(x) && g > 0 && mpfr_zero_p(k)) mpfr_set_nan(z); else mpfr_set_inf(z, g > 0 ? -sx : sx);
    goto end;
  }
  mpfr_div(j, x, pi, MPFR_RNDN); mpfr_rint(j, j, MPFR_RNDN); mpfr_mul(t, j, pi, MPFR_RNDN); mpfr_sub(r, x, t, MPFR_RNDN);
  mpfr_sin_cos(s, c2, r, MPFR_RNDN); mpfr_sqr(c2, c2, MPFR_RNDN);
  mpfr_sqr(m, k, MPFR_RNDN); mpfr_sqr(t, s, MPFR_RNDN);
  mpfr_mul(q, m, t, MPFR_RNDN); mpfr_ui_sub(q, 1, q, MPFR_RNDN); if (k1) mpfr_set(q, c2, MPFR_RNDN);
  mpfr_mul(w, n, t, MPFR_RNDN); mpfr_ui_sub(w, 1, w, MPFR_RNDN); if (g == 0) mpfr_set(w, c2, MPFR_RNDN);
  arc(z, n, m, s, c2, q, w);
  if (!mpfr_zero_p(j)) {
    mpfr_set_ui(one_, 1, MPFR_RNDN); mpfr_set_ui(o, 0, MPFR_RNDN); mpfr_ui_sub(qc, 1, m, MPFR_RNDN); mpfr_ui_sub(wc, 1, n, MPFR_RNDN);
    arc(t, n, m, one_, o, qc, wc);
    mpfr_mul(t, t, j, MPFR_RNDN); mpfr_mul_2ui(t, t, 1, MPFR_RNDN); mpfr_add(z, z, t, MPFR_RNDN);
  }
  /* D, except for nu <= 1, and before pi/2 where cos^2 <= 2^9 w */
  mpfr_mul_2ui(t, w, 9, MPFR_RNDN);
  if (g > 0 && (far || mpfr_cmp(c2, t) > 0)) { mpfr_sqrt(t, q, MPFR_RNDN); mpfr_mul(t, t, w, MPFR_RNDN); mpfr_div(t, x, t, MPFR_RNDN); mpfr_abs(cD, t, MPFR_RNDN); }
end:
  mpfr_clears(pi, j, r, s, c2, q, w, m, t, one_, o, wc, qc, (mpfr_ptr)0);
}

static mpfr_t ck, cn, cx, cz;
/* The definition, by Gauss-Legendre sums in long double. About a pole t0 the integrand is folded,
 * f(t0 + u) + f(t0 - u), which is smooth. */
static long double sK, sN, sT;
static long double f0(long double t) { long double s = sinl(t); return 1 / ((1 - sN * s * s) * sqrtl(1 - sK * sK * s * s)); }
static long double fold(long double u) { return f0(sT + u) + f0(sT - u); }
static long double quad(long double (*f)(long double), long double a, long double b) { /* Gauss-Legendre of 8 points on 400 parts */
  static const long double X[4] = {0.18343464249564980494L, 0.52553240991632898582L, 0.79666647741362673959L, 0.96028985649753623168L},
                           W[4] = {0.36268378337836198297L, 0.31370664587788728734L, 0.22238103445337447054L, 0.10122853629037625915L};
  long double z = 0, h = (b - a) / 800;
  for (int i = 0; i < 400; i++) for (int l = 0; l < 4; l++) {
    long double c = a + (2 * i + 1) * h; z += W[l] * (f(c - h * X[l]) + f(c + h * X[l])); }
  return z * h;
}
static int self(void) {
  static const double K[] = {0, 0.5, -0.9, 1}, N[] = {-7, -0.5, 0, 0.75, 1.5, 5}, F[] = {0.3, 1.1, -1.5, 2.5, 4, 11};
  int bad = 0;
  for (int i = 0; i < 4; i++) for (int j = 0; j < 6; j++) for (int l = 0; l < 6; l++) {
    if (K[i] == 1 && fabs(F[l]) > 1.6) continue;
    long double x = fabsl((long double)F[l]), pi = acosl(-1.0L), s = 0, a = 0;
    sK = (long double)K[i]; sN = (long double)N[j];
    if (N[j] > 1) {
      long double t0 = asinl(1 / sqrtl(sN));
      for (int side = 0;; side++) { /* the poles t0, pi - t0, pi + t0, ...; each with a window of its own */
        long double p = (side + 1) / 2 * pi + (side & 1 ? -t0 : t0);
        if (p > x) break;
        long double e = fminl(fminl(p - a, fminl(t0, pi / 2 - t0)), x - p);
        s += quad(f0, a, p - e); sT = p; s += quad(fold, 0, e); a = p + e;
      }
    }
    s += quad(f0, a, x);
    if (F[l] < 0) s = -s;
    mpfr_set_d(ck, K[i], MPFR_RNDN); mpfr_set_d(cn, N[j], MPFR_RNDN); mpfr_set_d(cx, F[l], MPFR_RNDN); ref(cz, ck, cn, cx);
    long double z = mpfr_get_ld(cz, MPFR_RNDN);
    if (!(fabsl(s - z) <= 0x1p22L * LDBL_EPSILON * (1 + fabsl(z)))) /* long double may be double; near a pole the sum loses digits */ { printf("self: k = %g, nu = %g, phi = %g: %.18Lg, the sum %.18Lg\n", K[i], N[j], F[l], z, s); bad++; }
  }
  return bad;
}
static void check(double k, double n, double x) {
  volatile float vk = (float)k, vn = (float)n, vx = (float)x;
  mpfr_set_d(ck, vk, MPFR_RNDN); mpfr_set_d(cn, vn, MPFR_RNDN); mpfr_set_d(cx, vx, MPFR_RNDN); ref(cz, ck, cn, cx);
  EXT_MODES(volatile float y = mathri_ellint_3f_p0k(vk, vn, vx); fesetround(FE_TONEAREST);
            ext_one("mathri_ellint_3f_p0k", 32, 0, ext_m, vk, vn, y, cz))
}
static double unit(void) { return (double)(ext_next() >> 11) * 0x1p-53; }
static double span(double lo, double hi) { return lo + unit() * (hi - lo); }
static double sgn(void) { return ext_next() & 1 ? -1 : 1; }
static double mag(int lo, int hi) { return ldexp(span(1, 2), lo + (int)(ext_next() % (uint64_t)(hi - lo))); }

/* a zero of Pi(k, n, .) between a and b, by bisection in the word */
static void zero(double k, double n, double a, double b) {
  float vk = (float)k, vn = (float)n; uint32_t u = ext_b32((float)a), v = ext_b32((float)b);
  mpfr_set_d(ck, vk, MPFR_RNDN); mpfr_set_d(cn, vn, MPFR_RNDN);
  mpfr_set_d(cx, ext_f32(u), MPFR_RNDN); ref(cz, ck, cn, cx); int su = mpfr_sgn(cz);
  mpfr_set_d(cx, ext_f32(v), MPFR_RNDN); ref(cz, ck, cn, cx); if (su == mpfr_sgn(cz)) return;
  while (v - u > 1) { uint32_t w = u + (v - u) / 2; mpfr_set_d(cx, ext_f32(w), MPFR_RNDN); ref(cz, ck, cn, cx); if (mpfr_sgn(cz) == su) u = w; else v = w; }
  for (int i = -3; i <= 4; i++) { check(vk, vn, ext_f32(u + (uint32_t)i)); check(-vk, vn, -ext_f32(u + (uint32_t)i)); }
}

int main(void) {
  mpfr_inits2(64, ck, cn, cx, (mpfr_ptr)0); mpfr_inits2(P, cz, cD, (mpfr_ptr)0);
  if (self()) return 1;
  const double hp = 1.5707963267948966;
  for (long i = 0; i < 5000; i++) {
    double k = i % 3 ? sgn() * unit() : sgn() * (1 - mag(-25, 0) / 2), x = sgn() * span(0, i & 1 ? hp : 40), n = span(-4, 4);
    double s = sin(x), far = sgn() * mag(20, 128);
    check(k, n, x); check(k, sgn() * mag(-149, 128), x);
    check(k, 1 + sgn() * mag(-25, 0), x); check(k, sgn() * k * k * (1 + sgn() * mag(-25, 0)), x);     /* nu near 1 and m */
    check(k, sgn() * k * (1 + sgn() * mag(-25, 0)), x);                                               /* and near k */
    check(k, 1 / (s * s) * (1 + sgn() * mag(-26, 0)), x);                                             /* near a pole */
    check(k, n, sgn() * (span(0, 1) < .5 ? hp : 3 * hp) * (1 + sgn() * mag(-25, 0)));
    check(sgn() * mag(-149, 0), n, x); check(k, n, far); check(k, sgn() * mag(-149, 128), far);
    double t = sgn() * mag(-80, -11); /* small phi, nu phi^2 about 2^-26 to 2^10, near the pole too */
    check(k, sgn() * mag(-30, 10) / (t * t) , t); check(k, 1 / (t * t) * (1 + sgn() * mag(-26, 0)), t);
    check(k, sgn() * mag(-149, 128), sgn() * mag(-149, 0));
    check(sgn(), n, sgn() * span(0, hp)); check(sgn(), sgn() * mag(-149, 128), sgn() * hp * (1 - mag(-25, 0) / 2)); check(sgn(), 1, x);
    check(k, 1, x); check(sgn(), n, x); check(k, 0, x);
  }
  for (int i = 0; i < 1000; i++) {
    double k = unit(), n = i & 1 ? span(1.01, 8) : 1 + mag(-10, 12), p = asin(1 / sqrt(n)), e = 1e-6;
    double pi = 2 * hp;
    /* a zero lies between two poles, from +-inf to -+inf, for the binary32 inputs also up to large n */
    zero(k, n, p + e, pi - p - e); zero(k, n, pi - p + e, pi + p - e); zero(k, n, pi + p + e, 2 * pi - p - e);
  }
  /* the smallest |1 - nu sin(phi)^2| of all, of either sign (tools/tmd/ellint3_poles.py) */
  static const float pole[][2] = {
    {0x1p-63f, 0x1p+126f} /* +2^-127.58 */, {0x1.182e8p-64f, 0x1.ab6f7ap+127f} /* -2^-51.34 */,
    {0x1p-62f, 0x1p+124f} /* +2^-125.58 */, {0x1.a445cp-32f, 0x1.7bf15p+62f} /* -2^-51.34 */,
    {0x1p-30f, 0x1p+60f} /* +2^-61.58 */, {0x1.a445cp-26f, 0x1.7bf15p+50f} /* -2^-52.56 */,
    {0x1.8165a6p-6f, 0x1.c3e6ap+10f} /* +2^-49.21 */, {0x1.0b4bfep-2f, 0x1.e07356p+3f} /* -2^-51.59 */,
    {0x1.bb4aaep+0f, 0x1.06bc72p+0f} /* +2^-46.86 */, {0x1.cefb2ep+0f, 0x1.0f07cp+0f} /* -2^-43.75 */,
    {0x1.dbd1a6p+21f, 0x1.19aa76p+3f} /* +2^-51.04 */, {0x1.071086p+27f, 0x1.90efb4p+0f} /* -2^-51.85 */,
    {0x1.9bb53cp+36f, 0x1.53e78p+8f} /* +2^-52.02 */, {0x1.88af68p+41f, 0x1.3b58fap+0f} /* -2^-54.22 */,
    {0x1.c3afb2p+75f, 0x1.097d3cp+0f} /* +2^-50.26 */, {0x1.d81662p+95f, 0x1.4b224cp+4f} /* -2^-52.06 */,
    {0x1.437c6p+105f, 0x1.42b30cp+9f} /* +2^-52.44 */, {0x1.cfa616p+118f, 0x1.307ba6p+5f} /* -2^-51.49 */
  };
  for (size_t i = 0; i < sizeof pole / sizeof *pole; i++) for (int a = -2; a <= 2; a++)
    for (int s = -1; s <= 1; s += 2) for (int l = 0; l < 7; l++) {
      static const double K[] = {0, 0.5, 0.9, 0.99999994, 0x1p-149, 0.7, 1};
      check(s * K[l], ext_f32(ext_b32(pole[i][1]) + (uint32_t)a), pole[i][0]); check(K[l], ext_f32(ext_b32(pole[i][1]) + (uint32_t)a), -pole[i][0]);
    }
  /* the ends of the program's parts */
  static const uint32_t wx[] = {0x39800000, 0x3fc90fdb, 0x40490fdb, 0x4096cbe4, 0x49800000, 0x7f7ffffc, 0x00000004, 0x32800000, 0x00800000};
  static const uint32_t wk[] = {0x3f800000, 0x00000002, 0x3f000000};
  static const uint32_t wn[] = {0x3f800000, 0x7f7ffffc, 0xff7ffffc, 0x00000004, 0x3e800000, 0x3f000000, 0x40000000, 0x4c000000, 0xcc000000, 0x57800000};
  for (size_t i = 0; i < sizeof wx / sizeof *wx; i++) for (int a = -3; a <= 3; a++)
    for (size_t j = 0; j < sizeof wk / sizeof *wk; j++) for (int b = -2; b <= 2; b++)
      for (size_t l = 0; l < sizeof wn / sizeof *wn; l++) for (int c = -2; c <= 2; c++) {
        double x = ext_f32(wx[i] + (uint32_t)a), k = ext_f32(wk[j] + (uint32_t)b), n = ext_f32(wn[l] + (uint32_t)c);
        check(k, n, x); check(-k, n, -x);
      }
  const float all[] = {0.f, -0.f, 1.f, -1.f, .5f, -.5f, 2.f, -2.f, 0x1p-149f, -0x1p-149f, 0x1.000002p0f, 0x1.fffffep-1f, 0x1.fffffep127f, -0x1.fffffep127f,
                       1.5f, 1.6f, INFINITY, -INFINITY, NAN};
  enum { A = sizeof all / sizeof *all };
  for (int i = 0; i < A; i++) for (int j = 0; j < A; j++) for (int l = 0; l < A; l++) check(all[i], all[j], all[l]);
  for (int s = -1; s <= 1; s += 2) {
    float z = s < 0 ? -0.f : 0.f, f = (float)s;
    EXT_BITS(mathri_ellint_3f_p0k(.5f, 3.f, z), z); EXT_BITS(mathri_ellint_3f_p0k(1.f, INFINITY, z), z); EXT_BITS(mathri_ellint_3f_p0k(0.f, -INFINITY, z), z);
    EXT_BITS(mathri_ellint_3f_p0k(.5f, INFINITY, f), -z); EXT_BITS(mathri_ellint_3f_p0k(-1.f, -INFINITY, f), z); EXT_BITS(mathri_ellint_3f_p0k(.5f, -INFINITY, 9 * f), z);
    EXT_BITS(mathri_ellint_3f_p0k(1.f, INFINITY, 2 * f), NAN); EXT_BITS(mathri_ellint_3f_p0k(.5f, INFINITY, f * INFINITY), NAN);
    EXT_BITS(mathri_ellint_3f_p0k(.5f, 1.f, 2 * f), f * INFINITY); EXT_BITS(mathri_ellint_3f_p0k(1.f, .5f, 2 * f), f * INFINITY);
    EXT_BITS(mathri_ellint_3f_p0k(1.f, 1.5f, 2 * f), -f * INFINITY); EXT_BITS(mathri_ellint_3f_p0k(.5f, 1.5f, f * INFINITY), -f * INFINITY);
    EXT_BITS(mathri_ellint_3f_p0k(0.f, 1.5f, f * INFINITY), NAN); EXT_BITS(mathri_ellint_3f_p0k(0.f, .5f, f * INFINITY), f * INFINITY);
  }
  EXT3L32(mathri_ellint_3f_p0k, ref, 0, -1, 1, -4, 4, -40, 40, 24000);
  EXT3L32(mathri_ellint_3f_p0k, ref, 0, 0.9, 1.001, 0.9, 1.1, -3, 3, 16000);
  EXT3L32(mathri_ellint_3f_p0k, ref, 0, -1, 1, -0x1.fffffep127, 0x1.fffffep127, -0x1.fffffep127, 0x1.fffffep127, 16000);
  EXT3L32(mathri_ellint_3f_p0k, ref, 0, -INFINITY, INFINITY, -INFINITY, INFINITY, -INFINITY, INFINITY, 8000);
  printf("worst: %.4f ulp where one is promised, %.4f of ulp + 2^-24 D elsewhere\n", worst[0], worst[1]);
  return ext_done();
}
