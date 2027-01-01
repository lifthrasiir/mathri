/* `logaddexpf(x, y) = log(e^x + e^y)` against MPFR (tests/ext.h), on random pairs and on pairs around
 * the curve e^x + e^y = 1, where the result is as near 0 as binary32 inputs bring it. */
#include "ext.h"

/* The SPMD versions, on L pairs at a time (tests/ext.h has them for one argument only). */
#define LANES(bits, L, fn, ref, lo, hi, lo2, hi2, n) do { \
    EXT_VARS(bits); \
    for (long i = 4; i < (n); i += L) { \
      mathri_f##bits##x##L a, b, y; \
      for (int k = 0; k < L; k++) { \
        a[k] = (EXT_T##bits)ext_input(bits, i + k, lo, hi); \
        b[k] = (EXT_T##bits)ext_input(bits, (long)(ext_next() >> 2) | 2, lo2, hi2); \
      } \
      EXT_MODES(y = fn##_x##L(a, b); fesetround(FE_TONEAREST); \
        for (int k = 0; k < L; k++) { \
          mpfr_set_d(ext_x, a[k], MPFR_RNDN); mpfr_set_d(ext_z, b[k], MPFR_RNDN); ref(ext_v, ext_x, ext_z); \
          ext_one(#fn "_x" #L, bits, 0, ext_m, a[k], b[k], y[k], ext_v); }) \
    } \
    EXT_FREE; \
  } while (0)

/* max + log1p(e^(min - max)); where the sum cancels, log1p(expm1(max) + e^min). */
static void ref_logaddexp(mpfr_t r, const mpfr_t x, const mpfr_t y) {
  mpfr_srcptr a = mpfr_cmp(x, y) >= 0 ? x : y, b = a == x ? y : x;
  mpfr_t s, t;
  mpfr_inits2(700, s, t, (mpfr_ptr)0);
  if (mpfr_sgn(a) < 0 && mpfr_cmp_d(a, -1) > 0) {
    mpfr_expm1(s, a, MPFR_RNDN);
    mpfr_exp(t, b, MPFR_RNDN);
    mpfr_add(s, s, t, MPFR_RNDN);
    mpfr_log1p(r, s, MPFR_RNDN);
  } else {
    mpfr_sub(s, b, a, MPFR_RNDN);
    if (mpfr_cmp_d(s, -0x1p40) < 0) mpfr_set_d(s, -0x1p40, MPFR_RNDN);
    mpfr_exp(s, s, MPFR_RNDN);
    mpfr_log1p(s, s, MPFR_RNDN);
    mpfr_add(r, a, s, MPFR_RNDN);
  }
  mpfr_clears(s, t, (mpfr_ptr)0);
}

static void check(float x, float y) {
  mpfr_t a, b, v;
  mpfr_inits2(64, a, b, (mpfr_ptr)0);
  mpfr_init2(v, 320);
  mpfr_set_d(a, x, MPFR_RNDN); mpfr_set_d(b, y, MPFR_RNDN);
  ref_logaddexp(v, a, b);
  volatile float vx = x, vy = y;
  EXT_MODES(volatile float r = mathri_logaddexpf_p0(vx, vy); fesetround(FE_TONEAREST);
            ext_one("mathri_logaddexpf_p0", 32, 0, ext_m, x, y, r, v))
  mpfr_clears(a, b, v, (mpfr_ptr)0);
}

/* The binary32 y around log(1 - e^x), in either order of the arguments. */
static void near(float x) {
  float y = (float)log(-expm1((double)x));
  for (int k = -2; k <= 2; k++) {
    float z = ext_f32(ext_b32(y) + (uint32_t)k);
    check(x, z);
    check(z, x);
  }
}

int main(void) {
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  EXT2(32, mathri_logaddexpf_p0, ref_logaddexp, 0, -0x1.fffffep127, 0x1.fffffep127, -0x1.fffffep127, 0x1.fffffep127, 100000);
  EXT2(32, mathri_logaddexpf_p0, ref_logaddexp, 0, -100, 100, -100, 100, 100000);
  EXT2(32, mathri_logaddexpf_p0, ref_logaddexp, 0, -1, 1, -1, 1, 100000);
  EXT2(32, mathri_logaddexpf_p0, ref_logaddexp, 0, -0x1p-140, 0x1p-140, -110, -90, 50000); /* tiny results */
  EXT2(32, mathri_logaddexpf_p0, ref_logaddexp, 0, -0.694, -0.692, -0.694, -0.692, 50000);
  LANES(32, 4, mathri_logaddexpf_p0, ref_logaddexp, -2, 2, -2, 2, 40000);
  LANES(32, 8, mathri_logaddexpf_p0, ref_logaddexp, -2, 2, -2, 2, 40000);
  LANES(32, 16, mathri_logaddexpf_p0, ref_logaddexp, -2, 2, -2, 2, 40000);
  LANES(32, 8, mathri_logaddexpf_p0, ref_logaddexp, -0.70, -0.68, -0.71, -0.69, 40000); /* cancelling */
  /* the smallest results (tools/tmd/tmd_logaddexpf_zero.c) */
  near(-0x1.44e756p-1f);
  near(-0x1.039ccap-8f);
  near(-0x1.62e43p-1f);
  near(-0x1.62e42ep-1f);
  for (int i = 0; i < 40000; i++) {
    near((float)ext_input(32, 2 * i + 2, -0x1.62e43p-1, -0x1p-149));
    near((float)ext_input(32, 2 * i + 3, -0x1.62e43p-1, -0x1p-149));
    near((float)ext_input(32, 2 * i + 2, -0x1p-12, -0x1p-14)); /* where the two ways to e^x - 1 meet */
  }
  static const float v[] = {0.0f, -0.0f, 1.0f, -3.5f, 0x1p-149f, 0x1.fffffep127f, -0x1.fffffep127f,
                            INFINITY, -INFINITY};
  for (size_t i = 0; i < sizeof v / sizeof *v; i++) {
    EXT_BITS(mathri_logaddexpf_p0(INFINITY, v[i]), INFINITY);
    EXT_BITS(mathri_logaddexpf_p0(v[i], INFINITY), INFINITY);
    EXT_BITS(mathri_logaddexpf_p0(-INFINITY, v[i]), v[i]);
    EXT_BITS(mathri_logaddexpf_p0(v[i], -INFINITY), v[i]);
    EXT_BITS(mathri_logaddexpf_p0(NAN, v[i]), NAN);
    EXT_BITS(mathri_logaddexpf_p0(v[i], NAN), NAN);
  }
  EXT_BITS(mathri_logaddexpf_p0(NAN, NAN), NAN);
  return ext_done();
}
