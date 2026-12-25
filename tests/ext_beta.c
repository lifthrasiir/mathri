/* betaf, B(a, b) = Gamma(a) Gamma(b)/Gamma(a + b), against MPFR (tests/ext.h). */
#include "ext.h"

/* For a, b > 0: exp of the difference of the logarithms of Gamma, whose size (at most
   2^7 max(a, b)) costs that many bits. */
static void ref(mpfr_t y, const mpfr_t a, const mpfr_t b) {
  mpfr_t s, t, u;
  long e = mpfr_get_exp(a) > mpfr_get_exp(b) ? mpfr_get_exp(a) : mpfr_get_exp(b);
  mpfr_inits2(150 + (e > 0 ? e : 0), s, t, u, (mpfr_ptr)0);
  mpfr_add(s, a, b, MPFR_RNDN);
  mpfr_lngamma(s, s, MPFR_RNDN);
  mpfr_lngamma(t, a, MPFR_RNDN);
  mpfr_lngamma(u, b, MPFR_RNDN);
  mpfr_sub(t, t, s, MPFR_RNDN);
  mpfr_add(t, t, u, MPFR_RNDN);
  mpfr_exp(y, t, MPFR_RNDN);
  mpfr_clears(s, t, u, (mpfr_ptr)0);
}

static void f32(void) {
  const float inf = INFINITY, top = 0x1.fffffep127f, sub = 0x1p-149f;
  EXT2(32, mathri_betaf_p0, ref, 0, 0x1p-149, 200, 0x1p-149, 200, 5000);
  EXT2(32, mathri_betaf_p0, ref, 0, 0.5, 100, 0.5, 100, 7500);
  EXT2(32, mathri_betaf_p0, ref, 0, 70, 90, 0x1p-20, 90, 7500);
  EXT2(32, mathri_betaf_p0, ref, 0, 0x1p-20, 90, 70, 90, 2500);
  EXT2(32, mathri_betaf_p0, ref, 0, 80, 100000, 0x1p-149, 80, 5000);
  EXT2(32, mathri_betaf_p0, ref, 0, 80, 0x1p60, 0x1p-20, 12, 2500);
  EXT2(32, mathri_betaf_p0, ref, 0, 0x1p-20, 3, 80, 0x1.fffffep127, 2500);
  EXT2(32, mathri_betaf_p0, ref, 0, 0x1p-149, 0x1p-120, 0x1p-149, 0x1p-120, 2500);
  EXT2(32, mathri_betaf_p1, ref, 1, 0.01, 90, 0.01, 90, 1250);
  EXT_BITS(mathri_betaf_p0(0.0f, 0.0f), INFINITY);
  EXT_BITS(mathri_betaf_p0(-0.0f, 0.0f), INFINITY);
  EXT_BITS(mathri_betaf_p0(-0.0f, sub), INFINITY);
  EXT_BITS(mathri_betaf_p0(top, -0.0f), INFINITY);
  EXT_BITS(mathri_betaf_p0(1.0f, 0.0f), INFINITY);
  EXT_BITS(mathri_betaf_p0(inf, 0.0f), NAN);
  EXT_BITS(mathri_betaf_p0(-0.0f, inf), NAN);
  EXT_BITS(mathri_betaf_p0(inf, inf), 0.0);
  EXT_BITS(mathri_betaf_p0(inf, sub), 0.0);
  EXT_BITS(mathri_betaf_p0(top, inf), 0.0);
  EXT_BITS(mathri_betaf_p0(top, top), 0.0);
  EXT_BITS(mathri_betaf_p0(-1.5f, 2.0f), NAN);
  EXT_BITS(mathri_betaf_p0(2.0f, -sub), NAN);
  EXT_BITS(mathri_betaf_p0(-inf, 2.0f), NAN);
  EXT_BITS(mathri_betaf_p0(inf, -inf), NAN);
  EXT_BITS(mathri_betaf_p0(0.0f, -1.0f), NAN);
  EXT_BITS(mathri_betaf_p0(NAN, 1.0f), NAN);
  EXT_BITS(mathri_betaf_p0(inf, NAN), NAN);
  EXT_BITS(mathri_betaf_p0(1.0f, 1.0f), 1.0);
  /* the SPMD versions run the same program: the same results as the scalar one */
  for (int i = 0; i < 20000; i++) {
    mathri_f32x8 a, b, y;
    for (int k = 0; k < 8; k++) {
      a[k] = (float)ext_input(32, 2 + (long)(ext_next() >> 2), 0x1p-140, i & 1 ? 120 : 0x1p100);
      b[k] = (float)ext_input(32, 2 + (long)(ext_next() >> 2), i % 16 ? 0x1p-140 : -10, 120);
    }
    y = mathri_betaf_p0_x8(a, b);
    for (int k = 0; k < 8; k++) {
      float w = mathri_betaf_p0(a[k], b[k]);
      ext_n++;
      if (!(isnan(w) ? isnan(y[k]) : ext_b32(w) == ext_b32(y[k])) && ext_nbad++ < 40)
        printf("BAD x8: (%a, %a) gives %a, want %a\n", a[k], b[k], y[k], w);
    }
  }
}

int main(void) {
  f32();
  return ext_done();
}
