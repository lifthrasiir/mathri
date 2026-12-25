/* erfcx(x) = e^(x²)·erfc(x), against its definition in MPFR, and for x ≥ 30 against the asymptotic
 * expansion 1/(x√π)·Σ_k (-1)^k (2k-1)!!/(2x²)^k, whose terms fall below 2^-160. */
#include "ext.h"

static void ref_erfcx(mpfr_t y, const mpfr_t x) {
  mpfr_t a, b, c, d;
  /* x² is exact and nothing cancels: 200 bits do for the 8 ulp of binary64 (whose y has 2400) */
  mpfr_inits2(mpfr_get_prec(y) > 400 ? 200 : 400, a, b, c, d, (mpfr_ptr)0);
  mpfr_sqr(a, x, MPFR_RNDN);
  if (mpfr_cmp_si(x, -100) < 0) {
    /* erfcx(x) > 2·e^(x²) - 1 > 2^10000, finite where MPFR's e^(x²) overflows: any such value rounds
     * like it in every mode */
    mpfr_set_ui_2exp(y, 1, 10000, MPFR_RNDN);
  } else if (mpfr_cmp_ui(x, 30) < 0) {
    mpfr_exp(b, a, MPFR_RNDN);
    mpfr_erfc(c, x, MPFR_RNDN);
    mpfr_mul(y, b, c, MPFR_RNDN);
  } else {
    mpfr_set_ui(b, 1, MPFR_RNDN); /* the term */
    mpfr_set_ui(c, 0, MPFR_RNDN); /* the sum */
    for (int k = 0; k < 200 && mpfr_get_exp(b) > -160; k++) {
      mpfr_add(c, c, b, MPFR_RNDN);
      mpfr_mul_si(b, b, -(2 * k + 1), MPFR_RNDN);
      mpfr_div(b, b, a, MPFR_RNDN);
      mpfr_div_2ui(b, b, 1, MPFR_RNDN);
    }
    mpfr_const_pi(d, MPFR_RNDN);
    mpfr_sqrt(d, d, MPFR_RNDN);
    mpfr_mul(d, d, x, MPFR_RNDN);
    mpfr_div(y, c, d, MPFR_RNDN);
  }
  mpfr_clears(a, b, c, d, (mpfr_ptr)0);
}

#define NN 100000

int main(void) {
  EXT1V(32, mathri_erfcxf_cr, ref_erfcx, EXT_CR, -9.5f, 11.0f, NN);
  EXT1V(32, mathri_erfcxf_cr, ref_erfcx, EXT_CR, -0x1.fffffep127f, 0x1.fffffep127f, NN);
  /* where the result is finite: past that the overflow follows the rounding mode, as for _cr, which
   * these names run, and ext.h compares _pN in every mode with round-to-nearest */
  EXT1V(32, mathri_erfcxf_p0, ref_erfcx, 0, -0x1.2c3cbcp+3f, 11.0f, NN / 8);
  EXT1V(32, mathri_erfcxf_p5, ref_erfcx, 5, -0x1.2c3cbcp+3f, 0x1.fffffep127f, NN / 8);
  ext_n++;
  if (mathri_erfcxf_p0(-0x1.2c3cbep+3f) != INFINITY || mathri_erfcxf_p0(-0x1.fffffep127f) != INFINITY) {
    printf("BAD mathri_erfcxf_p0 RN: no overflow\n");
    ext_nbad++;
  }
  EXT1IN(32, mathri_erfcxf_in, ref_erfcx, -9.5f, 11.0f, NN);
  EXT1IN(32, mathri_erfcxf_in, ref_erfcx, -0x1.fffffep127f, 0x1.fffffep127f, NN);
  /* every input the axiom lists, and the ends of the program's branches */
  static const uint32_t w[] = {
    0x32e2dfc5, 0x3362dfc5, 0x33aa27d4, 0x33e2dfc6, 0x340dcbdc, 0x342a27d5, 0x348dcbdd, 0x352310db,
    0x36e74e80, 0x37ebbe03, 0x37ec682d, 0x393af7d1, 0x3a1ffebd, 0x3b1ec147, 0x3b49ed17, 0x3ba5416a,
    0x3d348758, 0x3d86a4a2, 0x3da08b9a, 0x3dd29ea9, 0x3e723653, 0x3f6e866b, 0x3f8fce4e, 0x3fba1125,
    0x40794574, 0x40b29efe, 0x410e9786, 0x419972ac, 0x430d9c0d, 0x43e3767a, 0x449d085b, 0x456a2f8f,
    0x4751ab5b, 0x47e4ef84, 0x481e2491, 0x491f8803, 0x49270482, 0x49d2b0b7, 0x4a0f5f27, 0x4a1d88b1,
    0x4a3e79ee, 0x4a4ecf8b, 0xb362dfc4, 0xb3e2dfc3, 0xb4e2dfbf, 0xb57f3baf, 0xb5b855c1, 0xb5e9f6ab,
    0xb606b4cd, 0xb662df98, 0xb6887a7c, 0xb780804c, 0xb7be1784, 0xb866a11b, 0xb920fe94, 0xb9ea9746,
    0xba408bbe, 0xbbbcbae4, 0xbd211c1e, 0xbd634f44, 0xbe879cfa, 0xbe925671, 0xbed59b7e, 0xbfb5a1a3,
    0xc066e302, 0xc0fc61fc, 0x327fffff, 0x32800000, 0x32800001, 0x3edfffff, 0x3ee00000, 0x3ee00001,
    0x4120ffff, 0x41210000, 0x41210001, 0xb27fffff, 0xb2800000, 0xb2800001, 0xbedfffff, 0xbee00000,
    0xbee00001, 0xc1161e5e, 0xc1161e5f, 0xc1161e60
  };
  for (unsigned i = 0; i < sizeof w / sizeof *w; i++) {
    float x = ext_f32(w[i]);
    EXT1(32, mathri_erfcxf_cr, ref_erfcx, EXT_CR, x, x, 1);
    EXT1IN(32, mathri_erfcxf_in, ref_erfcx, x, x, 1);
  }
  EXT_BITS(mathri_erfcxf_cr(NAN), NAN);
  EXT_BITS(mathri_erfcxf_cr(INFINITY), 0.0);
  EXT_BITS(mathri_erfcxf_cr(-INFINITY), INFINITY);
  EXT_BITS(mathri_erfcxf_cr(0.0f), 1.0);
  EXT_BITS(mathri_erfcxf_cr(-0.0f), 1.0);
  EXT_BITS(mathri_erfcxf_in(NAN).lo, NAN);
  EXT_BITS(mathri_erfcxf_in(NAN).hi, NAN);
  EXT_BITS(mathri_erfcxf_in(INFINITY).lo, 0.0);
  EXT_BITS(mathri_erfcxf_in(INFINITY).hi, 0.0);
  EXT_BITS(mathri_erfcxf_in(-INFINITY).lo, INFINITY);
  EXT_BITS(mathri_erfcxf_in(-INFINITY).hi, INFINITY);
  EXT_BITS(mathri_erfcxf_in(-0.0f).lo, 1.0);
  EXT_BITS(mathri_erfcxf_in(0.0f).hi, 1.0);

  /* binary64. In range every mode of ext.h applies; past -0x1.aa0f4d2e063cep+4 the overflow is
   * checked in round-to-nearest alone, as above */
  EXT1V(64, mathri_erfcx_p3, ref_erfcx, 3, -0x1.aa0f4d2e063cep+4, 30.0, NN / 4);
  EXT1V(64, mathri_erfcx_p3, ref_erfcx, 3, -0.5, 0.5, NN / 4);
  EXT1V(64, mathri_erfcx_p3, ref_erfcx, 3, 0x1p-60, 0x1.fffffffffffffp1023, NN / 4);
  EXT1V(64, mathri_erfcx_p3, ref_erfcx, 3, -26.0, -0x1p-60, NN / 4);
  EXT1V(64, mathri_erfcx_p3, ref_erfcx, 3, -0x1.aa0f4d2e063cep+4, -0x1.aap+4, NN / 16);
  EXT1V(64, mathri_erfcx_p3, ref_erfcx, 3, 0x1p1018, 0x1.fffffffffffffp1023, NN / 16);
  EXT1(64, mathri_erfcx_p10, ref_erfcx, 10, -26.0, 30.0, NN / 16);
  static const double d[] = {
    -0x1.aa0f4d2e063cep+4, -0x1.aa0f4d2e063cdp+4, -0x1.cp-2, -0x1.bffffffffffffp-2, 0x1.bffffffffffffp-2,
    0x1.cp-2, 0x1.9ffffffffffffp4, 0x1.ap4, 0x1.a000000000001p4, 0x1.fffffffffffffp29, 0x1p30,
    0x1.0000000000001p30, 0x1p-54, -0x1p-54, 0x1.fffffffffffffp-55, -0x1.fffffffffffffp-55, 0x1p-1074,
    -0x1p-1074, 0x1p1023, 0x1.fffffffffffffp1023, 0x1p1021, 1.0, -1.0
  };
  for (unsigned i = 0; i < sizeof d / sizeof *d; i++) EXT1(64, mathri_erfcx_p3, ref_erfcx, 3, d[i], d[i], 1);
  static const double o[] = { -0x1.aa0f4d2e063cfp+4, -27.0, -100.0, -0x1.fffffffffffffp1023 };
  for (unsigned i = 0; i < sizeof o / sizeof *o; i++) {
    ext_n++;
    if (mathri_erfcx_p3(o[i]) != INFINITY) {
      printf("BAD mathri_erfcx_p3 RN %a: no overflow\n", o[i]);
      ext_nbad++;
    }
  }
  EXT_BITS(mathri_erfcx_p3((double)NAN), NAN);
  EXT_BITS(mathri_erfcx_p3((double)INFINITY), 0.0);
  EXT_BITS(mathri_erfcx_p3(-(double)INFINITY), INFINITY);
  EXT_BITS(mathri_erfcx_p3(0.0), 1.0);
  EXT_BITS(mathri_erfcx_p3(-0.0), 1.0);
  return ext_done();
}
