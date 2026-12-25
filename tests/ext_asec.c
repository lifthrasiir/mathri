/* asecf and asec, asec(x) = acos(1/x), against MPFR's own acos of the reciprocal in 512 bits. */
#include "ext.h"

static void ref_asec(mpfr_t y, const mpfr_t x) {
  mpfr_t t;
  mpfr_init2(t, 512);
  mpfr_ui_div(t, 1, x, MPFR_RNDN);
  mpfr_acos(y, t, MPFR_RNDN);
  mpfr_clear(t);
}

int main(void) {
  EXT1V(32, mathri_asecf_p0, ref_asec, 0, 1, 0x1.fffffep127, 16000);
  EXT1V(32, mathri_asecf_p0, ref_asec, 0, 0x1.000002p0, 1.001, 16000);
  EXT1V(32, mathri_asecf_p0, ref_asec, 0, 0x1.000002p0, 4, 16000);
  EXT1V(32, mathri_asecf_p0, ref_asec, 0, -0x1.fffffep127, -0x1.000002p0, 16000);
  EXT1V(32, mathri_asecf_p0, ref_asec, 0, -1.001, -0x1.000002p0, 16000);
  EXT1V(32, mathri_asecf_p0, ref_asec, 0, 0x1p20, 0x1p60, 16000);
  EXT1V(64, mathri_impl_asec_p3, ref_asec, 3, 1, 0x1.fffffffffffffp1023, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, 1, 0x1.fffffffffffffp1023, 10000);
  EXT1V(64, mathri_impl_asec_p3, ref_asec, 3, 0x1.0000000000001p0, 1.001, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, 0x1.0000000000001p0, 1.001, 10000);
  EXT1V(64, mathri_impl_asec_p3, ref_asec, 3, 0x1.0000000000001p0, 4, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, 0x1.0000000000001p0, 4, 10000);
  EXT1V(64, mathri_impl_asec_p3, ref_asec, 3, -0x1.fffffffffffffp1023, -0x1.0000000000001p0, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, -0x1.fffffffffffffp1023, -0x1.0000000000001p0, 10000);
  EXT1V(64, mathri_impl_asec_p3, ref_asec, 3, -1.001, -0x1.0000000000001p0, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, -1.001, -0x1.0000000000001p0, 10000);
  EXT1V(64, mathri_impl_asec_p3, ref_asec, 3, 0x1p20, 0x1p60, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, 0x1p20, 0x1p60, 10000);
  EXT_BITS(mathri_asecf_p0(1), (float)(0.0));
  EXT_BITS(mathri_impl_asec_p3(1), 0.0);
  EXT_BITS(mathri_asec_p0(1), 0.0);
  EXT1(32, mathri_asecf_cr, ref_asec, EXT_CR, INFINITY, INFINITY, 2); /* pi/2, in every mode */
  EXT_BITS(mathri_impl_asec_p3(INFINITY), M_PI_2);
  EXT_BITS(mathri_asec_p0(INFINITY), M_PI_2);
  EXT1(32, mathri_asecf_cr, ref_asec, EXT_CR, -INFINITY, -INFINITY, 2); /* pi/2, in every mode */
  EXT_BITS(mathri_impl_asec_p3(-INFINITY), M_PI_2);
  EXT_BITS(mathri_asec_p0(-INFINITY), M_PI_2);
  EXT_BITS(mathri_asecf_p0(0.5), (float)(NAN));
  EXT_BITS(mathri_impl_asec_p3(0.5), NAN);
  EXT_BITS(mathri_asec_p0(0.5), NAN);
  EXT_BITS(mathri_asecf_p0(-0.0), (float)(NAN));
  EXT_BITS(mathri_impl_asec_p3(-0.0), NAN);
  EXT_BITS(mathri_asec_p0(-0.0), NAN);
  EXT_BITS(mathri_asecf_p0(NAN), (float)(NAN));
  EXT_BITS(mathri_impl_asec_p3(NAN), NAN);
  EXT_BITS(mathri_asec_p0(NAN), NAN);
  /* around the thresholds of the branches */
  EXT1V(64, mathri_asec_p0, ref_asec, 0, 1.41, 1.42, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, 1.999, 2.001, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, -2.001, -1, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, 0x1p26, 0x1p28, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, -0x1p55, -0x1p53, 10000);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.000002p0, 1.001, 16000);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.000002p0, 1.001, 16000);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.000002p0, 4, 16000);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.000002p0, 4, 16000);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 1.5, 0x1p26, 16000);
  EXT1IN(32, mathri_asecf_in, ref_asec, 1.5, 0x1p26, 16000);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1p25, 0x1.fffffep127, 16000);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1p25, 0x1.fffffep127, 16000);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, -0x1.fffffep127, -1, 16000);
  EXT1IN(32, mathri_asecf_in, ref_asec, -0x1.fffffep127, -1, 16000);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, -1.001, -1, 16000);
  EXT1IN(32, mathri_asecf_in, ref_asec, -1.001, -1, 16000);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, -0x1p26, -1.5, 16000);
  EXT1IN(32, mathri_asecf_in, ref_asec, -0x1p26, -1.5, 16000);
  EXT_BITS(mathri_asecf_in(1).lo, 0.0); EXT_BITS(mathri_asecf_in(1).hi, 0.0);
  EXT_BITS(mathri_asecf_in(INFINITY).lo, 0x1.921fb4p0); EXT_BITS(mathri_asecf_in(INFINITY).hi, 0x1.921fb6p0);
  EXT_BITS(mathri_asecf_in(-INFINITY).lo, 0x1.921fb4p0); EXT_BITS(mathri_asecf_in(-INFINITY).hi, 0x1.921fb6p0);
  EXT_BITS(mathri_asecf_in(0.5).lo, NAN); EXT_BITS(mathri_asecf_in(0.5).hi, NAN);
  EXT_BITS(mathri_asecf_in(-0.0).lo, NAN); EXT_BITS(mathri_asecf_in(-0.0).hi, NAN);
  EXT_BITS(mathri_asecf_in(NAN).lo, NAN); EXT_BITS(mathri_asecf_in(NAN).hi, NAN);
  EXT_BITS(mathri_asecf_cr(1), 0.0);
  EXT_BITS(mathri_asecf_cr(0.5), NAN);
  EXT_BITS(mathri_asecf_cr(NAN), NAN);
  /* the listed exceptions */
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.39f73a0000000p+0, 0x1.39f73a0000000p+0, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.39f73a0000000p+0, 0x1.39f73a0000000p+0, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.478aa60000000p+1, 0x1.478aa60000000p+1, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.478aa60000000p+1, 0x1.478aa60000000p+1, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.be88560000000p+3, 0x1.be88560000000p+3, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.be88560000000p+3, 0x1.be88560000000p+3, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.6510ba0000000p+4, 0x1.6510ba0000000p+4, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.6510ba0000000p+4, 0x1.6510ba0000000p+4, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.d947280000000p+5, 0x1.d947280000000p+5, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.d947280000000p+5, 0x1.d947280000000p+5, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.cf4fc20000000p+7, 0x1.cf4fc20000000p+7, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.cf4fc20000000p+7, 0x1.cf4fc20000000p+7, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.eaed720000000p+9, 0x1.eaed720000000p+9, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.eaed720000000p+9, 0x1.eaed720000000p+9, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.cb2b880000000p+11, 0x1.cb2b880000000p+11, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.cb2b880000000p+11, 0x1.cb2b880000000p+11, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.f52ae00000000p+12, 0x1.f52ae00000000p+12, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.f52ae00000000p+12, 0x1.f52ae00000000p+12, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.19fc880000000p+13, 0x1.19fc880000000p+13, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.19fc880000000p+13, 0x1.19fc880000000p+13, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.71b3f40000000p+16, 0x1.71b3f40000000p+16, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.71b3f40000000p+16, 0x1.71b3f40000000p+16, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.721ee40000000p+18, 0x1.721ee40000000p+18, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.721ee40000000p+18, 0x1.721ee40000000p+18, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.ba03f40000000p+20, 0x1.ba03f40000000p+20, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.ba03f40000000p+20, 0x1.ba03f40000000p+20, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.46cf460000000p+21, 0x1.46cf460000000p+21, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.46cf460000000p+21, 0x1.46cf460000000p+21, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.e00a2e0000000p+25, 0x1.e00a2e0000000p+25, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.e00a2e0000000p+25, 0x1.e00a2e0000000p+25, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, 0x1.e00a300000000p+25, 0x1.e00a300000000p+25, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, 0x1.e00a300000000p+25, 0x1.e00a300000000p+25, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, -0x1.8be0560000000p+0, -0x1.8be0560000000p+0, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, -0x1.8be0560000000p+0, -0x1.8be0560000000p+0, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, -0x1.d85e400000000p+0, -0x1.d85e400000000p+0, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, -0x1.d85e400000000p+0, -0x1.d85e400000000p+0, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, -0x1.99eff40000000p+2, -0x1.99eff40000000p+2, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, -0x1.99eff40000000p+2, -0x1.99eff40000000p+2, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, -0x1.f45bc60000000p+4, -0x1.f45bc60000000p+4, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, -0x1.f45bc60000000p+4, -0x1.f45bc60000000p+4, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, -0x1.2566a60000000p+15, -0x1.2566a60000000p+15, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, -0x1.2566a60000000p+15, -0x1.2566a60000000p+15, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, -0x1.eb07600000000p+17, -0x1.eb07600000000p+17, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, -0x1.eb07600000000p+17, -0x1.eb07600000000p+17, 4);
  EXT1V(32, mathri_asecf_cr, ref_asec, EXT_CR, -0x1.5d14940000000p+24, -0x1.5d14940000000p+24, 16);
  EXT1IN(32, mathri_asecf_in, ref_asec, -0x1.5d14940000000p+24, -0x1.5d14940000000p+24, 4);
  return ext_done();
}
