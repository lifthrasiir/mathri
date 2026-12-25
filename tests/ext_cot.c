/* cotf against MPFR's cot (tests/ext.h): the public names on random finite arguments, the small and huge
 * arguments on their own, around the powers of two (where 1/x is a binary32, and past 2^-128 the
 * overflow of cot and csc), around the multiples of pi/2, and the special values. */
#include "ext.h"

static void ref_cot(mpfr_t y, const mpfr_t x) { mpfr_cot(y, x, MPFR_RNDN); }

#define ALL(fn, acc, lo, hi, n) EXT1V(32, fn, ref_cot, acc, lo, hi, n)
#define RANGES(M, ...) do { \
    M(__VA_ARGS__ 0x1p-149, 0x1.fffffep127, 200000); M(__VA_ARGS__ -0x1.fffffep127, -0x1p-149, 200000); \
    M(__VA_ARGS__ 0x1p-12, 0x1p20, 200000); M(__VA_ARGS__ -0x1p20, -0x1p-12, 200000); \
    M(__VA_ARGS__ 0x1p-130, 0x1p-120, 50000); M(__VA_ARGS__ 0x1p-28, 0x1p-11, 50000); \
  } while (0)
#define IN(lo, hi, n) EXT1IN(32, mathri_cotf_in, ref_cot, lo, hi, n)

/* one input, every scalar name */
static void at(float x) {
  if (x == 0 || !isfinite(x)) return;
  EXT1(32, mathri_cotf_cr, ref_cot, EXT_CR, x, x, 1);
  EXT1(32, mathri_cotf_p0, ref_cot, 0, x, x, 1);
  EXT1IN(32, mathri_cotf_in, ref_cot, x, x, 1);
}

int main(void) {
  RANGES(ALL, mathri_cotf_cr, EXT_CR,);
  RANGES(ALL, mathri_cotf_p0, 0,);
  RANGES(IN,);
  for (int e = -149; e < 128; e++)
    for (int k = -3; k <= 3; k++) {
      float x = ext_f32(ext_b32(ldexpf(1, e)) + (uint32_t)k);
      at(x); at(-x);
    }
  for (int i = 1; i < 20000; i++) {
    float x = (float)(i * 0x1.921fb54442d18p0);
    at(x); at(-x); at(nextafterf(x, 0)); at(nextafterf(x, INFINITY));
  }
  EXT_BITS(mathri_cotf_cr(0.0f), INFINITY); EXT_BITS(mathri_cotf_cr(-0.0f), -INFINITY);
  EXT_BITS(mathri_cotf_in(0.0f).lo, INFINITY); EXT_BITS(mathri_cotf_in(0.0f).hi, INFINITY);
  EXT_BITS(mathri_cotf_in(-0.0f).lo, -INFINITY); EXT_BITS(mathri_cotf_in(-0.0f).hi, -INFINITY);
  EXT_BITS(mathri_cotf_cr(INFINITY), NAN); EXT_BITS(mathri_cotf_cr(-INFINITY), NAN);
  EXT_BITS(mathri_cotf_cr(NAN), NAN); EXT_BITS(mathri_cotf_in(NAN).lo, NAN);
  EXT_BITS(mathri_cotf_in(INFINITY).lo, NAN); EXT_BITS(mathri_cotf_in(-INFINITY).hi, NAN);
  return ext_done();
}
