/* secf and sec against MPFR's sec (tests/ext.h): the public names on random finite arguments, the small and huge
 * arguments on their own, around the powers of two (where 1/x is a binary32, and past 2^-128 the
 * overflow of cot and csc), around the multiples of pi/2, and the special values. */
#include "ext.h"

static void ref_sec(mpfr_t y, const mpfr_t x) { mpfr_sec(y, x, MPFR_RNDN); }

/* T(lo, hi, n) on every range */
#define RANGES(T) do { \
    T(0x1p-149, 0x1.fffffep127, 200000); T(-0x1.fffffep127, -0x1p-149, 200000); \
    T(0x1p-12, 0x1p20, 200000); T(-0x1p20, -0x1p-12, 200000); \
    T(0x1p-130, 0x1p-120, 50000); T(0x1p-28, 0x1p-11, 50000); \
  } while (0)
#define CR(lo, hi, n) EXT1V(32, mathri_secf_cr, ref_sec, EXT_CR, lo, hi, n)
#define P0(lo, hi, n) EXT1V(32, mathri_secf_p0, ref_sec, 0, lo, hi, n)
#define IN(lo, hi, n) EXT1IN(32, mathri_secf_in, ref_sec, lo, hi, n)

/* one input, every scalar name */
static void at(float x) {
  if (x == 0 || !isfinite(x)) return;
  EXT1(32, mathri_secf_cr, ref_sec, EXT_CR, x, x, 1);
  EXT1(32, mathri_secf_p0, ref_sec, 0, x, x, 1);
  EXT1IN(32, mathri_secf_in, ref_sec, x, x, 1);
}

#define RANGES64(fn, acc) do { \
    EXT1V(64, fn, ref_sec, acc, 0x1p-1074, 0x1.fffffffffffffp1023, 200000); \
    EXT1V(64, fn, ref_sec, acc, -0x1.fffffffffffffp1023, -0x1p-1074, 200000); \
    EXT1V(64, fn, ref_sec, acc, 0x1p-30, 64, 200000); EXT1V(64, fn, ref_sec, acc, -0x1p40, -0x1p-26, 200000); \
    EXT1V(64, fn, ref_sec, acc, 0x1p-28, 0x1p-25, 50000); EXT1V(64, fn, ref_sec, acc, 0x1p-1026, 0x1p-1020, 50000); \
  } while (0)
static void at64(double x) {
  if (x == 0 || !isfinite(x)) return;
  EXT1(64, mathri_sec_p0, ref_sec, 0, x, x, 1);
}

int main(void) {
  RANGES(CR);
  RANGES(P0);
  RANGES(IN);
  for (int e = -149; e < 128; e++)
    for (int k = -3; k <= 3; k++) {
      float x = ext_f32(ext_b32(ldexpf(1, e)) + (uint32_t)k);
      at(x); at(-x);
    }
  for (int i = 1; i < 20000; i++) {
    float x = (float)(i * 0x1.921fb54442d18p0);
    at(x); at(-x); at(nextafterf(x, 0)); at(nextafterf(x, INFINITY));
  }
  EXT_BITS(mathri_secf_cr(0.0f), 1); EXT_BITS(mathri_secf_cr(-0.0f), 1);
  EXT_BITS(mathri_secf_in(0.0f).lo, 1); EXT_BITS(mathri_secf_in(-0.0f).hi, 1);
  EXT_BITS(mathri_secf_cr(INFINITY), NAN); EXT_BITS(mathri_secf_cr(-INFINITY), NAN);
  EXT_BITS(mathri_secf_cr(NAN), NAN); EXT_BITS(mathri_secf_in(NAN).lo, NAN);
  EXT_BITS(mathri_secf_in(INFINITY).lo, NAN); EXT_BITS(mathri_secf_in(-INFINITY).hi, NAN);
  RANGES64(mathri_sec_p0, 0);
  for (int e = -1074; e < 1024; e++)
    for (int k = -2; k <= 2; k++) {
      double x = ext_f64(ext_b64(ldexp(1, e)) + (uint64_t)k);
      at64(x); at64(-x);
    }
  for (int i = 1; i < 20000; i++) {
    double x = i * 0x1.921fb54442d18p0;
    at64(x); at64(-x); at64(nextafter(x, 0)); at64(nextafter(x, INFINITY));
  }
  EXT_BITS(mathri_sec_p0(0.0), 1); EXT_BITS(mathri_sec_p0(-0.0), 1);
  EXT_BITS(mathri_sec_p0(INFINITY), NAN); EXT_BITS(mathri_sec_p0(-INFINITY), NAN); EXT_BITS(mathri_sec_p0(NAN), NAN);
  return ext_done();
}
