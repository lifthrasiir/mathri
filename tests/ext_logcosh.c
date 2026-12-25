/* logcosh: log(cosh x), against MPFR (tests/ext.h, tools/check_ext.py). */
#include "ext.h"

/* log(1 + sinh(x)^2)/2 loses nothing near 0; from |x| = 1024 on, |x| - log 2. */
static void ref_logcosh(mpfr_t y, const mpfr_t x) {
  mpfr_t t;
  mpfr_init2(t, mpfr_get_prec(y));
  mpfr_set_ui(t, 1024, MPFR_RNDN);
  if (mpfr_cmpabs(x, t) < 0) {
    mpfr_sinh(t, x, MPFR_RNDN);
    mpfr_sqr(t, t, MPFR_RNDN);
    mpfr_log1p(y, t, MPFR_RNDN);
    mpfr_div_2ui(y, y, 1, MPFR_RNDN);
  } else {
    mpfr_const_log2(t, MPFR_RNDN);
    mpfr_abs(y, x, MPFR_RNDN);
    mpfr_sub(y, y, t, MPFR_RNDN);
  }
  mpfr_clear(t);
}

#define N 60000

int main(void) {
  EXT1V(32, mathri_logcoshf_p0, ref_logcosh, 0, -0x1.fffffep127, 0x1.fffffep127, N);
  EXT1V(32, mathri_logcoshf_p0, ref_logcosh, 0, -35, 35, N);
  EXT1V(32, mathri_logcoshf_p0, ref_logcosh, 0, -1, 1, N);
  EXT1V(32, mathri_logcoshf_p0, ref_logcosh, 0, -0x1p-5, 0x1p-5, N);
  EXT1V(32, mathri_logcoshf_p0, ref_logcosh, 0, 0x1p-7, 0x1p-6, N);
  EXT1V(32, mathri_logcoshf_p0, ref_logcosh, 0, 31, 33, N);
  EXT1V(32, mathri_logcoshf_p0, ref_logcosh, 0, -0x1p-60, 0x1p-60, N);
  EXT1V(32, mathri_logcoshf_p0, ref_logcosh, 0, 0x1p-76, 0x1p-60, N);
  EXT1(32, mathri_logcoshf_p7, ref_logcosh, 7, -35, 35, N);
  EXT_BITS(mathri_logcoshf_p0(0.0f), 0.0f);
  EXT_BITS(mathri_logcoshf_p0(-0.0f), 0.0f);
  EXT_BITS(mathri_logcoshf_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_logcoshf_p0(-INFINITY), INFINITY);
  EXT_BITS(mathri_logcoshf_p0(NAN), NAN);
  EXT_BITS(mathri_logcoshf_p0(0x1.fffffep127f), 0x1.fffffep127f);
  return ext_done();
}
