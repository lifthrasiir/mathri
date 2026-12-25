/* exprelf, log1mexpf, log1pmxf and sqrt1pm1f against MPFR (tests/ext.h): random inputs, and the
 * zones where the programs change formulas. */
#include "ext.h"

/* (e^x - 1)/x */
static void ref_exprel(mpfr_t y, const mpfr_t x) {
  if (mpfr_zero_p(x)) { mpfr_set_ui(y, 1, MPFR_RNDN); return; }
  mpfr_expm1(y, x, MPFR_RNDN);
  mpfr_div(y, y, x, MPFR_RNDN);
}
/* log(1 - e^x): 1 - e^x = -expm1(x) loses nothing; far below, -e^x, whose exponent MPFR must hold. */
static void ref_log1mexp(mpfr_t y, const mpfr_t x) {
  if (mpfr_cmp_si(x, -10000) < 0) { mpfr_set_si_2exp(y, -1, -10000, MPFR_RNDN); return; }
  if (mpfr_cmp_si(x, -1) < 0) {
    mpfr_exp(y, x, MPFR_RNDN);
    mpfr_neg(y, y, MPFR_RNDN);
    mpfr_log1p(y, y, MPFR_RNDN);
  } else {
    mpfr_expm1(y, x, MPFR_RNDN);
    mpfr_neg(y, y, MPFR_RNDN);
    mpfr_log(y, y, MPFR_RNDN);
  }
}
/* log(1 + x) - x, with the bits that cancel: at most 149. */
static void ref_log1pmx(mpfr_t y, const mpfr_t x) {
  mpfr_t a;
  mpfr_init2(a, mpfr_get_prec(y) + 200);
  mpfr_log1p(a, x, MPFR_RNDN);
  mpfr_sub(y, a, x, MPFR_RNDN);
  mpfr_clear(a);
}
/* sqrt(1 + x) - 1, by its definition, with the bits that cancel. */
static void ref_sqrt1pm1(mpfr_t y, const mpfr_t x) {
  mpfr_t a;
  mpfr_init2(a, mpfr_get_prec(y) + 400);
  mpfr_add_ui(a, x, 1, MPFR_RNDN);
  mpfr_sqrt(a, a, MPFR_RNDN);
  mpfr_sub_ui(y, a, 1, MPFR_RNDN);
  mpfr_clear(a);
}

int main(void) {
  const double max = 0x1.fffffep127;
  EXT1V(32, mathri_exprelf_p0, ref_exprel, 0, -200, 0x1.750868p+6, 300000);
  EXT1V(32, mathri_exprelf_p0, ref_exprel, 0, -0x1p-15, 0x1p-15, 100000);
  EXT1V(32, mathri_exprelf_p0, ref_exprel, 0, -65, -63, 50000);
  EXT1V(32, mathri_exprelf_p0, ref_exprel, 0, 93, 94, 50000);
  EXT1V(32, mathri_exprelf_p0, ref_exprel, 0, -max, -100, 50000);
  EXT1V(32, mathri_log1mexpf_p0, ref_log1mexp, 0, -110, -0x1p-149, 300000);
  EXT1V(32, mathri_log1mexpf_p0, ref_log1mexp, 0, -0x1p-15, -0x1p-17, 100000);
  EXT1V(32, mathri_log1mexpf_p0, ref_log1mexp, 0, -105, -103, 50000);
  EXT1V(32, mathri_log1mexpf_p0, ref_log1mexp, 0, -max, -100, 50000);
  EXT1V(32, mathri_log1pmxf_p0, ref_log1pmx, 0, -0x1.fffffep-1, max, 300000);
  EXT1V(32, mathri_log1pmxf_p0, ref_log1pmx, 0, -0x1.fffffep-1, 10, 200000);
  EXT1V(32, mathri_log1pmxf_p0, ref_log1pmx, 0, -0x1p-15, 0x1p-15, 100000);
  EXT1V(32, mathri_sqrt1pm1f_p0, ref_sqrt1pm1, 0, -1, max, 300000);
  EXT1V(32, mathri_sqrt1pm1f_p0, ref_sqrt1pm1, 0, -1, 10, 200000);
  EXT1V(32, mathri_sqrt1pm1f_p0, ref_sqrt1pm1, 0, -1, -0x1.fffp-1, 50000);
  EXT_BITS(mathri_exprelf_p0(NAN), NAN);
  EXT_BITS(mathri_exprelf_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_exprelf_p0(-INFINITY), 0.0);
  EXT_BITS(mathri_exprelf_p0(0.0f), 1);
  EXT_BITS(mathri_exprelf_p0(-0.0f), 1);
  EXT_BITS(mathri_exprelf_p0(0x1.75086ap+6f), INFINITY);
  EXT_BITS(mathri_exprelf_p0(max), INFINITY);
  EXT_BITS(mathri_log1mexpf_p0(NAN), NAN);
  EXT_BITS(mathri_log1mexpf_p0(INFINITY), NAN);
  EXT_BITS(mathri_log1mexpf_p0(-INFINITY), -0.0);
  EXT_BITS(mathri_log1mexpf_p0(0.0f), -INFINITY);
  EXT_BITS(mathri_log1mexpf_p0(-0.0f), -INFINITY);
  EXT_BITS(mathri_log1mexpf_p0(0x1p-149f), NAN);
  EXT_BITS(mathri_log1mexpf_p0(3), NAN);
  EXT_BITS(mathri_log1pmxf_p0(NAN), NAN);
  EXT_BITS(mathri_log1pmxf_p0(INFINITY), -INFINITY);
  EXT_BITS(mathri_log1pmxf_p0(-INFINITY), NAN);
  EXT_BITS(mathri_log1pmxf_p0(-1), -INFINITY);
  EXT_BITS(mathri_log1pmxf_p0(-0x1.000002p0f), NAN);
  EXT_BITS(mathri_log1pmxf_p0(0.0f), 0.0);
  EXT_BITS(mathri_log1pmxf_p0(-0.0f), 0.0);
  EXT_BITS(mathri_sqrt1pm1f_p0(NAN), NAN);
  EXT_BITS(mathri_sqrt1pm1f_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_sqrt1pm1f_p0(-INFINITY), NAN);
  EXT_BITS(mathri_sqrt1pm1f_p0(-1), -1);
  EXT_BITS(mathri_sqrt1pm1f_p0(-0x1.000002p0f), NAN);
  EXT_BITS(mathri_sqrt1pm1f_p0(0.0f), 0.0);
  EXT_BITS(mathri_sqrt1pm1f_p0(-0.0f), -0.0);
  EXT_BITS(mathri_sqrt1pm1f_p0(3), 1);
  return ext_done();
}
