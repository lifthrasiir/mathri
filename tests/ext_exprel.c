/* exprel, log1mexp, sqrt1pm1 (binary32 and binary64) and log1pmxf against MPFR (tests/ext.h): random
 * inputs, and the zones where the programs change formulas. */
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
  mpfr_init2(a, mpfr_get_prec(y) + 1200);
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
  EXT1V(32, mathri_log1mexpf_cr, ref_log1mexp, EXT_CR, -110, -0x1p-149, 200000);
  EXT1IN(32, mathri_log1mexpf_in, ref_log1mexp, -110, -0x1p-149, 200000);
  EXT1V(32, mathri_log1mexpf_cr, ref_log1mexp, EXT_CR, -2, -0.25, 100000);
  EXT1IN(32, mathri_log1mexpf_in, ref_log1mexp, -2, -0.25, 100000);
  EXT1V(32, mathri_log1mexpf_cr, ref_log1mexp, EXT_CR, -105, -103, 50000);
  EXT1IN(32, mathri_log1mexpf_in, ref_log1mexp, -105, -103, 50000);
  EXT1V(32, mathri_log1mexpf_cr, ref_log1mexp, EXT_CR, -max, -100, 50000);
  EXT1IN(32, mathri_log1mexpf_in, ref_log1mexp, -max, -100, 50000);
  EXT1V(32, mathri_log1pmxf_p0, ref_log1pmx, 0, -0x1.fffffep-1, max, 300000);
  EXT1V(32, mathri_log1pmxf_p0, ref_log1pmx, 0, -0x1.fffffep-1, 10, 200000);
  EXT1V(32, mathri_log1pmxf_p0, ref_log1pmx, 0, -0x1p-15, 0x1p-15, 100000);
  EXT1V(32, mathri_sqrt1pm1f_p0, ref_sqrt1pm1, 0, -1, max, 300000);
  EXT1V(32, mathri_sqrt1pm1f_p0, ref_sqrt1pm1, 0, -1, 10, 200000);
  EXT1V(32, mathri_sqrt1pm1f_p0, ref_sqrt1pm1, 0, -1, -0x1.fffp-1, 50000);
  const double max64 = 0x1.fffffffffffffp1023, min64 = 0x1p-1074;
  EXT1V(64, mathri_exprel_p3, ref_exprel, 3, -800, 0x1.662dae9df3736p+9, 60000);
  EXT1V(64, mathri_exprel_p3, ref_exprel, 3, -2, 2, 60000);
  EXT1V(64, mathri_exprel_p3, ref_exprel, 3, -0x1p-59, 0x1p-59, 20000);
  EXT1V(64, mathri_exprel_p3, ref_exprel, 3, -65, -63, 20000);
  EXT1V(64, mathri_exprel_p3, ref_exprel, 3, 708, 0x1.662dae9df3736p+9, 40000);
  EXT1V(64, mathri_exprel_p3, ref_exprel, 3, -max64, -0x1p1000, 20000);
  EXT1V(64, mathri_log1mexp_p3, ref_log1mexp, 3, -760, -min64, 60000);
  EXT1V(64, mathri_log1mexp_p3, ref_log1mexp, 3, -2, -0.1, 60000);
  EXT1V(64, mathri_log1mexp_p3, ref_log1mexp, 3, -41, -39, 20000);
  EXT1V(64, mathri_log1mexp_p3, ref_log1mexp, 3, -0x1p-59, -0x1p-61, 20000);
  EXT1V(64, mathri_log1mexp_p3, ref_log1mexp, 3, -max64, -740, 20000);
  EXT1V(64, mathri_sqrt1pm1_p2, ref_sqrt1pm1, 2, -1, max64, 60000);
  EXT1V(64, mathri_sqrt1pm1_p2, ref_sqrt1pm1, 2, -1, 3, 60000);
  EXT1V(64, mathri_sqrt1pm1_p2, ref_sqrt1pm1, 2, -1, -0x1.fffffffffffp-1, 20000);
  EXT1V(64, mathri_sqrt1pm1_p2, ref_sqrt1pm1, 2, -0x1p-59, 0x1p-59, 20000);
  EXT1V(64, mathri_sqrt1pm1_p2, ref_sqrt1pm1, 2, 0x1p108, 0x1p112, 20000);
  EXT_BITS(mathri_exprel_p3(NAN), NAN);
  EXT_BITS(mathri_exprel_p3(INFINITY), INFINITY);
  EXT_BITS(mathri_exprel_p3(-INFINITY), 0.0);
  EXT_BITS(mathri_exprel_p3(-0.0), 1);
  EXT_BITS(mathri_exprel_p3(0x1.662dae9df3737p+9), INFINITY);
  EXT_BITS(mathri_exprel_p3(max64), INFINITY);
  EXT_BITS(mathri_log1mexp_p3(NAN), NAN);
  EXT_BITS(mathri_log1mexp_p3(INFINITY), NAN);
  EXT_BITS(mathri_log1mexp_p3(min64), NAN);
  EXT_BITS(mathri_log1mexp_p3(-INFINITY), -0.0);
  EXT_BITS(mathri_log1mexp_p3(0.0), -INFINITY);
  EXT_BITS(mathri_log1mexp_p3(-0.0), -INFINITY);
  EXT_BITS(mathri_sqrt1pm1_p2(NAN), NAN);
  EXT_BITS(mathri_sqrt1pm1_p2(INFINITY), INFINITY);
  EXT_BITS(mathri_sqrt1pm1_p2(-INFINITY), NAN);
  EXT_BITS(mathri_sqrt1pm1_p2(-0x1.0000000000001p0), NAN);
  EXT_BITS(mathri_sqrt1pm1_p2(-1), -1);
  EXT_BITS(mathri_sqrt1pm1_p2(0.0), 0.0);
  EXT_BITS(mathri_sqrt1pm1_p2(-0.0), -0.0);
  EXT_BITS(mathri_sqrt1pm1_p2(3), 1);
  EXT_BITS(mathri_exprelf_p0(NAN), NAN);
  EXT_BITS(mathri_exprelf_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_exprelf_p0(-INFINITY), 0.0);
  EXT_BITS(mathri_exprelf_p0(0.0f), 1);
  EXT_BITS(mathri_exprelf_p0(-0.0f), 1);
  EXT_BITS(mathri_exprelf_p0(0x1.75086ap+6f), INFINITY);
  EXT_BITS(mathri_exprelf_p0(max), INFINITY);
  EXT_BITS(mathri_log1mexpf_cr(NAN), NAN);
  EXT_BITS(mathri_log1mexpf_in(NAN).lo, NAN);
  EXT_BITS(mathri_log1mexpf_in(NAN).hi, NAN);
  EXT_BITS(mathri_log1mexpf_cr(INFINITY), NAN);
  EXT_BITS(mathri_log1mexpf_in(INFINITY).lo, NAN);
  EXT_BITS(mathri_log1mexpf_in(INFINITY).hi, NAN);
  EXT_BITS(mathri_log1mexpf_cr(-INFINITY), -0.0);
  EXT_BITS(mathri_log1mexpf_in(-INFINITY).lo, -0.0);
  EXT_BITS(mathri_log1mexpf_in(-INFINITY).hi, -0.0);
  EXT_BITS(mathri_log1mexpf_cr(0.0f), -INFINITY);
  EXT_BITS(mathri_log1mexpf_in(0.0f).lo, -INFINITY);
  EXT_BITS(mathri_log1mexpf_in(0.0f).hi, -INFINITY);
  EXT_BITS(mathri_log1mexpf_cr(-0.0f), -INFINITY);
  EXT_BITS(mathri_log1mexpf_in(-0.0f).lo, -INFINITY);
  EXT_BITS(mathri_log1mexpf_in(-0.0f).hi, -INFINITY);
  EXT_BITS(mathri_log1mexpf_cr(0x1p-149f), NAN);
  EXT_BITS(mathri_log1mexpf_in(0x1p-149f).lo, NAN);
  EXT_BITS(mathri_log1mexpf_in(0x1p-149f).hi, NAN);
  EXT_BITS(mathri_log1mexpf_cr(3), NAN);
  EXT_BITS(mathri_log1mexpf_in(3).lo, NAN);
  EXT_BITS(mathri_log1mexpf_in(3).hi, NAN);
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
