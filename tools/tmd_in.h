/*
 * The punctured table-maker's-dilemma test of the interval versions (`mathri_<f>_in`), shared by
 * the tools/tmd_*.c that take the argument `in`.
 *
 * For an exact result f enclosed in [lo, hi] (128 bits, directed roundings; lo = hi when f is exact
 * at 128 bits) and a bound b (rounded up), `in_hard` returns 0 when no binary32 other than f itself
 * lies within b of f: the smallest binary32 at or above lo - b is beyond the greatest at or below
 * hi + b, or both are f. Otherwise it returns 1 with the words of RD(f) and RU(f), the ends of the
 * enclosure of f (equal when f is a binary32), which both ends of [lo, hi] must agree on.
 * mpfr_get_flt rounds to binary32 with its subnormals, and to ±∞ past the largest finite value in
 * the direction of the rounding.
 */
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t in_f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

static int in_hard(mpfr_t lo, mpfr_t hi, int exact, mpfr_t b, mpfr_t t, uint32_t x,
                   uint32_t *rd, uint32_t *ru) {
  mpfr_sub(t, lo, b, MPFR_RNDD);
  float yu = mpfr_get_flt(t, MPFR_RNDU);
  mpfr_add(t, hi, b, MPFR_RNDU);
  float yd = mpfr_get_flt(t, MPFR_RNDD);
  if (yu > yd) return 0;
  if (exact && yu == yd && mpfr_cmp_d(lo, (double)yu) == 0) return 0;
  float d1 = mpfr_get_flt(lo, MPFR_RNDD), d2 = mpfr_get_flt(hi, MPFR_RNDD);
  float u1 = mpfr_get_flt(lo, MPFR_RNDU), u2 = mpfr_get_flt(hi, MPFR_RNDU);
  if (in_f2u(d1) != in_f2u(d2) || in_f2u(u1) != in_f2u(u2)) {
    fprintf(stderr, "RD or RU not decided at 0x%08x\n", x); exit(1);
  }
  *rd = in_f2u(d1); *ru = in_f2u(u1);
  return 1;
}
