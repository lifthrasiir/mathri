/* The words IEEE 754-2019 (9.2.1) gives sinpi (kind 0), cospi (1) and tanpi (2) at their zeros and
 * poles, independently of MPFR and of the rounding mode:
 *   sinpi(n) = ±0 with the sign of x;  cospi(n + 1/2) = +0;
 *   tanpi(+n) = +0 (n even), -0 (n odd), tanpi(-n) = -tanpi(n);  tanpi(n + 1/2) = +inf (n even),
 *   -inf (n odd).
 * The reference tables store a zero as +0 (tests/reftab.h), so the harnesses take these words apart.
 * PIF_KIND: the kind of the family a test is built for (-DMATHRI_TEST_SINPI, ...), if any. */
#ifndef MATHRI_TESTS_PIF_IEEE_H
#define MATHRI_TESTS_PIF_IEEE_H
#include <math.h>
#include <stdint.h>
#include <string.h>

/* The IEEE word at a zero or pole of x (finite), or -1 if x is neither. */
static inline int64_t pif_special(int kind, float x) {
  uint32_t sign;
  memcpy(&sign, &x, 4);
  sign &= 0x80000000u;
  float a = fabsf(x);
  int integer = floorf(a) == a;
  int half = !integer && floorf(2 * a) == 2 * a;
  /* the parity of n = floor(a); a < 2^24 when it is odd */
  int odd = a < 0x1p24f && ((uint32_t)a & 1);
  if (kind == 0 && integer) return sign;
  if (kind == 1 && half) return 0;
  if (kind == 2) {
    if (integer) return sign ^ (odd ? 0x80000000u : 0);
    /* x = ±(m + 1/2), m = floor(a): n = m for x > 0, n = -m - 1 for x < 0 */
    if (half) return 0x7f800000u | ((odd ^ (sign != 0)) ? 0x80000000u : 0);
  }
  return -1;
}

#if defined MATHRI_TEST_SINPI
#define PIF_KIND 0
#elif defined MATHRI_TEST_COSPI
#define PIF_KIND 1
#elif defined MATHRI_TEST_TANPI
#define PIF_KIND 2
#endif
#endif
