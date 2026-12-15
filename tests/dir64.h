/* The directed modes of a binary64 function (-DMATHRI_TEST_DIR, build with -frounding-math): called
 * in round-down, round-up and round-toward-zero, FN must give F(x) rounded in that mode and leave the
 * mode as it was. F(x) is MPFR's rounded down at 256 bits (s, with its ternary value inex), whose
 * directed roundings to binary64 are those of F(x), with hi the next binary64 above lo when F(x) is
 * no binary64 but within 2^-256 of one; NaN and the overflows as MPFR has them.
 *
 *   DIR64_CHECK(s, inex, call, bad): bad is set when `call` (an expression, evaluated in each mode)
 *   gives a wrong result in some mode. */
#ifndef MATHRI_TEST_DIR64_H
#define MATHRI_TEST_DIR64_H
#include <fenv.h>
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <string.h>

static inline uint64_t dir64_u(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }

/* The results in RD, RU and RZ of the value rounded down to s (inex its ternary value). */
static inline void dir64_want(const mpfr_t s, int inex, double want[3]) {
  double lo = mpfr_get_d(s, MPFR_RNDD), hi = mpfr_get_d(s, MPFR_RNDU);
  if (inex != 0 && lo == hi) hi = nextafter(hi, INFINITY);
  want[0] = lo; want[1] = hi; want[2] = signbit(lo) ? hi : lo;
}

#define DIR64_CHECK(s, inex, call, bad) do { \
    static const int dir64_modes_[3] = {FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO}; \
    double dir64_w_[3]; \
    dir64_want((s), (inex), dir64_w_); \
    for (int dir64_m_ = 0; dir64_m_ < 3; dir64_m_++) { \
      fesetround(dir64_modes_[dir64_m_]); \
      double dir64_y_ = (call); \
      int dir64_kept_ = fegetround() == dir64_modes_[dir64_m_]; \
      fesetround(FE_TONEAREST); \
      if (!dir64_kept_ || (dir64_u(dir64_y_) != dir64_u(dir64_w_[dir64_m_]) && \
                           !(isnan(dir64_y_) && isnan(dir64_w_[dir64_m_])))) (bad) = 1; \
    } \
  } while (0)
#endif
