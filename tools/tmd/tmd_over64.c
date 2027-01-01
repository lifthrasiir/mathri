/* Audit of the TMD axiom Mathri.TMD.compoundn_over_tmd (Mathri/Compoundn/F64/CR/TMD.lean): for
   every odd n from 1 to 13113 and every positive finite binary64 b,

       |b^n - 2^1024| > 2^-60 * 2^1024.

   It says that b^n is never near the overflow threshold of binary64, so that the overflow test of
   the directed modes of mathri_compoundn_cr (compoundn_over) never has to decide such a case.

   Two values of b per n suffice. Let r = 2^(1024/n), lo the largest number of 53 bits (with an
   unbounded exponent) at most r, and hi the next one above lo. No number of 53 bits lies strictly
   between lo and hi, so every positive binary64 b has b <= lo or b >= hi. As b -> b^n increases
   on b > 0 and lo^n <= 2^1024 <= hi^n:

       b <= lo  gives  2^1024 - b^n >= 2^1024 - lo^n >= 0,
       b >= hi  gives  b^n - 2^1024 >= hi^n - 2^1024 >= 0,

   so |b^n - 2^1024| is at least the smaller of |lo^n - 2^1024| and |hi^n - 2^1024|. MPFR rounds
   the n-th root correctly, so rounding it down to 53 bits gives lo exactly. For n = 1, r itself
   is 2^1024: lo is then taken one step below r, the largest finite binary64, and hi = r is not a
   binary64 and is not checked. For odd n > 1, r is irrational, so lo < r < hi.

   Each power is computed with 256 bits, correctly rounded: its relative error is at most 2^-256,
   and the subtraction of 2^1024 from a number within a factor 2 of it is exact. So a computed
   relative distance above 2^-60 + 2^-200 proves the bound.

   It prints the closest case, 2^-55.96 at n = 161, b = 0x1.489d15e9a9cdep+6 (4 bits from the
   bound), and exits with 0 iff every distance is above the bound.

     cc -O2 -o tmd_over64 tools/tmd/tmd_over64.c -lmpfr -lgmp -lm
     ./tmd_over64                       # under a second; prints OK and exits with 0 */
#include <float.h>
#include <math.h>
#include <mpfr.h>
#include <stdio.h>

#define NMAX 13113

int main(void) {
  mpfr_t big, lo, hi, p, d, bound, best;
  mpfr_inits2(53, lo, hi, (mpfr_ptr)0);
  mpfr_inits2(256, big, p, d, bound, best, (mpfr_ptr)0);
  mpfr_set_ui_2exp(big, 1, 1024, MPFR_RNDN);
  /* bound = 2^-60 + 2^-200, exact in 256 bits */
  mpfr_set_ui_2exp(bound, 1, -60, MPFR_RNDN);
  mpfr_set_ui_2exp(d, 1, -200, MPFR_RNDN);
  mpfr_add(bound, bound, d, MPFR_RNDN);
  mpfr_set_inf(best, 1);
  unsigned long bad = 0, checked = 0, worst_n = 0;
  double worst_b = 0;
  for (unsigned long n = 1; n <= NMAX; n += 2) {
    mpfr_rootn_ui(lo, big, n, MPFR_RNDD);
    if (mpfr_cmp_ui_2exp(lo, 1, 1024) >= 0) mpfr_nextbelow(lo);
    mpfr_set(hi, lo, MPFR_RNDN);
    mpfr_nextabove(hi);
    for (int i = 0; i < 2; i++) {
      mpfr_ptr b = i ? hi : lo;
      if (mpfr_cmp_ui_2exp(b, 1, 1024) >= 0) continue; /* not a binary64 */
      mpfr_pow_ui(p, b, n, MPFR_RNDN);
      mpfr_sub(d, p, big, MPFR_RNDN);
      mpfr_abs(d, d, MPFR_RNDN);
      mpfr_div_2ui(d, d, 1024, MPFR_RNDN);
      checked++;
      if (!mpfr_greater_p(d, bound)) {
        bad++;
        mpfr_printf("FAIL n=%lu b=%a: distance %.6Re\n", n, mpfr_get_d(b, MPFR_RNDN), d);
      }
      if (mpfr_less_p(d, best)) {
        mpfr_set(best, d, MPFR_RNDN);
        worst_n = n;
        worst_b = mpfr_get_d(b, MPFR_RNDN);
      }
    }
  }
  mpfr_log2(d, best, MPFR_RNDN);
  printf("%lu values of b; closest: 2^%.2f at n=%lu b=%a\n", checked, mpfr_get_d(d, MPFR_RNDN),
         worst_n, worst_b);
  mpfr_clears(big, lo, hi, p, d, bound, best, (mpfr_ptr)0);
  if (bad) return 1;
  puts("OK");
  return 0;
}
