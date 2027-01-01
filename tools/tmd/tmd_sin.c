/* Audit of the TMD axiom of the correctly rounded binary64 sin (Mathri/Sin/F64/CR/TMD.lean) against the
   hard-to-round cases published by CORE-MATH (src/binary64/sin/sin.wc).

   For every input x of the file (one binary64 per line, '#' starts a comment) with |x| >= 2^-26,
   it computes sin x with MPFR at 400 bits and the distance d(x) from sin x to the nearest
   rounding boundary of round-to-nearest (a midpoint between consecutive binary64 numbers of the
   binade of sin x; midpoints of other binades are at least 2^-55·|sin x| away), relative to |sin x|.
   It prints the smallest d(x) and how many inputs come within 2^-t·|sin x| for some t, and exits
   with 0 iff d(x) > 2^-BITS for every input (BITS = 120, the axiom's bound).

   The file lists every input whose sin has at least 39 to 46 identical bits after the round bit
   (depending on the range, see its comments), i.e. every input with d(x) < 2^-97 or so; the axiom
   rests on that claim of completeness.

     cc -O2 -o tmd_sin tools/tmd/tmd_sin.c -lmpfr -lgmp
     ./tmd_sin core-math/src/binary64/sin/sin.wc

   With the argument `in` it audits instead the strict axiom of `mathri_sin_in`
   (Mathri/Sin/F64/IN/TMD.lean): d(x) is the distance from sin x to the nearest binary64, relative
   to |sin x|, for |x| >= 2^-26. The searches behind the list look for inputs near binary64 numbers
   as well as midpoints (BaCSeL's -rnd_mode all). Every listed input but the axiom's 6 exceptions
   must be farther than 2^-124·|sin x|, and for the exceptions the words of RD(sin x) and RU(sin x)
   must be the stated ones (tools/tmd/tmd_in64.h).

   Below X0 = 0x1.7137449123d0bp-26, on [2^-26, X0): there x - x^3/6 < sin x < x and x^3/6 is
   below the spacing of the binary64 numbers under x, so sin x lies strictly between x and the one
   below it, pred(x). Its distance to x, x - sin x, grows with x, and its distance to pred(x)
   shrinks: d(x) is smallest at one end, and the tool checks both.

     ./tmd_sin in core-math/src/binary64/sin/sin.wc   # prints OK and exits with 0
*/
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>
#include "tmd_in64.h"

#define BITS 120

/* The exceptions of the strict axiom (Mathri/Sin/F64/IN/TMD.lean). */
static const in64_exc IN_EXC[] = {
  {0x3ebe0000000001c2, 0x3ebdfffffffff02e, 0x3ebdfffffffff02f}, /* 0x1.e0000000001c2p-20 */
  {0x3ece000000000708, 0x3ecdffffffffc0b8, 0x3ecdffffffffc0b9}, /* 0x1.e000000000708p-19 */
  {0x3fdfe767739d0f6d, 0x3fde9950730c4695, 0x3fde9950730c4696}, /* 0x1.fe767739d0f6dp-2 */
  {0x4046c6cbc45dc8de, 0x3fefffffffffffff, 0x3ff0000000000000}, /* 0x1.6c6cbc45dc8dep+5 */
  {0x416b951f1572eba5, 0xbff0000000000000, 0xbfefffffffffffff}, /* 0x1.b951f1572eba5p+23 */
  {0x7506ac5b262ca1ff, 0x3fefffffffffffff, 0x3ff0000000000000}, /* 0x1.6ac5b262ca1ffp+849 */
};

int main(int argc, char **argv) {
  if (argc == 3 && !strcmp(argv[1], "in"))
    return in64_run("sin", mpfr_sin, argv[2], 0x1p-26, 0x1.7137449123d0bp-26, 124, IN_EXC,
                    (int)(sizeof IN_EXC / sizeof IN_EXC[0])) != 0;
  if (argc != 2) { fprintf(stderr, "usage: %s [in] sin.wc\n", argv[0]); return 2; }
  FILE *in = fopen(argv[1], "r");
  if (!in) { perror(argv[1]); return 2; }
  mpfr_t X, S, F, T;
  mpfr_init2(X, 53);
  mpfr_inits2(400, S, F, T, (mpfr_ptr)0);
  char line[512];
  long n = 0, bad = 0, cnt[8] = {0};
  double worst = 0, worstx = 0;
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line || !isfinite(x)) continue;
    x = fabs(x);
    if (x < 0x1p-26) continue;
    n++;
    mpfr_set_d(X, x, MPFR_RNDN);
    mpfr_sin(S, X, MPFR_RNDN);
    mpfr_abs(S, S, MPFR_RNDN);
    /* |sin x| = (N + f)·2^(E-52), 2^E <= |sin x| < 2^(E+1), f in [0, 1) */
    long E = mpfr_get_exp(S) - 1;
    mpfr_mul_2si(F, S, 52 - E, MPFR_RNDN);
    mpfr_frac(F, F, MPFR_RNDN);
    mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
    mpfr_abs(T, T, MPFR_RNDN);       /* distance to the midpoint, in ulps */
    mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
    mpfr_div(T, T, S, MPFR_RNDN);    /* relative */
    double t = -log2(mpfr_get_d(T, MPFR_RNDN));
    for (int k = 0; k < 8; k++) if (t >= 106 + 2 * k) cnt[k]++;
    if (t > worst) { worst = t; worstx = x; }
    if (t >= BITS) { bad++; printf("within 2^-%d: %a (2^-%.3f)\n", BITS, x, t); }
  }
  printf("inputs with |x| >= 2^-26: %ld\n", n);
  for (int k = 0; k < 8; k++) printf("  within 2^-%d|sin x| of a midpoint: %ld\n", 106 + 2 * k, cnt[k]);
  printf("closest: %a, 2^-%.3f|sin x|\n", worstx, worst);
  printf("%s: every listed input is farther than 2^-%d|sin x|\n", bad ? "FAIL" : "OK", BITS);
  return bad != 0;
}
