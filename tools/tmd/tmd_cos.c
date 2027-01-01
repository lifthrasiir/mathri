/* Audit of the TMD axiom of the correctly rounded binary64 cos (Mathri/Cos/F64/CR/TMD.lean) against the
   hard-to-round cases published by CORE-MATH (src/binary64/cos/cos.wc).

   For every input x of the file (one binary64 per line, '#' starts a comment) with |x| >= 2^-27,
   it computes cos x with MPFR at 400 bits and the distance d(x) from cos x to the nearest
   rounding boundary of round-to-nearest (a midpoint between consecutive binary64 numbers of the
   binade of cos x; midpoints of other binades are at least 2^-55·|cos x| away), relative to |cos x|.
   It prints the smallest d(x) and how many inputs come within 2^-t·|cos x| for some t, and exits
   with 0 iff d(x) > 2^-BITS for every input (BITS = 120, the axiom's bound).

   The file lists every input whose cos has at least 43 to 54 identical bits after the round bit
   (depending on the range, see its comments), i.e. every input with d(x) < 2^-97 or so; the axiom
   rests on that claim of completeness.

     cc -O2 -o tmd_cos tools/tmd/tmd_cos.c -lmpfr -lgmp
     ./tmd_cos core-math/src/binary64/cos/cos.wc

   With the argument `in` it audits instead the strict axiom of `mathri_cos_in`
   (Mathri/Cos/F64/IN/TMD.lean): d(x) is the distance from cos x to the nearest binary64, relative
   to |cos x|, for |x| >= 2^-27. The searches behind the list look for inputs near binary64 numbers
   as well as midpoints (BaCSeL's -rnd_mode all). Every listed input but the axiom's 9 exceptions
   must be farther than 2^-124·|cos x|, and for the exceptions the words of RD(cos x) and RU(cos x)
   must be the stated ones (tools/tmd/tmd_in64.h).

   Below X0 = 0x1.6a09e667f3a63p-27, on [2^-27, X0): there 1 - x^2/2 < cos x < 1 and x^2/2 < 2^-54,
   so cos x lies strictly between 1 - 2^-53 and 1, at least 2^-54 from the first and x^2/2 - x^4/24
   from the second, which grows with x: d(x) is smallest at one end, and the tool checks both.

     ./tmd_cos in core-math/src/binary64/cos/cos.wc   # prints OK and exits with 0
*/
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>
#include "tmd_in64.h"

#define BITS 120

/* The exceptions of the strict axiom (Mathri/Cos/F64/IN/TMD.lean). */
static const in64_exc IN_EXC[] = {
  {0x3e88000000000009, 0x3fefffffffffff70, 0x3fefffffffffff71}, /* 0x1.8000000000009p-23 */
  {0x3e98000000000024, 0x3feffffffffffdc0, 0x3feffffffffffdc1}, /* 0x1.8000000000024p-22 */
  {0x3ea8000000000090, 0x3feffffffffff700, 0x3feffffffffff701}, /* 0x1.800000000009p-21 */
  {0x3eb20000000000f3, 0x3fefffffffffebc0, 0x3fefffffffffebc1}, /* 0x1.20000000000f3p-20 */
  {0x3eb8000000000240, 0x3fefffffffffdc00, 0x3fefffffffffdc01}, /* 0x1.800000000024p-20 */
  {0x3ebe000000000465, 0x3fefffffffffc7c0, 0x3fefffffffffc7c1}, /* 0x1.e000000000465p-20 */
  {0x3ec20000000003cc, 0x3fefffffffffaf00, 0x3fefffffffffaf01}, /* 0x1.20000000003ccp-19 */
  {0x4056c6cbc45dc8de, 0xbff0000000000000, 0xbfefffffffffffff}, /* 0x1.6c6cbc45dc8dep+6 */
  {0x7516ac5b262ca1ff, 0xbff0000000000000, 0xbfefffffffffffff}, /* 0x1.6ac5b262ca1ffp+850 */
};

int main(int argc, char **argv) {
  if (argc == 3 && !strcmp(argv[1], "in"))
    return in64_run("cos", mpfr_cos, argv[2], 0x1p-27, 0x1.6a09e667f3a63p-27, 124, IN_EXC,
                    (int)(sizeof IN_EXC / sizeof IN_EXC[0])) != 0;
  if (argc != 2) { fprintf(stderr, "usage: %s [in] cos.wc\n", argv[0]); return 2; }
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
    if (x < 0x1p-27) continue;
    n++;
    mpfr_set_d(X, x, MPFR_RNDN);
    mpfr_cos(S, X, MPFR_RNDN);
    mpfr_abs(S, S, MPFR_RNDN);
    /* |cos x| = (N + f)·2^(E-52), 2^E <= |cos x| < 2^(E+1), f in [0, 1) */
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
  printf("inputs with |x| >= 2^-27: %ld\n", n);
  for (int k = 0; k < 8; k++) printf("  within 2^-%d|cos x| of a midpoint: %ld\n", 106 + 2 * k, cnt[k]);
  printf("closest: %a, 2^-%.3f|cos x|\n", worstx, worst);
  printf("%s: every listed input is farther than 2^-%d|cos x|\n", bad ? "FAIL" : "OK", BITS);
  return bad != 0;
}
