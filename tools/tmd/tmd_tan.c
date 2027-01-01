/* Audit of the TMD axiom of the correctly rounded binary64 tan (Mathri/Tan/F64/CR/TMD.lean) against the
   hard-to-round cases published by CORE-MATH (src/binary64/tan/tan.wc).

   For every input x of the file (one binary64 per line, '#' starts a comment) with |x| >= 2^-27,
   it computes tan x with MPFR at 400 bits and the distance d(x) from tan x to the nearest
   rounding boundary of round-to-nearest (a midpoint between consecutive binary64 numbers of the
   binade of tan x; midpoints of other binades are at least 2^-55·|tan x| away), relative to |tan x|.
   It prints the smallest d(x) and how many inputs come within 2^-t·|tan x| for some t, and exits
   with 0 iff d(x) > 2^-BITS for every input but HARD_X (BITS = 122, the axiom's bound), and
   tan(HARD_X) rounds to HARD_Y, the axiom's exception.

   Coverage. The file lists every input whose tan has at least 43 identical bits after the round
   bit (i.e. every input with d(x) < 2^-96 or so), in two searches: BaCSeL on
   [X0, 10.5·pi) with X0 = 0x1.d12ed0af1a27ep-27, and the search of Lefèvre, Ly and Zimmermann
   (ARITH 2026) on [2^4, 2^1024). The axiom rests on that claim of completeness.

   Below X0, on [2^-27, X0): there ulp(x) = 2^-79 and x < tan x, and tan x - x increases with x, so
   the distance from tan x to the midpoint x + 2^-80 above it decreases with x as long as tan x stays
   below it. The tool checks that tan(X0 - 2^-79) is below its midpoint by more than 2^-BITS·|tan x|:
   then so is every tan x for x in [2^-27, X0), and the other midpoint, x - 2^-80, is farther.

     cc -O2 -o tmd_tan tools/tmd/tmd_tan.c -lmpfr -lgmp
     ./tmd_tan core-math/src/binary64/tan/tan.wc

   With the argument `in` it audits instead the strict axiom of `mathri_tan_in`
   (Mathri/Tan/F64/IN/TMD.lean): d(x) is the distance from tan x to the nearest binary64, relative
   to |tan x|, for |x| >= 2^-27. The searches behind the list look for inputs near binary64 numbers
   as well as midpoints (BaCSeL's -rnd_mode all). Every listed input but the axiom's 2 exceptions
   must be farther than 2^-122·|tan x|, and for the exceptions the words of RD(tan x) and RU(tan x)
   must be the stated ones (tools/tmd/tmd_in64.h).

   Below X0 = 0x1.d12ed0af1a27ep-27, on [2^-27, X0): there x < tan x < x + x^3/2 and x^3/2 is below
   the spacing 2^-79 of the binary64 numbers above x, so tan x lies strictly between x and the next
   one, succ(x). Its distance to x, tan x - x, grows with x, and its distance to succ(x) shrinks:
   d(x) is smallest at one end, and the tool checks both.

     ./tmd_tan in core-math/src/binary64/tan/tan.wc   # prints OK and exits with 0
*/
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>
#include "tmd_in64.h"

#define BITS 122
#define HARD_X 0x1.dffffffffff1fp-22
#define HARD_Y 0x1.e000000000151p-22

static mpfr_t X, S, F, T;

/* -log2 of the distance from tan x to the nearest midpoint of its binade, relative to |tan x|; with
   *above set when tan x lies above that midpoint. */
static double dist(double x, int *above) {
  mpfr_set_d(X, x, MPFR_RNDN);
  mpfr_tan(S, X, MPFR_RNDN);
  mpfr_abs(S, S, MPFR_RNDN);
  /* |tan x| = (N + f)·2^(E-52), 2^E <= |tan x| < 2^(E+1), f in [0, 1) */
  long E = mpfr_get_exp(S) - 1;
  mpfr_mul_2si(F, S, 52 - E, MPFR_RNDN);
  mpfr_frac(F, F, MPFR_RNDN);
  mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
  if (above) *above = mpfr_sgn(T) > 0;
  mpfr_abs(T, T, MPFR_RNDN);       /* distance to the midpoint, in ulps */
  mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
  mpfr_div(T, T, S, MPFR_RNDN);    /* relative */
  return -log2(mpfr_get_d(T, MPFR_RNDN));
}

/* The exceptions of the strict axiom (Mathri/Tan/F64/IN/TMD.lean). */
static const in64_exc IN_EXC[] = {
  {0x3eadfffffffffc7c, 0x3eae000000000545, 0x3eae000000000546}, /* 0x1.dfffffffffc7cp-21 */
  {0x3ebdfffffffff1f0, 0x3ebe000000001517, 0x3ebe000000001518}, /* 0x1.dfffffffff1fp-20 */
};

int main(int argc, char **argv) {
  if (argc == 3 && !strcmp(argv[1], "in"))
    return in64_run("tan", mpfr_tan, argv[2], 0x1p-27, 0x1.d12ed0af1a27ep-27, 122, IN_EXC,
                    (int)(sizeof IN_EXC / sizeof IN_EXC[0])) != 0;
  if (argc != 2) { fprintf(stderr, "usage: %s [in] tan.wc\n", argv[0]); return 2; }
  FILE *in = fopen(argv[1], "r");
  if (!in) { perror(argv[1]); return 2; }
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
    double t = dist(x, NULL);
    if (x == HARD_X) { printf("exception %a: 2^-%.3f|tan x|\n", x, t); continue; }
    for (int k = 0; k < 8; k++) if (t >= 106 + 2 * k) cnt[k]++;
    if (t > worst) { worst = t; worstx = x; }
    if (t >= BITS) { bad++; printf("within 2^-%d: %a (2^-%.3f)\n", BITS, x, t); }
  }
  printf("inputs with |x| >= 2^-27: %ld\n", n);
  for (int k = 0; k < 8; k++) printf("  within 2^-%d|tan x| of a midpoint: %ld\n", 106 + 2 * k, cnt[k]);
  printf("closest: %a, 2^-%.3f|tan x|\n", worstx, worst);

  /* below X0 */
  double x1 = nextafter(0x1.d12ed0af1a27ep-27, 0), lo = 0x1p-27;
  int above, above0;
  double t1 = dist(x1, &above);
  (void)dist(0x1.d12ed0af1a27ep-27, &above0);
  int below_ok = !above && t1 < BITS && x1 >= lo && x1 - lo < 0x1p-27;
  printf("below 0x1.d12ed0af1a27ep-27: tan(%a) is %s its midpoint by 2^-%.3f|tan x|%s\n", x1,
         above ? "above" : "below", t1, above0 ? " (and tan(X0) is above its own)" : "");
  if (!below_ok) bad++;
  /* the exception */
  mpfr_set_d(X, HARD_X, MPFR_RNDN);
  mpfr_t Y; mpfr_init2(Y, 53);
  mpfr_tan(Y, X, MPFR_RNDN);
  int hard_ok = mpfr_get_d(Y, MPFR_RNDN) == HARD_Y;
  printf("RN(tan(%a)) = %a: %s\n", HARD_X, mpfr_get_d(Y, MPFR_RNDN), hard_ok ? "as stated" : "WRONG");
  if (!hard_ok) bad++;
  printf("%s: every listed input but the exception, and every input in [2^-27, "
         "0x1.d12ed0af1a27ep-27), is farther than 2^-%d|tan x|\n", bad ? "FAIL" : "OK", BITS);
  return bad != 0;
}
