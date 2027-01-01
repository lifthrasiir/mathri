/* Audit of the TMD axiom of the correctly rounded binary64 exp (Mathri/Exp/F64/CR/TMD.lean)
   against the hard-to-round cases published by CORE-MATH (src/binary64/exp/exp.wc,
   https://gitlab.inria.fr/core-math/core-math).

   For every input x with -1075·log 2 < x < 1024·log 2 and |x| >= 2^-56 it computes e^x with MPFR
   at 400 bits and the distance d(x) from e^x to the nearest rounding boundary of round-to-nearest
   (a midpoint between consecutive binary64 numbers, on the subnormal grid below 2^-1022), relative
   to e^x. It prints the smallest d(x) and exits with 0 iff d(x) > 2^-118 for every input. The ends
   are tested on e^x itself: the input is in the range iff 2^-1075 < e^x < 2^1024.

   The file lists inputs of both signs. Besides them the tool checks the 2^20 inputs on each side
   of the two crossings of tiny inputs, where e^x passes the midpoints 1 - 2^-54 (x about -2^-54)
   and 1 + 2^-53 (x about 2^-53): there e^x is 1 + x up to 2^-106, and consecutive inputs move it
   by about 2^-106, so these are the inputs nearest to the midpoints.

     cc -O2 -o tmd_exp tools/tmd/tmd_exp.c -lmpfr -lgmp
     ./tmd_exp core-math/src/binary64/exp/exp.wc     # prints OK and exits with 0

   With the argument `in` it audits instead the strict axiom of `mathri_exp_in`
   (Mathri/Exp/F64/IN/TMD.lean): d(x) is the distance from e^x to the nearest binary64 (on the
   subnormal grid below 2^-1022), relative to e^x, for -1074·log 2 <= x < 1024·log 2 (the range
   where 2^-1074 <= e^x < 2^1024) and |x| >= 2^-53. The bound has two tiers: 2^-118 from |x| >= 2^-38
   up, and 2^-160 for 2^-53 <= |x| < 2^-38, where e^x = 1 + x + x^2/2 + ... comes close to the
   binary64 numbers next to 1 in families (x near ±2^-k), which the program decides with a Taylor
   polynomial of error below 2^-164. The searches behind the list (BaCSeL's -rnd_mode all) look for
   both kinds of hard cases, in every binade. Besides them the tool checks the 2^20 inputs around
   the crossings of e^x with 1 + 2^-52 (x about 2^-52) and 1 - 2^-53 (x about -2^-53), and the 2^16
   on each side of every power of two ±2^k, -53 <= k <= -38. Every input within the bound of a
   binary64 is printed with the words of RD(e^x) and RU(e^x), and the tool then fails: the axiom
   has no exceptions. The closest input of each tier is printed.

     ./tmd_exp in core-math/src/binary64/exp/exp.wc  # prints OK and exits with 0
*/
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

enum { BITS = 118 };

static mpfr_t X, S, F, T;
static long n, bad;
static double worst, worstx;
static int in_mode;
/* in_mode: the closest input of the second tier (2^-53 <= |x| < 2^-38) */
static double worst2, worstx2;

static uint64_t d2u(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }

static void check(double x) {
  if (!isfinite(x) || fabs(x) < (in_mode ? 0x1p-53 : 0x1p-56) || fabs(x) > 750) return;
  int tier2 = in_mode && fabs(x) < 0x1p-38;
  int bits = tier2 ? 160 : BITS;
  mpfr_set_d(X, x, MPFR_RNDN);
  mpfr_exp(S, X, MPFR_RNDN);
  if (mpfr_cmp_ui_2exp(S, 1, 1024) >= 0) return;
  if (in_mode ? mpfr_cmp_ui_2exp(S, 1, -1074) < 0 : mpfr_cmp_ui_2exp(S, 1, -1075) <= 0) return;
  n++;
  /* e^x = (N + g)·2^(E-52), 2^E <= e^x < 2^(E+1) (E >= -1022), g in [0, 1) */
  long E = mpfr_get_exp(S) - 1;
  if (E < -1022) E = -1022;
  mpfr_mul_2si(F, S, 52 - E, MPFR_RNDN);
  mpfr_frac(F, F, MPFR_RNDN);
  if (in_mode) { /* distance to the nearest binary64, in ulps */
    if (mpfr_cmp_d(F, 0.5) > 0) mpfr_ui_sub(T, 1, F, MPFR_RNDN); else mpfr_set(T, F, MPFR_RNDN);
  } else {
    mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
    mpfr_abs(T, T, MPFR_RNDN); /* distance to the midpoint, in ulps */
  }
  mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
  mpfr_div(T, T, S, MPFR_RNDN); /* relative */
  double t = -log2(mpfr_get_d(T, MPFR_RNDN));
  if (tier2) { if (t > worst2) { worst2 = t; worstx2 = x; } }
  else if (t > worst) { worst = t; worstx = x; }
  if (t >= bits) {
    bad++;
    if (in_mode)
      printf("within 2^-%d: %a (2^-%.3f), RD 0x%016llx, RU 0x%016llx\n", bits, x, t,
             (unsigned long long)d2u(mpfr_get_d(S, MPFR_RNDD)),
             (unsigned long long)d2u(mpfr_get_d(S, MPFR_RNDU)));
    else
      printf("within 2^-%d: %a (2^-%.3f)\n", bits, x, t);
  }
}

/* The 2^k inputs on each side of the input nearest to c. */
static void around_k(double c, int k) {
  double lo = c, hi = c;
  check(c);
  for (int i = 0; i < 1 << k; i++) {
    lo = nextafter(lo, -INFINITY); hi = nextafter(hi, INFINITY);
    check(lo); check(hi);
  }
}

static void around(double c) { around_k(c, 20); }

int main(int argc, char **argv) {
  in_mode = argc == 3 && !strcmp(argv[1], "in");
  if (argc != 2 + in_mode) { fprintf(stderr, "usage: %s [in] exp.wc\n", argv[0]); return 2; }
  const char *path = argv[1 + in_mode];
  FILE *in = fopen(path, "r");
  if (!in) { perror(path); return 2; }
  mpfr_init2(X, 53);
  mpfr_inits2(400, S, F, T, (mpfr_ptr)0);
  char line[512];
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line) continue;
    check(x);
  }
  if (in_mode) {
    around(-0x1p-53);
    around(0x1p-52);
    for (int k = -53; k <= -38; k++) { around_k(ldexp(1, k), 16); around_k(-ldexp(1, k), 16); }
    around(0x1.62e42fefa39efp+9);
    around(-0x1.74385446d71c3p+9);
  } else {
    around(-0x1p-54);
    around(0x1p-53);
    around(0x1.62e42fefa39efp+9);
    around(-0x1.74910d52d3052p+9);
  }
  printf("exp: %ld inputs\n", n);
  if (in_mode) {
    printf("closest from 2^-38 up: %a, 2^-%.3f·e^x\n", worstx, worst);
    printf("closest in [2^-53, 2^-38): %a, 2^-%.3f·e^x\n", worstx2, worst2);
    printf("%s: every input is farther than 2^-%d·e^x (2^-160·e^x below 2^-38) from a binary64\n",
           bad ? "FAIL" : "OK", BITS);
  } else {
    printf("closest: %a, 2^-%.3f·e^x\n", worstx, worst);
    printf("%s: every input is farther than 2^-%d·e^x\n", bad ? "FAIL" : "OK", BITS);
  }
  return bad != 0;
}
