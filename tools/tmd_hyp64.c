/* Audit of the hard-to-round cases of the binary64 sinh, cosh, tanh, asinh, acosh and atanh
   against the lists published by CORE-MATH (src/binary64/<f>/<f>.wc,
   https://gitlab.inria.fr/core-math/core-math).

   The files list inputs x, one per line (hexadecimal, '#' starts a comment). For each listed x, both
   signs where in the domain (acosh: x >= 1; atanh: |x| < 1), it computes y = f(x) with MPFR at 420
   bits and the distance d from y to the nearest rounding boundary of round-to-nearest (a midpoint
   between consecutive binary64 numbers), relative to |y|. It prints every input with d <= 2^-BITS
   and the smallest d, and exits with 0 iff d > 2^-BITS for every input (BITS = 118 by default).
   Skipped inputs:
   - y = 0 (acosh 1) and y a binary64 number (cosh 0): nothing to round;
   - sinh and cosh with |y| >= 2^1024: overflow;
   - sinh, tanh and asinh with |x| < 2^-26, atanh with |x| < 2^-27: the programs return x there,
     which is shown analytically, not by this audit.

   Besides the list it checks the 2^20 inputs on each side of the ends of the program's branches, both
   signs: sinh, cosh, tanh: 2^-26, 2^-27, 1/8, 26, 19, the overflow word 0x408633ce8fb9f87d (only
   below) and, for tanh, 0x40330fc1931f09ca; asinh: 2^-26, 2^25, 1; acosh: 1 (only above), 2^25;
   atanh: 2^-26, 1/2, 1 (only below), 2^-27, and 0x1.d12ed0af1a27fp-27. On [2^-27, 2^-26),
   artanh x - x runs from 0.08 to 0.67 ulp of x, so artanh x crosses a rounding boundary once, near
   that word (x³/3 = 2^-80), and the words around it are the closest there.

     cc -O2 -o build/tmd/tmd_hyp64.exe tools/tmd_hyp64.c -lmpfr -lgmp
     build/tmd/tmd_hyp64.exe sinh core-math/src/binary64/sinh/sinh.wc [BITS]   # prints OK, exits with 0

   With BITS = 118, the closest come within 2^-110.09 (sinh), 2^-110.65 (cosh), 2^-115.02 (asinh and
   acosh, both at 0x1.fd15daa6ce332p+731) and 2^-109.20 (atanh). tanh has one input closer, both
   signs, listed by CORE-MATH: 0x1.e0000000000e1p-22, within 2^-132.43; every other is farther than
   2^-118.
*/
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

enum { SINH, COSH, TANH, ASINH, ACOSH, ATANH };
static int fn, BITS = 118;
static mpfr_t X, Y, F, T;
static long n, bad;
static double worst, worstx;

static void check(double x) {
  if (!isfinite(x)) return;
  if (fn == ACOSH && x < 1) return;
  if (fn == ATANH && fabs(x) >= 1) return;
  if ((fn == SINH || fn == TANH || fn == ASINH) && fabs(x) < 0x1p-26) return;
  if (fn == ATANH && fabs(x) < 0x1p-27) return;
  mpfr_set_d(X, x, MPFR_RNDN);
  switch (fn) {
  case SINH: mpfr_sinh(Y, X, MPFR_RNDN); break;
  case COSH: mpfr_cosh(Y, X, MPFR_RNDN); break;
  case TANH: mpfr_tanh(Y, X, MPFR_RNDN); break;
  case ASINH: mpfr_asinh(Y, X, MPFR_RNDN); break;
  case ACOSH: mpfr_acosh(Y, X, MPFR_RNDN); break;
  default: mpfr_atanh(Y, X, MPFR_RNDN); break;
  }
  if (mpfr_zero_p(Y) || !mpfr_number_p(Y)) return;
  if (mpfr_get_exp(Y) > 1024) return; /* overflow */
  /* |y| = (N + g)·2^(E-52), 2^E <= |y| < 2^(E+1), g in [0, 1) */
  long E = mpfr_get_exp(Y) - 1;
  if (E < -1022) E = -1022;
  mpfr_abs(F, Y, MPFR_RNDN);
  mpfr_mul_2si(F, F, 52 - E, MPFR_RNDN);
  mpfr_frac(F, F, MPFR_RNDN);
  if (mpfr_zero_p(F)) return; /* y is a binary64 number */
  n++;
  mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
  mpfr_abs(T, T, MPFR_RNDN); /* distance to the midpoint, in ulps */
  mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
  mpfr_div(T, T, Y, MPFR_RNDN);
  mpfr_abs(T, T, MPFR_RNDN); /* relative */
  double t = -log2(mpfr_get_d(T, MPFR_RNDN));
  if (t > worst) { worst = t; worstx = x; }
  if (t >= BITS) { bad++; printf("within 2^-%d: %a (2^-%.3f)\n", BITS, x, t); }
}

/* dirs: 1 = below c only, 2 = above c only, 3 = both */
static void around(double c, int dirs) {
  for (int s = 0; s < 2; s++) {
    double lo = s ? -c : c, hi = lo;
    check(lo);
    for (int i = 0; i < 1 << 20; i++) {
      lo = nextafter(lo, -INFINITY); hi = nextafter(hi, INFINITY);
      /* "below" and "above" refer to |x| */
      int dn = s ? (dirs & 2) : (dirs & 1), up = s ? (dirs & 1) : (dirs & 2);
      if (dn) check(lo);
      if (up) check(hi);
    }
  }
}

int main(int argc, char **argv) {
  if (argc < 3 || argc > 4) {
    fprintf(stderr, "usage: %s sinh|cosh|tanh|asinh|acosh|atanh FILE.wc [BITS]\n", argv[0]);
    return 2;
  }
  const char *names[] = {"sinh", "cosh", "tanh", "asinh", "acosh", "atanh"};
  fn = -1;
  for (int i = 0; i < 6; i++) if (!strcmp(argv[1], names[i])) fn = i;
  if (fn < 0) { fprintf(stderr, "unknown function %s\n", argv[1]); return 2; }
  if (argc == 4) BITS = atoi(argv[3]);
  FILE *in = fopen(argv[2], "r");
  if (!in) { perror(argv[2]); return 2; }
  mpfr_init2(X, 53);
  mpfr_inits2(420, Y, F, T, (mpfr_ptr)0);
  char line[512];
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line) continue;
    check(x);
    check(-x);
  }
  /* "below"/"above" in around() refer to |x|: the negative side is mirrored */
  switch (fn) {
  case SINH: case COSH: case TANH:
    around(0x1p-26, 3); around(0x1p-27, 3); around(0.125, 3); around(26, 3); around(19, 3);
    around(0x1.633ce8fb9f87dp+9, 1); /* 0x408633ce8fb9f87d */
    if (fn == TANH) around(0x1.30fc1931f09cap+4, 3); /* 0x40330fc1931f09ca */
    break;
  case ASINH: around(0x1p-26, 3); around(0x1p25, 3); around(1.0, 3); break;
  case ACOSH: around(1.0, 2); around(0x1p25, 3); break;
  default:
    around(0x1p-26, 3); around(0.5, 3); around(1.0, 1);
    around(0x1p-27, 3); around(0x1.d12ed0af1a27fp-27, 3);
    break;
  }
  printf("%s: %ld inputs\n", argv[1], n);
  printf("closest: %a, 2^-%.3f·|f(x)|\n", worstx, worst);
  if (bad) printf("FAIL: %ld inputs within 2^-%d·|f(x)| (listed above)\n", bad, BITS);
  else printf("OK: every input is farther than 2^-%d·|f(x)|\n", BITS);
  return bad != 0;
}
