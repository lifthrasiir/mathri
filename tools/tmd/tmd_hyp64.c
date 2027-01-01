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
   below) and, for tanh, 0x40330fc1931f09ca (in mode instead atanh(1 - 2^-53) = 18.71, where tanh
   crosses the binary64 1 - 2^-53; the strict axioms of tanh end at 19 and those of cosh start at
   2^-26: the programs decide the rest with no axiom); asinh: 2^-26, 2^25, 1; acosh: 1 (only above), 2^25;
   atanh: 2^-26, 1/2, 1 (only below), 2^-27, and 0x1.d12ed0af1a27fp-27. On [2^-27, 2^-26),
   artanh x - x runs from 0.08 to 0.67 ulp of x, so artanh x crosses a rounding boundary once, near
   that word (x³/3 = 2^-80), and the words around it are the closest there.

     cc -O2 -o build/tmd/tmd_hyp64.exe tools/tmd/tmd_hyp64.c -lmpfr -lgmp
     build/tmd/tmd_hyp64.exe sinh core-math/src/binary64/sinh/sinh.wc [BITS]   # prints OK, exits with 0

   With `in` first (tmd_hyp64 in sinh sinh.wc [BITS]) it audits the strict axioms of the interval
   versions (`mathri_<f>_in`) instead: d is the distance from y to the nearest binary64, not to the
   nearest midpoint, relative to |y|, against the same BITS = 118 (the accurate paths are within
   2^-118 at worst: sinh 2^-118 and 2^-120, cosh 2^-123, tanh about 2^-121, asinh and acosh 2^-119,
   atanh 2^-142 before the output). Only the inputs x > 0 are taken (sinh, tanh, asinh and atanh
   are odd and cosh even: a negative x gives the same d, and the words of RD and RU of the
   opposite and swapped). Every input within 2^-BITS of a binary64 but the exceptions listed in
   the table of the function is a failure; for the exceptions the words of RD(y) and RU(y) must be
   the stated ones (they differ by one step: y is no binary64). It prints, besides the closest,
   how many inputs come within 2^-k of a binary64 and, for comparison, of a midpoint, k = 100,
   104, ...: a list that holds the near-midpoint cases but not the near-binary64 ones (CORE-MATH's
   sinh.wc, cosh.wc and tanh.wc come from testlibm, "only for rounding to nearest") shows no
   near-binary64 case at all. Where the program returns x on |x| < 2^-26 (|x| < 2^-27 for
   atanh), the strict versions return the two neighbours of the exact value, which lies strictly
   between x and its neighbour (sinh, atanh: x < f(x) < succ(x); asinh, tanh: pred(x) < f(x) < x,
   and the distance is the cube term, x^3/6 or x^3/3 or x^3/2, not a TMD question); [2^-27, 2^-26)
   of atanh is on the list's side, and artanh x - x is there 0.08 to 0.67 ulp of x, far from both
   ends.
   With BITS = 118 the exceptions are the inputs of the tables below, 2 for sinh (2^-126.01 and
   2^-120.01, the family 1.875·2^-k where x + x^3/6 is nearly a binary64), 8 for cosh (2^-142.23 to
   2^-118.23, the family 1.5·2^-k, 1.125·2^-k and so on where 1 + x^2/2 + x^4/24 is), 2 for tanh
   and 2 for atanh (2^-126.43 and 2^-120.43), 3 for asinh (2^-126.01, 2^-120.01 and 2^-118.03 at
   0x1.62a88613629b6p+677, which is also the 1 exception of acosh); the closest others come within
   2^-114.01, 2^-116.30, 2^-114.43, 2^-117.03, 2^-117.03 and 2^-114.43 (sinh, cosh, tanh, asinh,
   acosh, atanh).

   With BITS = 118, the closest come within 2^-110.09 (sinh), 2^-110.65 (cosh), 2^-115.02 (asinh and
   acosh, both at 0x1.fd15daa6ce332p+731) and 2^-109.20 (atanh). tanh has one input closer, both
   signs, listed by CORE-MATH: 0x1.e0000000000e1p-22, within 2^-132.43; every other is farther than
   2^-118.
*/
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

enum { SINH, COSH, TANH, ASINH, ACOSH, ATANH };
static int fn, BITS = 118, in_mode;
static mpfr_t X, Y, F, T;
static long n, bad;
static double worst, worstx;
static long cnt_in[8], cnt_mid[8]; /* in mode: within 2^-(100 + 4k) of a binary64 and of a midpoint */

/* The exceptions of the strict axioms (in mode): the word of x > 0 and those of RD(f(x)) and
   RU(f(x)). */
typedef struct { uint64_t x, rd, ru; } exc_t;
static uint64_t d2u(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }

static const exc_t *exc;
static int nexc;
static int exc_seen[64];

static void check(double x) {
  if (!isfinite(x)) return;
  if (fn == ACOSH && x < 1) return;
  if (fn == ATANH && fabs(x) >= 1) return;
  if ((fn == SINH || fn == TANH || fn == ASINH) && fabs(x) < 0x1p-26) return;
  if (fn == ATANH && fabs(x) < 0x1p-27) return;
  /* the strict axioms' domains: cosh 1 + x^2/2 and tanh 1 - 2e^-2x lie strictly between the two
     binary64 numbers around 1 (for tanh from x = 19, past 1 - 2^-53) and need no axiom there */
  if (in_mode && fn == COSH && fabs(x) < 0x1p-26) return;
  if (in_mode && fn == TANH && fabs(x) >= 19) return;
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
  if (in_mode && x < 0) return; /* by symmetry */
  /* |y| = (N + g)·2^(E-52), 2^E <= |y| < 2^(E+1), g in [0, 1) */
  long E = mpfr_get_exp(Y) - 1;
  if (E < -1022) E = -1022;
  mpfr_abs(F, Y, MPFR_RNDN);
  mpfr_mul_2si(F, F, 52 - E, MPFR_RNDN);
  mpfr_frac(F, F, MPFR_RNDN);
  if (mpfr_zero_p(F) && !in_mode) return; /* y is a binary64 number */
  n++;
  if (in_mode) {
    /* distance to the nearest binary64, in ulps; for reference also to the nearest midpoint */
    mpfr_ui_sub(T, 1, F, MPFR_RNDN);
    mpfr_min(T, T, F, MPFR_RNDN);
    mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
    mpfr_div(T, T, Y, MPFR_RNDN);
    mpfr_abs(T, T, MPFR_RNDN);
    double tb = mpfr_zero_p(T) ? INFINITY : -log2(mpfr_get_d(T, MPFR_RNDN));
    mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
    mpfr_abs(T, T, MPFR_RNDN);
    mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
    mpfr_div(T, T, Y, MPFR_RNDN);
    mpfr_abs(T, T, MPFR_RNDN);
    double tm = mpfr_zero_p(T) ? INFINITY : -log2(mpfr_get_d(T, MPFR_RNDN));
    for (int k = 0; k < 8; k++) {
      if (tb >= 100 + 4 * k) cnt_in[k]++;
      if (tm >= 100 + 4 * k) cnt_mid[k]++;
    }
    uint64_t rd = d2u(mpfr_get_d(Y, MPFR_RNDD)), ru = d2u(mpfr_get_d(Y, MPFR_RNDU));
    int k = 0;
    while (k < nexc && exc[k].x != d2u(x)) k++;
    if (k < nexc) {
      int ok = rd == exc[k].rd && ru == exc[k].ru;
      if (!exc_seen[k])
        printf("exception %a: 2^-%.3f|f(x)|, RD 0x%016llx, RU 0x%016llx: %s\n", x, tb,
               (unsigned long long)rd, (unsigned long long)ru, ok ? "as stated" : "WRONG");
      exc_seen[k] = 1;
      if (!ok) bad++;
      return;
    }
    if (tb > worst) { worst = tb; worstx = x; }
    if (tb >= BITS)
      { bad++; printf("within 2^-%d: %a (2^-%.3f), RD 0x%016llx, RU 0x%016llx\n", BITS, x, tb,
                      (unsigned long long)rd, (unsigned long long)ru); }
    return;
  }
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
  for (int s = 0; s < (in_mode ? 1 : 2); s++) {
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

/* The exceptions of the strict axioms, per function (in mode). */
static const exc_t IN_EXC_SINH[] = {
  {0x3ebdfffffffffe3e, 0x3ebe000000000fd1, 0x3ebe000000000fd2}, /* 0x1.dfffffffffe3ep-20: 2^-126.010 */
  {0x3ecdfffffffff8f8, 0x3ece000000003f47, 0x3ece000000003f48}, /* 0x1.dfffffffff8f8p-19: 2^-120.010 */
};
static const exc_t IN_EXC_COSH[] = {
  {0x3e87fffffffffff7, 0x3ff0000000000047, 0x3ff0000000000048}, /* 0x1.7fffffffffff7p-23: 2^-142.227 */
  {0x3e97ffffffffffdc, 0x3ff000000000011f, 0x3ff0000000000120}, /* 0x1.7ffffffffffdcp-22: 2^-136.227 */
  {0x3ea7ffffffffff70, 0x3ff000000000047f, 0x3ff0000000000480}, /* 0x1.7ffffffffff7p-21: 2^-130.227 */
  {0x3eb1ffffffffff0d, 0x3ff0000000000a1f, 0x3ff0000000000a20}, /* 0x1.1ffffffffff0dp-20: 2^-126.717 */
  {0x3eb7fffffffffdc0, 0x3ff00000000011ff, 0x3ff0000000001200}, /* 0x1.7fffffffffdcp-20: 2^-124.227 */
  {0x3ebdfffffffffb9b, 0x3ff0000000001c1f, 0x3ff0000000001c20}, /* 0x1.dfffffffffb9bp-20: 2^-122.296 */
  {0x3ec1fffffffffc34, 0x3ff000000000287f, 0x3ff0000000002880}, /* 0x1.1fffffffffc34p-19: 2^-120.717 */
  {0x3ec7fffffffff700, 0x3ff00000000047ff, 0x3ff0000000004800}, /* 0x1.7fffffffff7p-19: 2^-118.227 */
};
static const exc_t IN_EXC_TANH[] = {
  {0x3eae000000000384, 0x3eadfffffffffaba, 0x3eadfffffffffabb}, /* 0x1.e000000000384p-21: 2^-126.425 */
  {0x3ebe000000000e10, 0x3ebdffffffffeae8, 0x3ebdffffffffeae9}, /* 0x1.e000000000e1p-20: 2^-120.425 */
};
static const exc_t IN_EXC_ASINH[] = {
  {0x3ebe000000000fd2, 0x3ebdfffffffffe3e, 0x3ebdfffffffffe3f}, /* 0x1.e000000000fd2p-20: 2^-126.010 */
  {0x3ece000000003f48, 0x3ecdfffffffff8f8, 0x3ecdfffffffff8f9}, /* 0x1.e000000003f48p-19: 2^-120.010 */
  {0x6a462a88613629b6, 0x407d6479eba7c971, 0x407d6479eba7c972}, /* 0x1.62a88613629b6p+677: 2^-118.028 */
};
static const exc_t IN_EXC_ACOSH[] = {
  {0x6a462a88613629b6, 0x407d6479eba7c971, 0x407d6479eba7c972}, /* 0x1.62a88613629b6p+677: 2^-118.028 */
};
static const exc_t IN_EXC_ATANH[] = {
  {0x3eadfffffffffaba, 0x3eae000000000383, 0x3eae000000000384}, /* 0x1.dfffffffffabap-21: 2^-126.425 */
  {0x3ebdffffffffeae8, 0x3ebe000000000e0f, 0x3ebe000000000e10}, /* 0x1.dffffffffeae8p-20: 2^-120.425 */
};
static const exc_t *const IN_EXC[6] = {IN_EXC_SINH, IN_EXC_COSH, IN_EXC_TANH, IN_EXC_ASINH,
                                       IN_EXC_ACOSH, IN_EXC_ATANH};
#define N(a) ((int)(sizeof(a) / sizeof((a)[0])))
static const int NIN_EXC[6] = {N(IN_EXC_SINH), N(IN_EXC_COSH), N(IN_EXC_TANH), N(IN_EXC_ASINH),
                               N(IN_EXC_ACOSH), N(IN_EXC_ATANH)};

int main(int argc, char **argv) {
  in_mode = argc > 1 && !strcmp(argv[1], "in");
  argc -= in_mode;
  argv += in_mode;
  if (argc < 3 || argc > 4) {
    fprintf(stderr, "usage: %s [in] sinh|cosh|tanh|asinh|acosh|atanh FILE.wc [BITS]\n", argv[0]);
    return 2;
  }
  const char *names[] = {"sinh", "cosh", "tanh", "asinh", "acosh", "atanh"};
  fn = -1;
  for (int i = 0; i < 6; i++) if (!strcmp(argv[1], names[i])) fn = i;
  if (fn < 0) { fprintf(stderr, "unknown function %s\n", argv[1]); return 2; }
  if (argc == 4) BITS = atoi(argv[3]);
  if (in_mode) {
    exc = IN_EXC[fn];
    nexc = NIN_EXC[fn];
  }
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
    if (!in_mode) check(-x);
  }
  /* "below"/"above" in around() refer to |x|: the negative side is mirrored */
  switch (fn) {
  case SINH: case COSH: case TANH:
    around(0x1p-26, 3); around(0x1p-27, 3); around(0.125, 3); around(26, 3); around(19, 3);
    around(0x1.633ce8fb9f87dp+9, 1); /* 0x408633ce8fb9f87d */
    if (fn == TANH && !in_mode) around(0x1.30fc1931f09cap+4, 3); /* 0x40330fc1931f09ca */
    if (fn == TANH && in_mode) { /* tanh crosses the binary64 1 - 2^-53 at atanh(1 - 2^-53) */
      mpfr_set_ui_2exp(X, 1, -53, MPFR_RNDN);
      mpfr_ui_sub(X, 1, X, MPFR_RNDN);
      mpfr_atanh(Y, X, MPFR_RNDN);
      around(mpfr_get_d(Y, MPFR_RNDN), 3);
    }
    break;
  case ASINH: around(0x1p-26, 3); around(0x1p25, 3); around(1.0, 3); break;
  case ACOSH: around(1.0, 2); around(0x1p25, 3); break;
  default:
    around(0x1p-26, 3); around(0.5, 3); around(1.0, 1);
    around(0x1p-27, 3); around(0x1.d12ed0af1a27fp-27, 3);
    break;
  }
  printf("%s: %ld inputs\n", argv[1], n);
  if (in_mode) {
    for (int k = 0; k < 8; k++)
      printf("  within 2^-%d|f(x)|: %ld of a binary64, %ld of a midpoint\n", 100 + 4 * k, cnt_in[k],
             cnt_mid[k]);
    for (int k = 0; k < nexc; k++)
      if (!exc_seen[k]) { bad++; printf("exception 0x%016llx: not listed\n", (unsigned long long)exc[k].x); }
    printf("closest but the exceptions: %a, 2^-%.3f·|f(x)|\n", worstx, worst);
    printf("%s: every input but the %d exceptions is farther than 2^-%d·|f(x)| from a binary64\n",
           bad ? "FAIL" : "OK", nexc, BITS);
    return bad != 0;
  }
  printf("closest: %a, 2^-%.3f·|f(x)|\n", worstx, worst);
  if (bad) printf("FAIL: %ld inputs within 2^-%d·|f(x)| (listed above)\n", bad, BITS);
  else printf("OK: every input is farther than 2^-%d·|f(x)|\n", BITS);
  return bad != 0;
}
