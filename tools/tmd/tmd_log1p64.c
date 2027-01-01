/* Audit of the hard-to-round cases of the binary64 log1p against the list published by CORE-MATH
   (src/binary64/log1p/log1p.wc, https://gitlab.inria.fr/core-math/core-math).

   The file lists inputs x, one per line (hexadecimal, '#' starts a comment). For each listed x,
   both signs where in the domain (x > -1), it computes y = log1p(x) with MPFR at 420 bits and the
   distance d from y to the nearest rounding boundary of round-to-nearest (a midpoint between
   consecutive binary64 numbers), relative to |y|. The axioms have two regions:

   - |x| >= 2^-26 (`Mathri.TMD.log1p_tmd`): d > 2^-BITS, BITS = 118 by default;
   - 2^-54 <= |x| < 2^-26 (`Mathri.TMD.log1p_tmd_small`): d > 2^-SBITS, SBITS = 160 by default.

   Below 2^-54 the program returns x (shown analytically: x^2/2 < ulp(x)/4 there). It prints every
   input that fails and the smallest d of each region, and exits with 0 iff none fails.

   Besides the list it checks the 2^20 inputs on each side of the ends of the program's branches,
   both signs: 2^-54, 2^-26, 1 and 2^53, and the 2^20 inputs above -1.

     cc -O2 -o build/tmd/tmd_log1p64.exe tools/tmd/tmd_log1p64.c -lmpfr -lgmp
     build/tmd/tmd_log1p64.exe core-math/src/binary64/log1p/log1p.wc [BITS [SBITS]]   # prints OK

   With `in` first (tmd_log1p64 in log1p.wc [BITS [SBITS]]) it measures instead the distance from
   y to the nearest binary64 (the strict axioms of `mathri_log1p_in`), and prints how many inputs
   come within 2^-k of a binary64, k = 100, 104, ..., per region.
*/
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <mpfr.h>

static int BITS = 118, SBITS = 160, in_mode;
static mpfr_t X, Y, F, T;
static long n[2], bad;
static double worst[2], worstx[2];
static long cnt[2][16];

static void check(double x) {
  if (!isfinite(x) || !(x > -1) || x == 0) return;
  if (fabs(x) < 0x1p-54) return;
  int small = fabs(x) < 0x1p-26;
  mpfr_set_d(X, x, MPFR_RNDN);
  mpfr_log1p(Y, X, MPFR_RNDN);
  if (mpfr_zero_p(Y) || !mpfr_number_p(Y)) return;
  /* |y| = (N + g)·2^(E-52), 2^E <= |y| < 2^(E+1), g in [0, 1) */
  long E = mpfr_get_exp(Y) - 1;
  mpfr_abs(F, Y, MPFR_RNDN);
  mpfr_mul_2si(F, F, 52 - E, MPFR_RNDN);
  mpfr_frac(F, F, MPFR_RNDN);
  n[small]++;
  if (in_mode) {
    mpfr_ui_sub(T, 1, F, MPFR_RNDN);
    mpfr_min(T, T, F, MPFR_RNDN);
  } else {
    mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
    mpfr_abs(T, T, MPFR_RNDN);
  }
  mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
  mpfr_div(T, T, Y, MPFR_RNDN);
  mpfr_abs(T, T, MPFR_RNDN);
  double t = mpfr_zero_p(T) ? INFINITY : -log2(mpfr_get_d(T, MPFR_RNDN));
  for (int k = 0; k < 16; k++) if (t >= 100 + 4 * k) cnt[small][k]++;
  if (t > worst[small]) { worst[small] = t; worstx[small] = x; }
  int b = small ? SBITS : BITS;
  if (t >= b) { bad++; printf("within 2^-%d: %a (2^-%.3f)\n", b, x, t); }
}

/* dirs: 1 = below c only, 2 = above c only, 3 = both (in x, not |x|) */
static void around(double c, int dirs) {
  double lo = c, hi = c;
  check(c);
  for (int i = 0; i < 1 << 20; i++) {
    lo = nextafter(lo, -INFINITY); hi = nextafter(hi, INFINITY);
    if (dirs & 1) check(lo);
    if (dirs & 2) check(hi);
  }
}

int main(int argc, char **argv) {
  int a = 1;
  if (a < argc && !strcmp(argv[a], "in")) { in_mode = 1; a++; }
  if (a >= argc) { fprintf(stderr, "usage: %s [in] log1p.wc [BITS [SBITS]]\n", argv[0]); return 2; }
  const char *path = argv[a++];
  if (a < argc) BITS = atoi(argv[a++]);
  if (a < argc) SBITS = atoi(argv[a++]);
  mpfr_inits2(420, X, Y, F, T, (mpfr_ptr)0);
  FILE *f = fopen(path, "r");
  if (!f) { perror(path); return 2; }
  char line[512];
  long lines = 0;
  clock_t c0 = clock();
  while (fgets(line, sizeof line, f)) {
    char *s = line;
    while (*s == ' ' || *s == '\t') s++;
    if (*s == '#' || *s == '\n' || *s == 0) continue;
    if (strstr(s, "nan") || strstr(s, "inf")) continue;
    double x = strtod(s, NULL);
    check(x);
    check(-x);
    if (++lines % 50000 == 0)
      fprintf(stderr, "list: %ld lines, %.0f s\n", lines, (double)(clock() - c0) / CLOCKS_PER_SEC);
  }
  fclose(f);
  const double ends[] = {0x1p-54, 0x1p-26, 1.0, 0x1p53};
  for (int i = 0; i < 4; i++) {
    around(ends[i], 3);
    around(-ends[i], 3);
    fprintf(stderr, "ends: %d/9, %.0f s\n", 2 * i + 2, (double)(clock() - c0) / CLOCKS_PER_SEC);
  }
  around(-1.0, 2);
  for (int s = 0; s < 2; s++) {
    printf("%s: %ld inputs, closest 2^-%.3f at %a (bound 2^-%d)\n",
           s ? "2^-54 <= |x| < 2^-26" : "|x| >= 2^-26", n[s], worst[s], worstx[s], s ? SBITS : BITS);
    for (int k = 0; k < 16; k++)
      if (cnt[s][k]) printf("  within 2^-%d of a %s: %ld\n", 100 + 4 * k, in_mode ? "binary64" : "midpoint",
                            cnt[s][k]);
  }
  if (bad) { printf("FAIL: %ld\n", bad); return 1; }
  printf("OK\n");
  return 0;
}
