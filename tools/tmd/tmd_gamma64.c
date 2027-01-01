/* Audit of the TMD axioms of the correctly rounded binary64 tgamma and lgamma
   (Mathri/Tgamma/F64/CR/TMD.lean, Mathri/Lgamma/F64/CR/TMD.lean), against the hard-to-round cases
   published by CORE-MATH (tgamma.wc and lgamma.wc in src/binary64,
   https://gitlab.inria.fr/core-math/core-math).

   For each listed input it computes v = Γ(x) or log|Γ(x)| with MPFR at 640 bits and its distance,
   relative to |v|, to the nearest midpoint between consecutive binary64 numbers (`mid`) and to the
   nearest binary64 (`in`), on the grid of v's binade (2^-1074 below 2^-1022). It prints the closest
   inputs of each kind and exits with 0 iff every input of the axiom's domain lies farther than
   2^-BITS from both.

   The lists are complete to their thresholds: each binade of x holds as many cases as an exhaustive
   search gives (2^53·2^-k for k identical bits after the round bit: 512 for k = 44, 2048 for
   k = 42), with no wide gap.
   - lgamma: every binade up to the overflow threshold 0x1.754d9278b51a7p+1014, and for x < 0 down
     to -2^52 (integers below), subnormals included;
   - tgamma: 2^-106 <= |x| up to the overflow threshold and down to -184. Below 2^-106 the program
     decides without an axiom (Γ(x) = 1/x - γ + O(x)).

     cc -O2 -o tmd_gamma64 tools/tmd/tmd_gamma64.c -lmpfr -lgmp -lpthread
     ./tmd_gamma64 tgamma core-math/src/binary64/tgamma/tgamma.wc BITS [threads]
     ./tmd_gamma64 lgamma core-math/src/binary64/lgamma/lgamma.wc BITS [threads]
*/
#include <math.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <mpfr.h>

#define TOP 12

static int lg, bits, nthr = 8;
static double *in;
static long nin, next_i, bad;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static struct { double d, x; } top[2][TOP];
static long hist[2][24]; /* counts by floor(-log2 distance) - 96 */

static void put(int k, double d, double x) {
  int i = TOP - 1;
  if (d <= top[k][i].d) return;
  while (i > 0 && top[k][i - 1].d < d) { top[k][i] = top[k][i - 1]; i--; }
  top[k][i].d = d; top[k][i].x = x;
}

static void *work(void *arg) {
  (void)arg;
  mpfr_t X, F, T, U;
  mpfr_inits2(640, X, F, T, U, (mpfr_ptr)0);
  for (;;) {
    pthread_mutex_lock(&mu);
    long i0 = next_i;
    next_i += 256;
    pthread_mutex_unlock(&mu);
    if (i0 >= nin) break;
    if (i0 % (1 << 17) == 0) fprintf(stderr, "%ld/%ld  %lds\n", i0, nin, (long)(clock() / CLOCKS_PER_SEC));
    for (long i = i0; i < nin && i < i0 + 256; i++) {
      int s;
      mpfr_set_d(X, in[i], MPFR_RNDN);
      if (lg) mpfr_lgamma(F, &s, X, MPFR_RNDN); else mpfr_gamma(F, X, MPFR_RNDN);
      long E = mpfr_get_exp(F) - 1;
      if (E < -1022) E = -1022;
      double d[2];
      for (int k = 0; k < 2; k++) {
        mpfr_abs(T, F, MPFR_RNDN);
        mpfr_mul_2si(T, T, 52 - E, MPFR_RNDN);
        mpfr_frac(T, T, MPFR_RNDN);
        if (k) { mpfr_ui_sub(U, 1, T, MPFR_RNDN); mpfr_min(U, U, T, MPFR_RNDN); }
        else { mpfr_sub_d(U, T, 0.5, MPFR_RNDN); mpfr_abs(U, U, MPFR_RNDN); }
        mpfr_mul_2si(U, U, E - 52, MPFR_RNDN);
        mpfr_div(U, U, F, MPFR_RNDN);
        mpfr_abs(U, U, MPFR_RNDN);
        long ex; double m = mpfr_get_d_2exp(&ex, U, MPFR_RNDN);
        d[k] = mpfr_zero_p(U) ? 1e9 : -(ex + log2(m));
      }
      pthread_mutex_lock(&mu);
      for (int k = 0; k < 2; k++) {
        put(k, d[k], in[i]);
        if (d[k] >= 96) hist[k][d[k] >= 119 ? 23 : (int)d[k] - 96]++;
        if (d[k] >= bits) {
          bad++;
          if (bad <= 40) printf("within 2^-%d of a %s: %a (2^-%.2f)\n", bits, k ? "binary64" : "midpoint",
                                in[i], d[k]);
        }
      }
      pthread_mutex_unlock(&mu);
    }
  }
  mpfr_clears(X, F, T, U, (mpfr_ptr)0);
  mpfr_free_cache();
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: %s tgamma|lgamma FILE.wc BITS [threads]\n", argv[0]); return 2; }
  lg = !strcmp(argv[1], "lgamma");
  bits = atoi(argv[3]);
  if (argc > 4) nthr = atoi(argv[4]);
  setvbuf(stdout, 0, _IOLBF, 0);
  FILE *f = fopen(argv[2], "r");
  if (!f) { perror(argv[2]); return 2; }
  long cap = 1 << 21;
  in = malloc(cap * sizeof *in);
  char line[256];
  while (fgets(line, sizeof line, f)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line || !isfinite(x) || x == 0 || (x < 0 && x == floor(x))) continue;
    if (lg ? x == 1 || x == 2 || x > 0x1.754d9278b51a7p+1014
           : fabs(x) < 0x1p-106 || x >= 0x1.573fae561f648p+7 || x < -184 || (x > 0 && x == floor(x)))
      continue;
    if (nin == cap) in = realloc(in, (cap *= 2) * sizeof *in);
    in[nin++] = x;
  }
  fclose(f);
  pthread_t t[64];
  for (int i = 0; i < nthr; i++) pthread_create(&t[i], 0, work, 0);
  for (int i = 0; i < nthr; i++) pthread_join(t[i], 0);
  printf("%ld inputs of the domain\n", nin);
  for (int k = 0; k < 2; k++) {
    printf("closest to a %s:\n", k ? "binary64" : "midpoint");
    for (int i = 0; i < TOP; i++) printf("  %a  2^-%.2f\n", top[k][i].x, top[k][i].d);
    printf("  counts for 2^-96, 2^-97, ...:");
    for (int i = 0; i < 24; i++) printf(" %ld", hist[k][i]);
    printf("\n");
  }
  if (bad) { printf("FAIL: %ld\n", bad); return 1; }
  printf("OK\n");
  return 0;
}
