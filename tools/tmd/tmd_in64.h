/*
 * The strict table-maker's-dilemma test of the binary64 interval versions of sin, cos and tan
 * (`mathri_<f>_in`), shared by tools/tmd/tmd_sin.c, tmd_cos.c and tmd_tan.c with the argument `in`.
 *
 * For an input x it computes f(x) with MPFR at 600 bits and the distance d(x) from f(x) to the
 * nearest binary64 (the two that bracket |f(x)|), relative to |f(x)|. An axiom with the bound
 * 2^-bits and a list of exceptions holds on the listed inputs when d(x) > 2^-bits for every input
 * that is no exception, and for every exception the words of RD(f(x)) and RU(f(x)) are the ones the
 * axiom states (they differ by one step: f(x) is no binary64).
 *
 * Below the first listed input X0 the list says nothing. There f(x) lies strictly between two
 * consecutive binary64 numbers and approaches one of them monotonically as x grows (see each tool),
 * so the tool checks the input just below X0 and the lowest input of the axiom's domain.
 */
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef int (*in64_fn)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);

/* An exception of an axiom: the word of x (x > 0) and the words of RD(f(x)) and RU(f(x)). */
typedef struct { uint64_t x, rd, ru; } in64_exc;

static uint64_t in64_d2u(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }

static mpfr_t in64_X, in64_S, in64_F, in64_T;

/* -log2 of d(x); the words of RD(f(x)) and RU(f(x)) in *rd, *ru. */
static double in64_dist(in64_fn f, double x, uint64_t *rd, uint64_t *ru) {
  mpfr_set_d(in64_X, x, MPFR_RNDN);
  f(in64_S, in64_X, MPFR_RNDN);
  if (rd) *rd = in64_d2u(mpfr_get_d(in64_S, MPFR_RNDD));
  if (ru) *ru = in64_d2u(mpfr_get_d(in64_S, MPFR_RNDU));
  mpfr_abs(in64_S, in64_S, MPFR_RNDN);
  /* |f(x)| = (N + g)·2^(E-52), 2^E <= |f(x)| < 2^(E+1), g in [0, 1) */
  long E = mpfr_get_exp(in64_S) - 1;
  mpfr_mul_2si(in64_F, in64_S, 52 - E, MPFR_RNDN);
  mpfr_frac(in64_F, in64_F, MPFR_RNDN);
  if (mpfr_cmp_d(in64_F, 0.5) > 0) mpfr_ui_sub(in64_T, 1, in64_F, MPFR_RNDN);
  else mpfr_set(in64_T, in64_F, MPFR_RNDN);  /* distance to the nearest binary64, in ulps */
  mpfr_mul_2si(in64_T, in64_T, E - 52, MPFR_RNDN);
  mpfr_div(in64_T, in64_T, in64_S, MPFR_RNDN); /* relative */
  return -log2(mpfr_get_d(in64_T, MPFR_RNDN));
}

/* The test on the file `path` for inputs with |x| >= lo; `x0` is the first listed input above lo.
   Returns the number of failures. */
static long in64_run(const char *name, in64_fn f, const char *path, double lo, double x0, int bits,
                     const in64_exc *exc, int nexc) {
  FILE *in = fopen(path, "r");
  if (!in) { perror(path); exit(2); }
  mpfr_init2(in64_X, 53);
  mpfr_inits2(600, in64_S, in64_F, in64_T, (mpfr_ptr)0);
  char line[512];
  long n = 0, bad = 0, cnt[10] = {0};
  double worst = 0, worstx = 0;
  int *seen = calloc(nexc ? nexc : 1, sizeof *seen);
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line || !isfinite(x)) continue;
    x = fabs(x);
    if (x < lo) continue;
    n++;
    uint64_t rd, ru;
    double t = in64_dist(f, x, &rd, &ru);
    int k = 0;
    while (k < nexc && exc[k].x != in64_d2u(x)) k++;
    if (k < nexc) {
      int ok = rd == exc[k].rd && ru == exc[k].ru;
      if (!seen[k]) printf("exception %a: 2^-%.3f|%s x|, RD 0x%016llx, RU 0x%016llx: %s\n", x, t, name,
                           (unsigned long long)rd, (unsigned long long)ru, ok ? "as stated" : "WRONG");
      seen[k] = 1;
      if (!ok) bad++;
      continue;
    }
    for (int j = 0; j < 10; j++) if (t >= 106 + 2 * j) cnt[j]++;
    if (t > worst) { worst = t; worstx = x; }
    if (t >= bits)
      { bad++; printf("within 2^-%d: %a (2^-%.3f), RD 0x%016llx, RU 0x%016llx\n", bits, x, t,
                      (unsigned long long)rd, (unsigned long long)ru); }
  }
  fclose(in);
  for (int k = 0; k < nexc; k++)
    if (!seen[k]) { bad++; printf("exception 0x%016llx: not listed\n", (unsigned long long)exc[k].x); }
  printf("inputs with |x| >= %a: %ld\n", lo, n);
  for (int j = 0; j < 10; j++)
    printf("  within 2^-%d|%s x| of a binary64: %ld\n", 106 + 2 * j, name, cnt[j]);
  printf("closest but the exceptions: %a, 2^-%.3f|%s x|\n", worstx, worst, name);
  /* below the list */
  double x1 = nextafter(x0, 0);
  double t0 = in64_dist(f, lo, NULL, NULL), t1 = in64_dist(f, x1, NULL, NULL);
  printf("below %a: 2^-%.3f at %a, 2^-%.3f at %a\n", x0, t0, lo, t1, x1);
  if (t0 >= bits || t1 >= bits) bad++;
  printf("%s: every listed input but the exceptions, and the ends of [%a, %a), is farther than "
         "2^-%d|%s x| from a binary64\n", bad ? "FAIL" : "OK", lo, x0, bits, name);
  free(seen);
  return bad;
}
