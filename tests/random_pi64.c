/* Random and targeted check of a binary64 sinpi (-DKIND=0), cospi (1) or tanpi (2) against its
 * promise (`Mathri.Pi.SinPiSpec64` etc.): NaN for NaN and infinities; at the zeros and poles the word
 * IEEE 754-2019 9.2.1 gives, computed here apart from MPFR:
 *   sinpi(n) = ±0 with the sign of x;  cospi(n + 1/2) = +0;
 *   tanpi(+n) = +0 (n even), -0 (n odd), tanpi(-n) = -tanpi(n);  tanpi(n + 1/2) = +inf (n even),
 *   -inf (n odd);
 * elsewhere a finite result within 2^p ulp of MPFR's value at 256 bits (ulp(v) = 2^(max(e, -1022)
 * - 52) for 2^e <= |v| < 2^(e+1)), or with p = cr MPFR's value rounded to nearest-even (with
 * subnormals), bit for bit.
 * With -DMATHRI_TEST_IN (P = in), FN is an interval version (`Mathri.Pi.SinPiSpec64In` and the
 * like): [NaN, NaN] for NaN and infinities, [w, w] with the word w above at the zeros and poles, and
 * elsewhere lo = f(x) rounded down and hi = f(x) rounded up (MPFR at 256 bits; hi the next binary64
 * above lo when f(x) is no binary64 but within 2^-256 of one).
 *
 * Usage: random_pi64 P N THREADS   (P an integer, cr or in; N inputs per class)
 * Build: see tools/check_c64.py.
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mathri.h"
#include "pool.h"

#ifndef FN
#error "build with -DFN=<function name>"
#endif
#ifndef KIND
#error "build with -DKIND=0 (sinpi), 1 (cospi) or 2 (tanpi)"
#endif

#if KIND == 0
#define MPFR_F mpfr_sinpi
#elif KIND == 1
#define MPFR_F mpfr_cospi
#else
#define MPFR_F mpfr_tanpi
#endif

static double d_of(uint64_t u) { double d; memcpy(&d, &u, 8); return d; }
static uint64_t u_of(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }

static uint64_t next(uint64_t *s) { /* splitmix64 */
  uint64_t z = (*s += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}

/* A double with a random sign and mantissa and an unbiased exponent in [lo, hi]. */
static double rand_exp(uint64_t *s, int lo, int hi) {
  uint64_t r = next(s);
  uint64_t e = (uint64_t)(lo + (int)(next(s) % (uint64_t)(hi - lo + 1)) + 1023);
  return d_of((r & 0x800fffffffffffffu) | (e << 52));
}

/* A double a few ulps from k/2^j, for a random integer k and j in [0, 8]. */
static double near_grid(uint64_t *s) {
  int j = (int)(next(s) % 9);
  int e = (int)(next(s) % 60);
  double k = (double)(next(s) >> (64 - e - 1));
  double x = ldexp(k, -j);
  int64_t d = (int64_t)(next(s) % 9) - 4;
  uint64_t u = u_of(x);
  if (x != 0 || d > 0) u = (uint64_t)((int64_t)u + d);
  x = d_of(u);
  return (next(s) & 1) ? -x : x;
}

enum { C_BITS, C_MAIN, C_UNIT, C_GRID, C_TINY, C_BIG, C_EXACT, NCLASS };
static const char *names[NCLASS] = {"any word", "|x| in [2^-60, 2^52)", "|x| in [2^-8, 4]",
                                    "near k/2^j", "|x| < 2^-55", "|x| >= 2^50",
                                    "multiples of 1/128"};

static double gen(int c, uint64_t *s) {
  switch (c) {
  case C_BITS: return d_of(next(s));
  case C_MAIN: return rand_exp(s, -60, 51);
  case C_UNIT: return rand_exp(s, -8, 1);
  case C_GRID: return near_grid(s);
  case C_TINY: {
    uint64_t r = next(s) % 4;
    if (r == 0) return d_of(next(s) & 0x800fffffffffffffu); /* subnormal */
    return rand_exp(s, -1022, -55);
  }
  case C_BIG: return rand_exp(s, 50, 1023);
  default: {
    double k = (double)((int64_t)(next(s) % 2000001) - 1000000);
    return ldexp(k, -(int)(next(s) % 8));
  }
  }
}

/* Whether x (finite) is a zero or pole, and then the IEEE word in *w. */
static int special(double x, uint64_t *w) {
  uint64_t sign = u_of(x) & 0x8000000000000000u;
  double a = fabs(x);
  int integer = floor(a) == a;
  int half = !integer && floor(2 * a) == 2 * a;
  int odd = a < 0x1p53 && ((uint64_t)a & 1);
#if KIND == 0
  if (integer) { *w = sign; return 1; }
#elif KIND == 1
  if (half) { *w = 0; return 1; }
#else
  if (integer) { *w = sign ^ (odd ? 0x8000000000000000u : 0); return 1; }
  /* x = ±(m + 1/2), m = floor(a): n = m for x > 0, n = -m - 1 for x < 0 */
  if (half) { *w = 0x7ff0000000000000u | ((odd ^ (sign != 0)) ? 0x8000000000000000u : 0); return 1; }
#endif
  (void)integer; (void)half; (void)odd; (void)sign;
  return 0;
}

typedef struct {
  int cls, cr, p;
  uint64_t seed, n, bad, special;
  double worst;
  uint64_t worst_x, first_bad;
} job;

static void *run(void *arg) {
  job *j = arg;
  mpfr_t xm, ym, ulp, err, y53;
  mpfr_inits2(256, xm, ym, ulp, err, (mpfr_ptr)0);
  mpfr_init2(y53, 53);
  uint64_t s = j->seed;
  for (uint64_t k = 0; k < j->n; k++) {
    double x = gen(j->cls, &s);
#ifdef MATHRI_TEST_IN
    mathri_f64_in r = FN(x);
    if (!isfinite(x)) { if (!isnan(r.lo) || !isnan(r.hi)) j->special++; continue; }
    uint64_t sw;
    if (special(x, &sw)) {
      if (u_of(r.lo) != sw || u_of(r.hi) != sw) { if (!j->special && !j->bad) j->first_bad = u_of(x); j->special++; }
      continue;
    }
    mpfr_set_d(xm, x, MPFR_RNDN);
    int inex = MPFR_F(ym, xm, MPFR_RNDD);
    double lo = mpfr_get_d(ym, MPFR_RNDD), hi = mpfr_get_d(ym, MPFR_RNDU);
    if (inex != 0 && lo == hi) hi = nextafter(hi, INFINITY);
    if (u_of(r.lo) != u_of(lo) || u_of(r.hi) != u_of(hi)) { if (!j->bad && !j->special) j->first_bad = u_of(x); j->bad++; }
    continue;
#else
    double y = FN(x);
    if (!isfinite(x)) { if (!isnan(y)) j->special++; continue; }
    uint64_t sw;
    if (special(x, &sw)) {
      if (u_of(y) != sw) { if (!j->special && !j->bad) j->first_bad = u_of(x); j->special++; }
      continue;
    }
    mpfr_set_d(xm, x, MPFR_RNDN);
    MPFR_F(ym, xm, MPFR_RNDN);
    if (j->cr) {
      mpfr_set_emin(-1073);
      mpfr_set_emax(1024);
      int inex = MPFR_F(y53, xm, MPFR_RNDN);
      inex = mpfr_check_range(y53, inex, MPFR_RNDN);
      mpfr_subnormalize(y53, inex, MPFR_RNDN);
      double want = mpfr_get_d(y53, MPFR_RNDN);
      mpfr_set_emin(mpfr_get_emin_min());
      mpfr_set_emax(mpfr_get_emax_max());
      if (u_of(y) != u_of(want)) { if (!j->bad && !j->special) j->first_bad = u_of(x); j->bad++; }
      continue;
    }
    if (!isfinite(y)) { if (!j->bad) j->first_bad = u_of(x); j->bad++; continue; }
    long e = mpfr_get_exp(ym) - 1; /* 2^e <= |v| < 2^(e+1) */
    if (e < -1022) e = -1022;
    mpfr_set_ui_2exp(ulp, 1, e - 52, MPFR_RNDN);
    mpfr_set_d(err, y, MPFR_RNDN);
    mpfr_sub(err, err, ym, MPFR_RNDN);
    mpfr_abs(err, err, MPFR_RNDN);
    mpfr_div(err, err, ulp, MPFR_RNDN);
    double ed = mpfr_get_d(err, MPFR_RNDU);
    if (ed > j->worst) { j->worst = ed; j->worst_x = u_of(x); }
    if (ed > ldexp(1.0, j->p)) { if (!j->bad) j->first_bad = u_of(x); j->bad++; }
#endif
  }
  mpfr_clears(xm, ym, ulp, err, y53, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: %s P N THREADS\n", argv[0]); return 2; }
  int cr = strcmp(argv[1], "cr") == 0;
#ifdef MATHRI_TEST_IN
  const char *what = "not [RD, RU]";
#else
  const char *what = cr ? "not correctly rounded" : "over 2^p ulp";
#endif
  int p = cr ? 0 : atoi(argv[1]);
  uint64_t n = strtoull(argv[2], NULL, 10);
  int T = atoi(argv[3]);
  job *jobs = calloc(POOL_JOBS, sizeof *jobs);
  int fail = 0;
  for (int c = 0; c < NCLASS; c++) {
    for (int i = 0; i < POOL_JOBS; i++)
      jobs[i] = (job){.cls = c, .cr = cr, .p = p, .seed = 0x5eed0000u + 1000u * (uint64_t)c + (uint64_t)i,
                      .n = pool_share(n, i, POOL_JOBS)};
    pool_run(jobs, sizeof *jobs, POOL_JOBS, T, run);
    uint64_t bad = 0, sp = 0, tot = 0, wx = 0, fb = 0;
    double worst = 0;
    for (int i = 0; i < POOL_JOBS; i++) {
      if ((jobs[i].bad || jobs[i].special) && !bad && !sp) fb = jobs[i].first_bad;
      bad += jobs[i].bad; sp += jobs[i].special; tot += jobs[i].n;
      if (jobs[i].worst > worst) { worst = jobs[i].worst; wx = jobs[i].worst_x; }
    }
    printf("  %-26s %llu inputs, %llu wrong specials, %llu %s", names[c], (unsigned long long)tot,
           (unsigned long long)sp, (unsigned long long)bad, what);
#ifdef MATHRI_TEST_IN
    (void)worst; (void)wx;
#else
    if (!cr) printf(", max %.4f ulp at %a", worst, d_of(wx));
#endif
    if (bad || sp) printf(" (first at %a)", d_of(fb));
    printf("\n");
    if (bad || sp) fail = 1;
  }
  return fail;
}
