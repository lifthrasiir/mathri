/* Random and targeted check of a binary64 log2 against its promise `Log2Spec64 f p`: for every finite
 * x > 0 the result is finite and |f(x) - log2(x)| <= 2^p ulp(log2(x)), with ulp(v) = 2^(max(e, -1022) - 52)
 * for 2^e <= |v| < 2^(e+1) (and 2^-1074 for v = 0); +-0 give -inf, x < 0 and -inf give NaN, +inf gives
 * +inf, NaN gives NaN. log2(x) is MPFR's at 256 bits, and the comparison is done in MPFR.
 * With P = cr the promise is `Log2Spec64CR f`: every finite x > 0 gives log2(x) rounded to nearest-even.
 * With -DMATHRI_TEST_LOG, the same for log (`LogSpec64`, `LogSpec64CR`): the special inputs are
 * those of log2.
 * With -DMATHRI_TEST_IN (P = in), FN is an interval version (`Log2Spec64In`, `LogSpec64In`): on
 * every finite x > 0, lo must be f(x) rounded down and hi f(x) rounded up (MPFR at 256 bits; hi the
 * next binary64 above lo when f(x) is no binary64 but within 2^-256 of one), so lo == hi exactly
 * on the exact results; +-0 give [-inf, -inf], +inf gives [+inf, +inf], x < 0, -inf and NaN give
 * [NaN, NaN].
 *
 * With -DMATHRI_TEST_DIR (P = cr, a function that takes the directed modes from an interval version,
 * build with -frounding-math), FN called in round-down, round-up and round-toward-zero must also give
 * the value rounded in that mode and leave the mode as it was (tests/dir64.h).
 * With -DMATHRI_TEST_RMODE=<mode> (FE_DOWNWARD, FE_UPWARD or FE_TOWARDZERO; build with
 * -frounding-math), FN is called in that mode, and must keep its promise there: a program that runs
 * a program proved in the caller's mode outside round-to-nearest (Mathri.AltMode64).
 *
 * Usage: random_log2_64 P N THREADS   (P an integer, cr or in; N inputs per class)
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
#ifdef MATHRI_TEST_DIR
#include "dir64.h"
#endif

#ifndef FN
#error "build with -DFN=<function name>"
#endif

#ifdef MATHRI_TEST_LOG
#define MPFR_F mpfr_log
#else
#define MPFR_F mpfr_log2
#endif

#ifdef MATHRI_TEST_RMODE
#include <fenv.h>
static double call_fn(double x) {
  fesetround(MATHRI_TEST_RMODE);
  double y = FN(x);
  fesetround(FE_TONEAREST);
  return y;
}
#else
#define call_fn(x) FN(x)
#endif

static double d_of(uint64_t u) { double d; memcpy(&d, &u, 8); return d; }
static uint64_t u_of(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }

static uint64_t next(uint64_t *s) { /* splitmix64 */
  uint64_t z = (*s += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}

static double unif(uint64_t *s, double lo, double hi) {
  return lo + (double)(next(s) >> 11) * 0x1p-53 * (hi - lo);
}

enum { C_BITS, C_POS, C_ONE, C_NEAR1, C_SUB, C_GRID, C_POW2, C_FIXED, NCLASS };
static const char *names[NCLASS] = {"any word", "any positive word", "[1/2, 2]", "1 + [-2^-20, 2^-20]",
                                    "subnormal", "near 1 + k/128, scaled", "near powers of two",
                                    "fixed cases"};

/* The ends of the domain and of its branches, both sides. */
static const uint64_t fixed[] = {
    0x0000000000000000, 0x8000000000000000, 0x0000000000000001, 0x0000000000000002,
    0x000fffffffffffff, 0x0010000000000000, 0x0010000000000001, 0x7fefffffffffffff,
    0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 0xfff8000000000000,
    0xbff0000000000000, 0x8000000000000001, 0xffefffffffffffff,
    0x3ff0000000000000, 0x3fefffffffffffff, 0x3ff0000000000001, /* 1 */
    0x4000000000000000, 0x3fe0000000000000, 0x3fe6a09e667f3bcc, 0x3fe6a09e667f3bcd, /* 2, 1/2, sqrt 1/2 */
    0x3ff6a09e667f3bcc, 0x3ff6a09e667f3bcd, 0x3ff6a09e667f3bce,
    0x4024000000000000, 0x408f400000000000, 0x3fb999999999999a,                     /* 10, 1000, 0.1 */
};

typedef struct {
  int cls, p, cr;
  uint64_t seed, n;
  uint64_t count, bad, special, exact, dbad, first_dbad;
  double max_ulp;
  uint64_t argmax, first_bad;
} job;

static void *run(void *arg) {
  job *j = arg;
  mpfr_t x, s, y, e, b;
  mpfr_inits2(256, x, s, y, e, b, (mpfr_ptr)0);
  uint64_t st = j->seed;
  uint64_t n = j->cls == C_FIXED ? sizeof fixed / sizeof fixed[0] : j->n;
  for (uint64_t it = 0; it < n; it++) {
    double xd;
    switch (j->cls) {
    case C_BITS: xd = d_of(next(&st)); break;
    case C_POS: xd = d_of(next(&st) & 0x7fefffffffffffffu); break;
    case C_ONE: xd = unif(&st, 0.5, 2); break;
    case C_NEAR1: xd = 1 + unif(&st, -0x1p-20, 0x1p-20); break;
    case C_SUB: xd = d_of(next(&st) & 0x000fffffffffffffu); break;
    case C_GRID: {
      /* 1 + k/128 moved by up to 8 ulps, times 2^e: the branch points of the reduction */
      int64_t k = (int64_t)(next(&st) % 129), d = (int64_t)(next(&st) % 17) - 8;
      int e = (int)(next(&st) % 2046) - 1022;
      xd = ldexp(d_of(u_of(1 + (double)k / 128) + (uint64_t)d), e);
      break;
    }
    case C_POW2: {
      /* 2^k, k in [-1074, 1023], moved by up to 2 ulps: the exact results of log2 */
      int k = (int)(next(&st) % 2098) - 1074;
      int64_t d = (int64_t)(next(&st) % 5) - 2;
      xd = d_of(u_of(ldexp(1, k)) + (uint64_t)d);
      break;
    }
    default: xd = d_of(fixed[it]); break;
    }
#ifdef MATHRI_TEST_DIR
    {
      int dbad = 0;
      mpfr_set_d(x, xd, MPFR_RNDN); /* exact, +-inf and NaN included */
      int inex = MPFR_F(s, x, MPFR_RNDD);
      DIR64_CHECK(s, inex, FN(xd), dbad);
      if (dbad && !j->dbad++) j->first_dbad = u_of(xd);
    }
#endif
#ifdef MATHRI_TEST_IN
    mathri_f64_in r = FN(xd);
    j->count++;
    if (isnan(xd) || xd < 0) {
      if (!isnan(r.lo) || !isnan(r.hi)) j->special++;
      continue;
    }
    if (xd == 0) {
      if (u_of(r.lo) != 0xfff0000000000000u || u_of(r.hi) != 0xfff0000000000000u) j->special++;
      continue;
    }
    if (isinf(xd)) {
      if (u_of(r.lo) != 0x7ff0000000000000u || u_of(r.hi) != 0x7ff0000000000000u) j->special++;
      continue;
    }
    mpfr_set_d(x, xd, MPFR_RNDN);
    int inex = MPFR_F(s, x, MPFR_RNDD);
    double lo = mpfr_get_d(s, MPFR_RNDD), hi = mpfr_get_d(s, MPFR_RNDU);
    if (inex != 0 && lo == hi) hi = nextafter(hi, INFINITY);
    if (lo == hi) j->exact++;
    if (u_of(r.lo) != u_of(lo) || u_of(r.hi) != u_of(hi)) { if (!j->bad++) j->first_bad = u_of(xd); }
#else
    double yd = call_fn(xd);
    j->count++;
    if (isnan(xd) || xd < 0) { if (!isnan(yd)) j->special++; continue; }
    if (xd == 0) { if (u_of(yd) != 0xfff0000000000000u) j->special++; continue; }
    if (isinf(xd)) { if (u_of(yd) != 0x7ff0000000000000u) j->special++; continue; }
    if (!isfinite(yd)) { if (!j->bad++) j->first_bad = u_of(xd); continue; }
    mpfr_set_d(x, xd, MPFR_RNDN); /* exact */
    MPFR_F(s, x, MPFR_RNDN);
    mpfr_set_d(y, yd, MPFR_RNDN);
    mpfr_sub(e, y, s, MPFR_RNDN);
    mpfr_abs(e, e, MPFR_RNDN);
    long ex = mpfr_zero_p(s) ? -1022 : mpfr_get_exp(s) - 1; /* 2^ex <= |s| < 2^(ex+1) */
    if (ex < -1022) ex = -1022;
    mpfr_div_2si(e, e, ex - 52, MPFR_RNDN); /* the error in ulps */
    double u = mpfr_get_d(e, MPFR_RNDU);
    if (u > j->max_ulp) { j->max_ulp = u; j->argmax = u_of(xd); }
    if (j->cr) {
      double rd = mpfr_get_d(s, MPFR_RNDN); /* RN of a 256-bit RN: no hard case is that close */
      if (u_of(yd) != u_of(rd)) { if (!j->bad++) j->first_bad = u_of(xd); }
    } else {
      mpfr_set_ui_2exp(b, 1, j->p, MPFR_RNDN);
      if (mpfr_cmp(e, b) > 0) { if (!j->bad++) j->first_bad = u_of(xd); }
    }
#endif
  }
  mpfr_clears(x, s, y, e, b, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: %s P N THREADS\n", argv[0]); return 2; }
  int cr = strcmp(argv[1], "cr") == 0;
  int p = cr ? -1 : atoi(argv[1]);
  uint64_t n = strtoull(argv[2], NULL, 10);
  int T = atoi(argv[3]);
  int fail = 0;
  for (int c = 0; c < NCLASS; c++) {
    int J = c == C_FIXED ? 1 : POOL_JOBS;
    job *jobs = calloc((size_t)J, sizeof *jobs);
    for (int i = 0; i < J; i++)
      jobs[i] = (job){.cls = c, .p = p, .cr = cr, .seed = 0x6c6f673200u + (uint64_t)(c * 1000 + i),
                      .n = pool_share(n, i, J)};
    pool_run(jobs, sizeof *jobs, J, T, run);
    uint64_t cnt = 0, bad = 0, sp = 0, am = 0, fb = 0, ex = 0, db = 0, fdb = 0;
    double mx = 0;
    for (int i = 0; i < J; i++) {
      cnt += jobs[i].count; sp += jobs[i].special; ex += jobs[i].exact;
      if (jobs[i].dbad && !db) fdb = jobs[i].first_dbad;
      db += jobs[i].dbad;
      if (jobs[i].bad && !bad) fb = jobs[i].first_bad;
      bad += jobs[i].bad;
      if (jobs[i].max_ulp > mx) { mx = jobs[i].max_ulp; am = jobs[i].argmax; }
    }
    (void)ex; /* reported by the interval versions only */
#ifdef MATHRI_TEST_IN
    (void)mx; (void)am;
    printf("%-26s %10llu inputs, %llu exact", names[c], (unsigned long long)cnt, (unsigned long long)ex);
    if (sp) printf(", %llu wrong specials", (unsigned long long)sp);
    if (bad) printf(", %llu not [RD, RU] (first at %a)", (unsigned long long)bad, d_of(fb));
    printf("\n");
    fail |= sp || bad;
    free(jobs);
    continue;
#endif
    printf("%-26s %10llu inputs, max %.4f ulp (at %a)", names[c], (unsigned long long)cnt, mx,
           d_of(am));
    if (sp) printf(", %llu wrong specials", (unsigned long long)sp);
    if (bad && cr) printf(", %llu not correctly rounded (first at %a)", (unsigned long long)bad, d_of(fb));
    else if (bad) printf(", %llu over 2^%d ulp (first at %a)", (unsigned long long)bad, p, d_of(fb));
#ifdef MATHRI_TEST_DIR
    if (db) printf(", %llu wrong in RD, RU or RZ (first at %a)", (unsigned long long)db, d_of(fdb));
    else printf(", RD, RU, RZ correct");
#else
    (void)db; (void)fdb;
#endif
    printf("\n");
    fail |= sp || bad || db;
    free(jobs);
  }
  return fail;
}
