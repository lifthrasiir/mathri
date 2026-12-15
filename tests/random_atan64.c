/* Random and targeted check of a binary64 atan against its promise `AtanSpec64 f p`: for every finite x
 * the result is finite and |f(x) - atan(x)| <= 2^p ulp(atan(x)), with ulp(v) = 2^(max(e, -1022) - 52)
 * for 2^e <= |v| < 2^(e+1) (and 2^-1074 for v = 0); +-0 give +-0 (the same word), +-inf give +-pi/2
 * rounded (0x3ff921fb54442d18, sign of x), NaN gives NaN. atan(x) is MPFR's at 256 bits, and the
 * comparison is done in MPFR.
 * With P = cr the promise is `AtanSpec64CR f`: every finite x gives atan(x) rounded to nearest-even.
 * With -DMATHRI_TEST_ASIN, the same for asin on finite |x| <= 1 (+-0 give +-0, the same word; every
 * input outside [-1, 1], NaN and +-inf included, gives NaN); with -DMATHRI_TEST_ACOS, for acos
 * (acos(1) = +0 as a word; the same domain).
 * With -DMATHRI_TEST_IN (P = in), FN is an interval version (`AtanSpec64In`, `AsinSpec64In`,
 * `AcosSpec64In`): on every finite x of the domain, lo must be f(x) rounded down and hi f(x) rounded
 * up (MPFR at 256 bits; hi the next binary64 above lo when f(x) is no binary64 but within 2^-256 of
 * one), so lo == hi exactly on the exact results (atan and asin at +-0, the same words as x; acos(1)
 * = +0); +-inf give the binary64 numbers around +-pi/2 for atan; every other input gives
 * [NaN, NaN].
 *
 * With -DMATHRI_TEST_DIR (P = cr, a function that takes the directed modes from an interval version,
 * build with -frounding-math), FN called in round-down, round-up and round-toward-zero must also give
 * the value rounded in that mode and leave the mode as it was (tests/dir64.h).
 *
 * Usage: random_atan64 P N THREADS   (P an integer, cr or in; N inputs per class)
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

#if defined(MATHRI_TEST_ASIN)
#define MPFR_F mpfr_asin
#define ODD 1 /* f(+-0) = +-0 */
#define INV 1 /* inverse of sin or cos: the domain is [-1, 1] */
#define SEED 0x6173696e00u
#elif defined(MATHRI_TEST_ACOS)
#define MPFR_F mpfr_acos
#define ODD 0
#define INV 1
#define SEED 0x61636f7300u
#else
#define MPFR_F mpfr_atan
#define ODD 1
#define INV 0
#define SEED 0x6174616e00u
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

/* Some classes mean different things for atan and for asin and acos (INV). */
enum { C_BITS, C_DOM, C_WIDE, C_NEAR1, C_TINY, C_SUB, C_AROUND, C_GRID, C_FIXED, NCLASS };
static const char *names[NCLASS] = {
    "any word", "any word, |x| <= 1", INV ? "[-1, 1]" : "log-uniform 2^[-30, 60]",
    INV ? "1 - 2^-k u, k <= 53" : "1 + [-2^-20, 2^-20]", "|x| < 2^-20", "subnormal",
    INV ? "around 1/sqrt 2 and 1/2" : "around 2^-27 and 2^54", "near the table points", "fixed cases"};
/* The classes that make no sense for the function are skipped. */
static int used(int c) { return c != C_DOM || INV; }

/* The ends of the domain, the thresholds and the table points, both signs (see main). */
static const uint64_t fixed[] = {
    0x0000000000000000, 0x0000000000000001, 0x0000000000000002, 0x000fffffffffffff, 0x0010000000000000,
    0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff8000000000000, 0x7ff0000000000001, 0x7fffffffffffffff,
    0x3ff0000000000000, 0x3fefffffffffffff, 0x3ff0000000000001, 0x3ff8000000000000, 0x4000000000000000,
    0x3e40000000000000, 0x3e3fffffffffffff, 0x3e40000000000001, /* 2^-27 */
    0x3e50000000000000, 0x3e4fffffffffffff, 0x3e50000000000001, /* 2^-26 */
    0x3c80000000000000, 0x3c7fffffffffffff, 0x3c80000000000001, /* 2^-55 */
    0x4350000000000000, 0x434fffffffffffff, 0x4350000000000001, /* 2^54 */
    0x3fe6a09e667f3bcc, 0x3fe6a09e667f3bcd, 0x3fe6a09e667f3bce, /* 1/sqrt 2 */
    0x3fb0200000000000, 0x3fb01fffffffffff, 0x3fb0200000000001, /* 2^-4 (1 + 1/64) */
    0x3fb0000000000000, 0x3fafffffffffffff, 0x3fb0000000000001, /* 2^-4 */
    0x3fe0000000000000, 0x3fdfffffffffffff, 0x3fe0000000000001, /* 1/2 */
    0x3fb0100000000000, 0x3fb0300000000000, 0x3fd0000000000000,
};
#define NFIXED (sizeof fixed / sizeof fixed[0])

typedef struct {
  int cls, p, cr;
  uint64_t seed, n;
  uint64_t count, bad, special, exact, dbad, first_dbad;
  double max_ulp;
  uint64_t argmax, first_bad;
} job;

/* The word of a class, or an input of the class. */
static double input(int cls, uint64_t *st, uint64_t it) {
  uint64_t r;
  double x;
  switch (cls) {
  case C_BITS: return d_of(next(st));
  case C_DOM:
    r = next(st) & 0x7fffffffffffffffu;
    r %= 0x3ff0000000000001u;
    return d_of(r | (next(st) & 0x8000000000000000u));
  case C_WIDE:
    x = INV ? unif(st, -1, 1) : ldexp(1 + unif(st, 0, 1), (int)(next(st) % 91) - 30);
    return !INV && (next(st) & 1) ? -x : x;
  case C_NEAR1:
    if (INV) x = 1 - ldexp(unif(st, 0, 1), -(int)(next(st) % 54));
    else x = 1 + unif(st, -0x1p-20, 0x1p-20);
    return (next(st) & 1) ? -x : x;
  case C_TINY: {
    x = ldexp(unif(st, 1, 2), -20 - (int)(next(st) % 1055)); /* down to the subnormals */
    return (next(st) & 1) ? -x : x;
  }
  case C_SUB: return d_of(next(st) & 0x800fffffffffffffu);
  case C_AROUND: {
    int64_t d = (int64_t)(next(st) % 2001) - 1000;
    uint64_t w;
    /* asin and acos: the switch of the atan-based programs (1/sqrt 2) and of the square-root one (1/2) */
    if (INV) w = ((next(st) & 1) ? 0x3fe6a09e667f3bcdu : 0x3fe0000000000000u) + (uint64_t)d;
    else w = ((next(st) & 1) ? 0x3e40000000000000u : 0x4350000000000000u) + (uint64_t)d;
    x = d_of(w);
    return (next(st) & 1) ? -x : x;
  }
  case C_GRID: {
    /* 2^-4 (1 + k/64), the points of the table of the core (k = 0..192 and on to 1), and the boundaries
     * between them (half a step more); moved by up to 300 ulps. For asin and acos, the same on x. */
    uint64_t k = next(st) % 257, h = next(st) & 1, w;
    int64_t d = (int64_t)(next(st) % 601) - 300;
    w = 0x3fb0000000000000u + (k << 46) + (h << 45); /* k = 256: 1 and its boundary */
    x = d_of(w + (uint64_t)d);
    return (next(st) & 1) ? -x : x;
  }
  default: x = d_of(fixed[it >> 1]); return (it & 1) ? -x : x;
  }
}

static void *run(void *arg) {
  job *j = arg;
  mpfr_t x, s, y, e, b;
  mpfr_inits2(256, x, s, y, e, b, (mpfr_ptr)0);
  uint64_t st = j->seed;
  uint64_t n = j->cls == C_FIXED ? 2 * NFIXED : j->n;
  for (uint64_t it = 0; it < n; it++) {
    double xd = input(j->cls, &st, it);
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
    uint64_t xs = u_of(xd) & 0x8000000000000000u;
    if (isnan(xd) || (INV && (isinf(xd) || fabs(xd) > 1))) {
      if (!isnan(r.lo) || !isnan(r.hi)) j->special++;
      continue;
    }
    if (isinf(xd)) { /* atan: [RN(pi/2), its successor], negated for -inf */
      uint64_t a = 0x3ff921fb54442d18u, b = a + 1;
      if (xs) { uint64_t t = a; a = b; b = t; }
      if (u_of(r.lo) != (a | xs) || u_of(r.hi) != (b | xs)) j->special++;
      continue;
    }
    if (xd == 0 && ODD) {
      if (u_of(r.lo) != u_of(xd) || u_of(r.hi) != u_of(xd)) j->special++;
      j->exact++;
      continue;
    }
    mpfr_set_d(x, xd, MPFR_RNDN); /* exact */
    int inex = MPFR_F(s, x, MPFR_RNDD);
    double lo = mpfr_get_d(s, MPFR_RNDD), hi = mpfr_get_d(s, MPFR_RNDU);
    if (inex != 0 && lo == hi) hi = nextafter(hi, INFINITY);
    if (lo == hi) j->exact++;
    if (u_of(r.lo) != u_of(lo) || u_of(r.hi) != u_of(hi)) { if (!j->bad++) j->first_bad = u_of(xd); }
#else
    double yd = FN(xd);
    j->count++;
    uint64_t xw = u_of(xd), sign = xw & 0x8000000000000000u;
    if (isnan(xd) || (INV && fabs(xd) > 1) || (INV && isinf(xd))) { if (!isnan(yd)) j->special++; continue; }
    if (xd == 0 && ODD) { if (u_of(yd) != xw) j->special++; continue; }
    if (!INV && isinf(xd)) { if (u_of(yd) != (0x3ff921fb54442d18u | sign)) j->special++; continue; }
#ifdef MATHRI_TEST_ACOS
    if (xd == 1 && u_of(yd) != 0) { j->special++; continue; }
#endif
    if (!isfinite(yd)) { if (!j->bad++) j->first_bad = xw; continue; }
    mpfr_set_d(x, xd, MPFR_RNDN); /* exact */
    MPFR_F(s, x, MPFR_RNDN);
    mpfr_set_d(y, yd, MPFR_RNDN);
    mpfr_sub(e, y, s, MPFR_RNDN);
    mpfr_abs(e, e, MPFR_RNDN);
    long ex = mpfr_zero_p(s) ? -1022 : mpfr_get_exp(s) - 1; /* 2^ex <= |s| < 2^(ex+1) */
    if (ex < -1022) ex = -1022;
    mpfr_div_2si(e, e, ex - 52, MPFR_RNDN); /* the error in ulps */
    double u = mpfr_get_d(e, MPFR_RNDU);
    if (u > j->max_ulp) { j->max_ulp = u; j->argmax = xw; }
    if (j->cr) {
      double rd = mpfr_get_d(s, MPFR_RNDN); /* RN of a 256-bit RN: no hard case is that close */
      if (u_of(yd) != u_of(rd)) { if (!j->bad++) j->first_bad = xw; }
    } else {
      mpfr_set_ui_2exp(b, 1, j->p, MPFR_RNDN);
      if (mpfr_cmp(e, b) > 0) { if (!j->bad++) j->first_bad = xw; }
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
    if (!used(c)) continue;
    int J = c == C_FIXED ? 1 : POOL_JOBS;
    job *jobs = calloc((size_t)J, sizeof *jobs);
    for (int i = 0; i < J; i++)
      jobs[i] = (job){.cls = c, .p = p, .cr = cr, .seed = SEED + (uint64_t)(c * 1000 + i),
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
