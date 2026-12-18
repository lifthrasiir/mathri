/* Random and targeted check of a binary64 exp2 against its promise `Exp2Spec64 f p`: for every finite
 * x < 1024 the result is finite and |f(x) - 2^x| <= 2^p ulp(2^x), with ulp(v) = 2^(max(e, -1022) - 52)
 * for 2^e <= v < 2^(e+1); x >= 1024 and +inf give +inf, x <= -1075 and -inf give +0, NaN gives NaN.
 * 2^x is MPFR's at 256 bits, and the comparison is done in MPFR.
 * With P = cr the promise is `Exp2Spec64CR f`: every finite x < 1024 gives 2^x rounded to nearest-even.
 * With -DMATHRI_TEST_EXP, the same for an exp against e^x (`ExpSpec64`, `ExpSpec64CR`): the ends are
 * 1024·log 2 and -1075·log 2, tested as x >= 0x1.62e42fefa39fp9 and x <= -0x1.74910d52d3052p9 (the
 * binary64 numbers nearest to them, on the far side).
 * With -DMATHRI_TEST_IN (P = in), FN is an interval version (`Exp2Spec64In`, `ExpSpec64In`): on
 * every word but NaN, lo must be f(x) rounded down and hi f(x) rounded up (MPFR at 256 bits; hi the
 * next binary64 above lo when f(x) is no binary64 but within 2^-256 of one), so lo == hi exactly
 * on the exact results; NaN gives [NaN, NaN].
 *
 * With -DMATHRI_TEST_DIR (P = cr, a function that takes the directed modes from an interval version,
 * build with -frounding-math), FN called in round-down, round-up and round-toward-zero must also give
 * the value rounded in that mode and leave the mode as it was (tests/dir64.h).
 * With -DMATHRI_TEST_RMODE=<mode> (FE_DOWNWARD, FE_UPWARD or FE_TOWARDZERO; build with
 * -frounding-math), FN is called in that mode, and must keep its promise there: a program that runs
 * a program proved in the caller's mode outside round-to-nearest (Mathri.AltMode64).
 *
 * Usage: random_exp2_64 P N THREADS   (P an integer, cr or in; N inputs per class)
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

enum { C_BITS, C_RANGE, C_ONE, C_SUB, C_TINY, C_GRID, C_INT, C_FIXED, NCLASS };

#ifdef MATHRI_TEST_EXP
#define MPFR_F mpfr_exp
#define X_HI 0x1.62e42fefa39fp9    /* the least binary64 above 1024·log 2 */
#define X_LO -0x1.74910d52d3052p9  /* the greatest binary64 below -1075·log 2 */
#define X_SUB -0x1.6232bdd7abcd2p9 /* the least binary64 above -1022·log 2 */
#define UNIT 0x1.62e42fefa39efp-13 /* log 2/4096 */
static const char *names[NCLASS] = {"any word", "(-1075, 1024)·log 2", "[-1, 1]",
                                    "(-1075, -1020)·log 2", "|x| in [2^-60, 2^-10)",
                                    "near k·log 2/4096", "near integers", "fixed cases"};

/* The ends of the domain and of its branches, both sides. */
static const uint64_t fixed[] = {
    0x40862e42fefa39ef, 0x40862e42fefa39f0, 0x40862e42fefa39f1, /* 1024·log 2 */
    0xc0874910d52d3051, 0xc0874910d52d3052, 0xc0874910d52d3053, /* -1075·log 2 */
    0xc0874385446d71c3, 0xc0874385446d71c4,                     /* -1074·log 2 */
    0xc086232bdd7abcd2, 0xc086232bdd7abcd3, 0xc086232bdd7abcd1, /* -1022·log 2 */
    0xc0874385446d71c2, 0xc0861da04cbafe43, 0xc0861da04cbafe44, /* -1074·log 2, -1021·log 2 */
    0x3d90000000000000, 0x3d8fffffffffffff, 0xbd90000000000000, 0xbd8fffffffffffff, /* 2^-38 */
    0x3ca0000000000000, 0x3c9fffffffffffff, 0xbca0000000000000, 0xbc9fffffffffffff, /* 2^-53 */
    0x3cb0000000000000, 0xbcb0000000000000, 0xbd8ffffffffffff0, 0x3d8ffffffffffff0,
#else
#define MPFR_F mpfr_exp2
#define X_HI 1024.0
#define X_LO -1075.0
#define X_SUB -1022.0
#define UNIT 0x1p-12
static const char *names[NCLASS] = {"any word", "(-1075, 1024)", "[-1, 1]", "(-1075, -1020)",
                                    "|x| in [2^-60, 2^-10)", "near k/4096", "near integers",
                                    "fixed cases"};

/* The ends of the domain and of its branches, both sides. */
static const uint64_t fixed[] = {
    0x408fffffffffffff, 0x4090000000000000, 0x4090000000000001, /* 1024 */
    0xc090cbffffffffff, 0xc090cc0000000000, 0xc090cc0000000001, /* -1075 */
    0xc090c80000000000, 0xc090c7ffffffffff, 0xc090c80000000001, /* -1074 */
    0xc08ff00000000000, 0xc08ff00000000001, 0xc08fefffffffffff, /* -1022 */
    0xc08ff80000000000, 0xc08ff40000000000,                     /* -1023, -1022.5 */
    0xc08fe80000000000, 0xc08fe80000000001, 0xc08fe7ffffffffff, /* -1021 */
#endif
    0x3c70000000000000, 0x3c6fffffffffffff, 0xbc70000000000000, 0xbc6fffffffffffff, /* 2^-56 */
    0x0000000000000000, 0x8000000000000000, 0x0000000000000001, 0x7fefffffffffffff,
    0xffefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000,
    0x3ff0000000000000, 0xbff0000000000000, 0x3fe0000000000000, 0xbfe0000000000000,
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
    case C_RANGE: xd = unif(&st, X_LO, X_HI); break;
    case C_ONE: xd = unif(&st, -1, 1); break;
    case C_SUB: xd = unif(&st, X_LO, X_SUB + 2 * (X_HI / 1024)); break;
    case C_TINY: {
      uint64_t e = (uint64_t)(1023 - 60 + (int)(next(&st) % 50));
      xd = d_of((next(&st) & 0x800fffffffffffffu) | (e << 52));
      break;
    }
    case C_GRID: {
      /* k/4096 moved by up to 8 ulps: the branch points of the reduction */
      double k = (double)((int64_t)(next(&st) % (2099u * 4096u)) - 1075 * 4096) * UNIT;
      int64_t d = (int64_t)(next(&st) % 17) - 8;
      xd = k == 0 ? d_of((uint64_t)(d < 0 ? -d : d)) : d_of(u_of(k) + (uint64_t)d);
      break;
    }
    case C_INT: {
      /* an integer k in [-1080, 1030] moved by up to 2 ulps: the exact results of exp2 */
      double k = (double)((int64_t)(next(&st) % 2111u) - 1080);
      int64_t d = (int64_t)(next(&st) % 5) - 2;
      xd = k == 0 ? d_of((uint64_t)(d < 0 ? -d : d)) : d_of(u_of(k) + (uint64_t)d);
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
    if (isnan(xd)) { if (!isnan(r.lo) || !isnan(r.hi)) j->special++; continue; }
    mpfr_set_d(x, xd, MPFR_RNDN);
    int inex = MPFR_F(s, x, MPFR_RNDD);
    double lo = mpfr_get_d(s, MPFR_RNDD), hi = mpfr_get_d(s, MPFR_RNDU);
    if (inex != 0 && lo == hi) hi = nextafter(hi, INFINITY);
    if (lo == hi) j->exact++;
    if (u_of(r.lo) != u_of(lo) || u_of(r.hi) != u_of(hi)) { if (!j->bad++) j->first_bad = u_of(xd); }
#else
    double yd = call_fn(xd);
    j->count++;
    if (isnan(xd)) { if (!isnan(yd)) j->special++; continue; }
    if (xd >= X_HI) { if (u_of(yd) != 0x7ff0000000000000u) j->special++; continue; }
    if (xd <= X_LO) { if (u_of(yd) != 0) j->special++; continue; }
    if (!isfinite(yd)) { if (!j->bad++) j->first_bad = u_of(xd); continue; }
    mpfr_set_d(x, xd, MPFR_RNDN); /* exact */
    MPFR_F(s, x, MPFR_RNDN);
    mpfr_set_d(y, yd, MPFR_RNDN);
    mpfr_sub(e, y, s, MPFR_RNDN);
    mpfr_abs(e, e, MPFR_RNDN);
    long ex = mpfr_get_exp(s) - 1; /* 2^ex <= s < 2^(ex+1) */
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
      jobs[i] = (job){.cls = c, .p = p, .cr = cr, .seed = 0x6578703200u + (uint64_t)(c * 1000 + i),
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
    if (sp) printf(", %llu wrong NaNs", (unsigned long long)sp);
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
