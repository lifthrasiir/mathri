/* Random and targeted check of a binary64 hyperbolic function or its inverse against its promise
 * (`SinhSpec64 f p` and the like): for every finite x in the domain where the result is finite the
 * result is finite and |f(x) - F(x)| <= 2^p ulp(F(x)), with ulp(v) = 2^(max(e, -1022) - 52) for
 * 2^e <= |v| < 2^(e+1) (and 2^-1074 for v = 0); with P = cr, F(x) rounded to nearest-even. F(x) is
 * MPFR's at 256 bits, and the comparison is done in MPFR. The function is chosen by
 * -DMATHRI_TEST_<F>, F one of SINH, COSH, TANH, ASINH, ACOSH, ATANH; its special inputs:
 *   sinh:  |sinh x| >= 2^1024 and +-inf give +-inf; +-0 give +-0;
 *   cosh:  cosh x >= 2^1024 and +-inf give +inf;
 *   tanh:  +-inf give +-1; +-0 give +-0;
 *   asinh: +-inf give +-inf; +-0 give +-0;
 *   acosh: +inf gives +inf, every other input below 1 (-inf included) NaN; acosh(1) = +0;
 *   atanh: +-1 give +-inf, every input outside [-1, 1] NaN; +-0 give +-0;
 * and NaN gives NaN.
 * With -DMATHRI_TEST_IN (P = in), FN is an interval version (`SinhSpec64In` and the like): on every
 * input lo must be F(x) rounded down and hi F(x) rounded up (MPFR at 256 bits, which also gives the
 * values at +-inf and the overflows; hi the next binary64 above lo when F(x) is no binary64 but
 * within 2^-256 of one), so lo == hi exactly on the exact results; where MPFR gives NaN, [NaN, NaN].
 * With -DMATHRI_TEST_DIR (P = cr, a function that takes the directed modes from an interval version,
 * build with -frounding-math), FN called in round-down, round-up and round-toward-zero must also give
 * F(x) rounded in that mode (MPFR, as for -DMATHRI_TEST_IN, specials and overflows included), and
 * leave the mode as it was.
 * With -DMATHRI_TEST_RMODE=<mode> (FE_DOWNWARD, FE_UPWARD or FE_TOWARDZERO; build with
 * -frounding-math), FN is called in that mode and must keep its promise there: a function that runs
 * a program proved in the caller's mode outside round-to-nearest (Mathri.AltMode64).
 *
 * Usage: random_hyp64 P N THREADS   (P an integer, cr or in; N inputs per class)
 * Build: see tools/check_c64.py.
 */
#include <fenv.h>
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

#ifdef MATHRI_TEST_RMODE
static __typeof__(FN(0.0)) call_fn(double x) {
  fesetround(MATHRI_TEST_RMODE);
  __typeof__(FN(0.0)) y = FN(x);
  fesetround(FE_TONEAREST);
  return y;
}
#else
#define call_fn(x) FN(x)
#endif

enum { K_SINH, K_COSH, K_TANH, K_ASINH, K_ACOSH, K_ATANH };
#if defined(MATHRI_TEST_SINH)
#define KIND K_SINH
#define MPFR_F mpfr_sinh
#elif defined(MATHRI_TEST_COSH)
#define KIND K_COSH
#define MPFR_F mpfr_cosh
#elif defined(MATHRI_TEST_TANH)
#define KIND K_TANH
#define MPFR_F mpfr_tanh
#elif defined(MATHRI_TEST_ASINH)
#define KIND K_ASINH
#define MPFR_F mpfr_asinh
#elif defined(MATHRI_TEST_ACOSH)
#define KIND K_ACOSH
#define MPFR_F mpfr_acosh
#elif defined(MATHRI_TEST_ATANH)
#define KIND K_ATANH
#define MPFR_F mpfr_atanh
#else
#error "build with -DMATHRI_TEST_<F>"
#endif
#define ODD (KIND != K_COSH && KIND != K_ACOSH)
#define SEED (0x68797000u + KIND)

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

enum { C_BITS, C_WIDE, C_MID, C_FAST, C_NEAR1, C_TINY, C_SUB, C_AROUND, C_FIXED, NCLASS };
static const char *names[NCLASS] = {
    "any word", "log-uniform 2^[-30, 60]", "[-30, 30]", "[-4, 4]", "1 + [-2^-10, 2^-10]", "|x| < 2^-20",
    "subnormal", "around the branch points", "fixed cases"};

/* The branch points of the programs and the ends of the ranges (both signs are taken, see run). */
static const uint64_t around[] = {
    0x3fc0000000000000, /* 1/8 */
    0x3fb0000000000000, /* 1/16 */
    0x403a000000000000, /* 26 */
    0x408633ce8fb9f87e, /* sinh, cosh: overflow */
    0x40330fc1931f09ca, /* tanh: RN = 1 */
    0x41b0000000000000, /* 2^28 */
    0x3e50000000000000, /* 2^-26 */
    0x3ff0000000000000, /* 1 */
    0x3fe0000000000000, /* 1/2 */
    0x4000000000000000, /* 2 */
    0x400b333333333333, /* 3.4 */
    0x4010000000000000, /* 4 */
    0x4044000000000000, /* 40 */
    0x3fb1000000000000, /* 17/256 */
};
#define NAROUND (sizeof around / sizeof around[0])

static const uint64_t fixed[] = {
    0x0000000000000000, 0x0000000000000001, 0x000fffffffffffff, 0x0010000000000000,
    0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff8000000000000, 0x7ff0000000000001, 0x7fffffffffffffff,
    0x3ff0000000000000, 0x3fefffffffffffff, 0x3ff0000000000001, 0x3fe0000000000000,
    0x408633ce8fb9f87d, 0x408633ce8fb9f87e, 0x40862e42fefa39ef, 0x40862e42fefa39f0,
    0x40330fc1931f09c9, 0x40330fc1931f09ca, 0x403a000000000000, 0x4039ffffffffffff,
    0x3fc0000000000000, 0x3fbfffffffffffff, 0x41b0000000000000, 0x41afffffffffffff,
};
#define NFIXED (sizeof fixed / sizeof fixed[0])

typedef struct {
  int cls, p, cr;
  uint64_t seed, n;
  uint64_t count, bad, special, exact, dbad, first_dbad;
  double max_ulp;
  uint64_t argmax, first_bad;
} job;

static double input(int cls, uint64_t *st, uint64_t it) {
  double x;
  switch (cls) {
  case C_BITS: return d_of(next(st));
  case C_WIDE: x = ldexp(1 + unif(st, 0, 1), (int)(next(st) % 91) - 30); break;
  case C_MID: return unif(st, -30, 30);
  case C_FAST: return unif(st, -4, 4);
  case C_NEAR1: x = 1 + unif(st, -0x1p-10, 0x1p-10); break;
  case C_TINY: x = ldexp(unif(st, 1, 2), -20 - (int)(next(st) % 1055)); break;
  case C_SUB: return d_of(next(st) & 0x800fffffffffffffu);
  case C_AROUND: {
    int64_t d = (int64_t)(next(st) % 2001) - 1000;
    x = d_of(around[next(st) % NAROUND] + (uint64_t)d);
    break;
  }
  default: x = d_of(fixed[it >> 1]); return (it & 1) ? -x : x;
  }
  return (next(st) & 1) ? -x : x;
}

#ifndef MATHRI_TEST_IN
/* The special inputs: 1 when handled (special counts a wrong result). */
static int special(double xd, double yd, const mpfr_t s, uint64_t *sp) {
  uint64_t xw = u_of(xd), sign = xw & 0x8000000000000000u;
  int bad = 0, done = 1;
  if (isnan(xd)) bad = !isnan(yd);
  else if (xd == 0 && ODD) bad = u_of(yd) != xw;
  else if (KIND == K_ACOSH && !(xd >= 1)) bad = !isnan(yd);
  else if (KIND == K_ACOSH && xd == 1) bad = u_of(yd) != 0;
  else if (KIND == K_ATANH && !(fabs(xd) <= 1)) bad = !isnan(yd);
  else if (KIND == K_ATANH && fabs(xd) == 1) bad = u_of(yd) != (0x7ff0000000000000u | sign);
  else if (isinf(xd)) {
    uint64_t want = KIND == K_TANH ? 0x3ff0000000000000u | sign
                  : KIND == K_COSH || KIND == K_ACOSH ? 0x7ff0000000000000u
                  : 0x7ff0000000000000u | sign;
    bad = u_of(yd) != want;
  } else if ((KIND == K_SINH || KIND == K_COSH) && (mpfr_inf_p(s) || mpfr_get_exp(s) > 1024)) {
    /* |F(x)| >= 2^1024 (MPFR's own range ends far above) */
    bad = u_of(yd) != (0x7ff0000000000000u | (KIND == K_SINH ? sign : 0));
  } else done = 0;
  if (bad) ++*sp;
  return done;
}
#endif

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
      /* the directed roundings of F(x), and FN in each mode */
      mpfr_set_d(x, xd, MPFR_RNDN); /* exact, +-inf and NaN included */
      int inex = MPFR_F(s, x, MPFR_RNDD);
      double lo = mpfr_get_d(s, MPFR_RNDD), hi = mpfr_get_d(s, MPFR_RNDU);
      if (inex != 0 && lo == hi) hi = nextafter(hi, INFINITY);
      static const int modes[3] = {FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
      double want[3] = {lo, hi, signbit(lo) ? hi : lo};
      for (int m = 0; m < 3; m++) {
        fesetround(modes[m]);
        double yd = FN(xd);
        int kept = fegetround() == modes[m];
        fesetround(FE_TONEAREST);
        if (!kept || (u_of(yd) != u_of(want[m]) && !(isnan(yd) && isnan(want[m])))) {
          if (!j->dbad++) j->first_dbad = u_of(xd);
        }
      }
    }
#endif
#ifdef MATHRI_TEST_IN
    mathri_f64_in r = call_fn(xd);
    j->count++;
    mpfr_set_d(x, xd, MPFR_RNDN); /* exact, +-inf and NaN included */
    int inex = MPFR_F(s, x, MPFR_RNDD);
    if (mpfr_nan_p(s)) { if (!isnan(r.lo) || !isnan(r.hi)) j->special++; continue; }
    double lo = mpfr_get_d(s, MPFR_RNDD), hi = mpfr_get_d(s, MPFR_RNDU);
    if (inex != 0 && lo == hi) hi = nextafter(hi, INFINITY);
    if (lo == hi) j->exact++;
    if (u_of(r.lo) != u_of(lo) || u_of(r.hi) != u_of(hi)) { if (!j->bad++) j->first_bad = u_of(xd); }
#else
    double yd = call_fn(xd);
    j->count++;
    uint64_t xw = u_of(xd);
    if (isfinite(xd)) {
      mpfr_set_d(x, xd, MPFR_RNDN); /* exact */
      MPFR_F(s, x, MPFR_RNDN);
    }
    if (special(xd, yd, s, &j->special)) continue;
    if (!isfinite(yd)) { if (!j->bad++) j->first_bad = xw; continue; }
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
      if (jobs[i].bad && !bad) fb = jobs[i].first_bad;
      bad += jobs[i].bad;
      if (jobs[i].dbad && !db) fdb = jobs[i].first_dbad;
      db += jobs[i].dbad;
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
