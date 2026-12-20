/* Random and targeted check of a binary64 function of one argument against its promise, with
 * CORE-MATH's correctly rounded function as the reference (CM_F, e.g. cr_exp10, from CORE-MATH's
 * src/binary64/<f>/<f>.c, correctly rounded in every rounding mode) and MPFR at 256 bits deciding
 * every input where the result differs from CORE-MATH's: a result that MPFR finds right there counts
 * as a disagreement of CORE-MATH (reported, not a failure). The promise (`Exp10Spec64 f p` and the
 * like): for every finite x where the result is finite, the result is finite and
 * |f(x) - F(x)| <= 2^p ulp(F(x)), with ulp(v) = 2^(max(e, -1022) - 52) for 2^e <= |v| < 2^(e+1)
 * (and 2^-1074 for v = 0); with P = cr, F(x) rounded to nearest-even, bit for bit, the special
 * inputs and overflows included, as CORE-MATH and MPFR give them (NaN for any NaN). A result
 * equal to CORE-MATH's is within half an ulp, so the error is measured (with MPFR) only where they
 * differ: the largest error reported is that of those inputs, or "<= 0.5" when there are none.
 *
 * The function is chosen by -DMATHRI_TEST_<F>, F one of EXP10, EXPM1, EXP2M1, EXP10M1, LOG10,
 * LOG1P, LOG2P1, LOG10P1, ATANPI, ASINPI, ACOSPI, RSQRT, CBRT, ERF, ERFC, TGAMMA, LGAMMA, which also sets the input classes (the range of the function, around the
 * thresholds of its programs and their ends; for LGAMMA, half of them within 50 ulp of its zeros).
 * With -DMATHRI_TEST_IN (P = in), FN is an interval version (`Exp10Spec64In` and the like): on every
 * input lo must be F(x) rounded down and hi F(x) rounded up (hi the next binary64 above lo when F(x)
 * is no binary64), so lo == hi exactly on the exact results; where F(x) is NaN, [NaN, NaN].
 * With -DMATHRI_TEST_DIR (P = cr, a function that takes the directed modes from an interval version,
 * build with -frounding-math), FN called in round-down, round-up and round-toward-zero must also give
 * F(x) rounded in that mode, and leave the mode as it was.
 * With -DMATHRI_TEST_RMODE=<mode> (FE_DOWNWARD, FE_UPWARD or FE_TOWARDZERO; build with
 * -frounding-math), FN is called in that mode and must keep its promise there: a function that runs
 * a program proved in the caller's mode outside round-to-nearest (Mathri.AltMode64).
 *
 * Usage: random_cm64 P N THREADS   (P an integer, cr or in; N inputs per class)
 * Build: see tools/check_c64.py (CORE-MATH's source compiled with -frounding-math).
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
#ifndef CM_F
#error "build with -DCM_F=<CORE-MATH's function, e.g. cr_exp10>"
#endif
double CM_F(double);

/* Per function: MPFR's function, the interval of the class "main range", and the points of the
   class "around": the thresholds of the programs and the ends of the range. LOGP: an input below -1
   gives NaN, so the classes of signed inputs take the negative ones above -1 (and their own class
   near -1). */
#if defined MATHRI_TEST_EXP10
#define MPFR_F mpfr_exp10
#define MAIN_LO -330.0
#define MAIN_HI 310.0
#define AROUND 0x40734413509f79ffu, 0xc0733a7146f72a42u, 0xc07439b746e36b53u, 0x3c70000000000000u, \
               0x4037000000000000u, 0x4036000000000000u, 0x3ff0000000000000u
#elif defined MATHRI_TEST_EXPM1
#define MPFR_F mpfr_expm1
#define MAIN_LO -40.0
#define MAIN_HI 710.0
#define AROUND 0x40862e42fefa39efu, 0xc042b708872320e1u, 0x3c90000000000000u, 0x3fd0000000000000u, \
               0xbfd0000000000000u, 0x3ff0000000000000u, 0xc0874910d52d3051u
#elif defined MATHRI_TEST_EXP2M1
#define MPFR_F mpfr_exp2m1
#define MAIN_LO -60.0
#define MAIN_HI 1025.0
#define AROUND 0x4090000000000000u, 0xc04b000000000000u, 0x3ca0000000000000u, 0x3fe0000000000000u, \
               0xbfe0000000000000u, 0x3ff0000000000000u, 0xc090c80000000000u
#elif defined MATHRI_TEST_EXP10M1
#define MPFR_F mpfr_exp10m1
#define MAIN_LO -20.0
#define MAIN_HI 310.0
#define AROUND 0x40734413509f79ffu, 0xc03041704c068eefu, 0x3c70000000000000u, 0x3fc0000000000000u, \
               0xbfc0000000000000u, 0x3ff0000000000000u, 0x4037000000000000u
#elif defined MATHRI_TEST_ATANPI
#define MPFR_F mpfr_atanpi
#define MAIN_LO -4.0
#define MAIN_HI 4.0
#define AROUND 0x3e30000000000000u, 0x3fb0200000000000u, 0x3ff0000000000000u, 0x3ff0000000000001u, \
               0xbff0000000000000u, 0x4350000000000000u, 0x434fffffffffffffu
#elif defined MATHRI_TEST_ASINPI
#define MPFR_F mpfr_asinpi
#define MAIN_LO -1.0
#define MAIN_HI 1.0
#define AROUND 0x3e50000000000000u, 0x3fe0000000000000u, 0x3ff0000000000000u, 0x3c90000000000000u
#elif defined MATHRI_TEST_ACOSPI
#define MPFR_F mpfr_acospi
#define MAIN_LO -1.0
#define MAIN_HI 1.0
#define AROUND 0x3c80000000000000u, 0x3e50000000000000u, 0x3fe0000000000000u, 0x3ff0000000000000u
#elif defined MATHRI_TEST_ERF
#define MPFR_F mpfr_erf
#define MAIN_LO -6.0
#define MAIN_HI 6.0
#define AROUND 0x3e10000000000000u, 0x3e0fffffffffffffu, 0x3fb0000000000000u, 0x3fafffffffffffffu, \
               0x4017c00000000000u, 0x4017bfffffffffffu, 0x0000000000000001u, 0x7fefffffffffffffu
#elif defined MATHRI_TEST_ERFC
#define MPFR_F mpfr_erfc
#define MAIN_LO -6.0
#define MAIN_HI 28.0
#define AROUND 0x3e10000000000000u, 0x3fdc000000000000u, 0x3fdbffffffffffffu, 0x403a000000000000u, \
               0x4039ffffffffffffu, 0x403b400000000000u, 0x403b3fffffffffffu, 0xc017c00000000000u, \
               0xc017bfffffffffffu, 0x403a8c0000000000u, 0x0000000000000001u
#elif defined MATHRI_TEST_TGAMMA
#define MPFR_F mpfr_gamma
#define MAIN_LO -30.0
#define MAIN_HI 30.0
#define AROUND 0x3c70000000000000u, 0x0004000000000000u, 0x4021000000000000u, 0x4065800000000000u, \
               0x4067000000000000u, 0x406573fae561f647u, 0x3fe0000000000000u, 0x4330000000000000u
#elif defined MATHRI_TEST_LGAMMA
/* log|Gamma(x)|: mpfr_lgamma also gives the sign of Gamma(x), dropped */
static int lgamma_mpfr(mpfr_ptr y, mpfr_srcptr x, mpfr_rnd_t r) {
  int s;
  return mpfr_lgamma(y, &s, x, r);
}
#define MPFR_F lgamma_mpfr
#define MAIN_LO -30.0
#define MAIN_HI 30.0
/* 2^-56, 17.5, 8.5, 184, 2^1015 (the paths), 2.5, 2^51, 2^500 */
#define AROUND 0x3c70000000000000u, 0xc031800000000000u, 0x4021000000000000u, 0x4067000000000000u, \
               0xc067000000000000u, 0x7f60000000000000u, 0x4004000000000000u, 0x4320000000000000u, \
               0x5f30000000000000u
/* the zeros: 1, 2 and those of the zero cells (Mathri.Lgamma.F64.ZTab), -2.457 to -15.99999 */
#define ZEROS 0x3ff0000000000000u, 0x4000000000000000u, 0xc003a7fc9600f86cu, 0xc005fb410a1bd901u, \
              0xc009260dbc9e59afu, 0xc00fa471547c2fe5u, 0xc010284e78599581u, 0xc013f7577a6eeafdu, \
              0xc014086a57f0b6d9u, 0xc017fe92f591f40du, 0xc018016b25897c8du, 0xc01bffcbf76b86f0u, \
              0xc01c0033fdedfe1fu, 0xc01ffff97f8159cfu, 0xc02000034028b3f9u, 0xc021ffffa3884bd0u, \
              0xc02200005c7768fbu, 0xc023fffff6c0d7c0u, 0xc0240000093f2777u, 0xc025ffffff28cdd4u, \
              0xc026000000d7322au, 0xc027ffffffee1127u, 0xc02800000011eed9u, 0xc029fffffffe9edcu, \
              0xc02a000000016124u, 0xc02bffffffffe6c7u, 0xc02c000000001939u, 0xc02dfffffffffe52u, \
              0xc02e0000000001aeu, 0xc02fffffffffffe5u
#elif defined MATHRI_TEST_LOG10
#define MPFR_F mpfr_log10
#define LOG 1
#define AROUND 0x3ff0000000000000u, 0x4024000000000000u, 0x3fb999999999999au, 0x0010000000000000u, \
               0x7fefffffffffffffu, 0x3fe6a09e667f3bcdu, 0x3ff6a09e667f3bcdu
#elif defined MATHRI_TEST_RSQRT
/* mpfr_rec_sqrt gives +Inf at -0; C23 (F.10.4.9) gives -Inf */
static int rsqrt_mpfr(mpfr_ptr y, mpfr_srcptr x, mpfr_rnd_t r) {
  if (mpfr_zero_p(x) && mpfr_signbit(x)) {
    mpfr_set_inf(y, -1);
    return 0;
  }
  return mpfr_rec_sqrt(y, x, r);
}
#define MPFR_F rsqrt_mpfr
#define LOG 1
#define AROUND 0x3ff0000000000000u, 0x4000000000000000u, 0x0010000000000000u, 0x000fffffffffffffu, \
               0x7fefffffffffffffu, 0x3fefffffffffffffu, 0x0000000000000001u
#elif defined MATHRI_TEST_CBRT
#define MPFR_F mpfr_cbrt
#define MAIN_LO -8.0
#define MAIN_HI 8.0
#define AROUND 0x3ff0000000000000u, 0x4020000000000000u, 0x0010000000000000u, 0x000fffffffffffffu, \
               0x7fefffffffffffffu, 0x3fefffffffffffffu, 0x0000000000000001u, 0x4000000000000000u
#elif defined MATHRI_TEST_LOG1P
#define MPFR_F mpfr_log1p
#define LOGP 1
#elif defined MATHRI_TEST_LOG2P1
#define MPFR_F mpfr_log2p1
#define LOGP 1
#elif defined MATHRI_TEST_LOG10P1
#define MPFR_F mpfr_log10p1
#define LOGP 1
#else
#error "build with -DMATHRI_TEST_<F>"
#endif
#ifdef LOGP
#define MAIN_LO -1.0
#define MAIN_HI 4.0
#define AROUND 0xbfefffffffffffffu, 0x3c90000000000000u, 0x3f90000000000000u, 0xbfd0000000000000u, \
               0x3fd0000000000000u, 0x3ff0000000000000u, 0x7fefffffffffffffu, 0x3fe6a09e667f3bcdu
#endif

static double d_of(uint64_t u) { double d; memcpy(&d, &u, 8); return d; }
static uint64_t u_of(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }
static int same(double a, double b) { return u_of(a) == u_of(b) || (isnan(a) && isnan(b)); }

static uint64_t next(uint64_t *s) { /* splitmix64 */
  uint64_t z = (*s += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}

static double unif(uint64_t *s, double lo, double hi) {
  return lo + (double)(next(s) >> 11) * 0x1p-53 * (hi - lo);
}

enum { C_BITS, C_WIDE, C_MAIN, C_NEAR, C_TINY, C_SUB, C_AROUND, C_FIXED, NCLASS };
static const char *names[NCLASS] = {
#ifdef LOG
    "any word", "log-uniform 2^[-1074, 1024]", "[2^-4, 2^4]", "1 + [-2^-10, 2^-10]",
#elif defined LOGP
    "any word", "log-uniform 2^[-60, 1024]", "[-1, 4]", "-1 + [0, 2^-10]",
#else
    "any word", "log-uniform 2^[-60, 10]", "the range", "[-2^-10, 2^-10]",
#endif
    "|x| < 2^-20", "subnormal", "around the thresholds", "fixed cases"};

static const uint64_t around[] = {AROUND};
#define NAROUND (sizeof around / sizeof around[0])
#ifdef ZEROS
static const uint64_t zeros[] = {ZEROS};
#define NZEROS (sizeof zeros / sizeof zeros[0])
#endif

static const uint64_t fixed[] = {
    0x0000000000000000, 0x0000000000000001, 0x000fffffffffffff, 0x0010000000000000,
    0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff8000000000000, 0x7ff0000000000001, 0x7fffffffffffffff,
    0x3ff0000000000000, 0x3fefffffffffffff, 0x3ff0000000000001, 0x3fe0000000000000, 0x4000000000000000,
    0x4024000000000000, 0x4059000000000000, 0x4037000000000000, 0x4036000000000000, 0x3c90000000000000,
};
#define NFIXED (sizeof fixed / sizeof fixed[0])

typedef struct {
  int cls, p, cr;
  uint64_t seed, n;
  uint64_t count, bad, exact, dbad, first_dbad, cmdis, measured;
  double max_ulp;
  uint64_t argmax, first_bad;
} job;

/* A random sign, but for the logarithms, whose negative inputs are NaN (log10) or NaN below -1. */
static double sign(uint64_t *st, double x) {
#ifdef LOG
  (void)st;
  return x;
#elif defined LOGP
  return (next(st) & 1) && x < 1 ? -x : x;
#else
  return (next(st) & 1) ? -x : x;
#endif
}

static double input(int cls, uint64_t *st, uint64_t it) {
  switch (cls) {
  case C_BITS: return d_of(next(st));
#ifdef LOG
  case C_WIDE: return ldexp(1 + unif(st, 0, 1), (int)(next(st) % 2098) - 1074);
  case C_MAIN: return ldexp(1 + unif(st, 0, 1), (int)(next(st) % 8) - 4);
  case C_NEAR: return 1 + unif(st, -0x1p-10, 0x1p-10);
#else
#ifdef LOGP
  case C_WIDE: return sign(st, ldexp(1 + unif(st, 0, 1), (int)(next(st) % 1084) - 60));
  case C_NEAR: return -1 + unif(st, 0, 0x1p-10);
#else
  case C_WIDE: return sign(st, ldexp(1 + unif(st, 0, 1), (int)(next(st) % 70) - 60));
  case C_NEAR: return unif(st, -0x1p-10, 0x1p-10);
#endif
  case C_MAIN: return unif(st, MAIN_LO, MAIN_HI);
#endif
  case C_TINY: return sign(st, ldexp(unif(st, 1, 2), -20 - (int)(next(st) % 1055)));
  case C_SUB: return sign(st, d_of(next(st) & 0x000fffffffffffffu));
  case C_AROUND: {
#ifdef ZEROS
    if (next(st) & 1) {
      int64_t z = (int64_t)(next(st) % 101) - 50;
      return d_of(zeros[next(st) % NZEROS] + (uint64_t)z);
    }
#endif
    int64_t d = (int64_t)(next(st) % 2001) - 1000;
    return sign(st, d_of(around[next(st) % NAROUND] + (uint64_t)d));
  }
  default: { double x = d_of(fixed[it >> 1]); return (it & 1) ? -x : x; }
  }
}

/* CORE-MATH's F(x) in rounding mode m (FE_*). */
static double cm(double x, int m) {
  if (m != FE_TONEAREST) fesetround(m);
  volatile double y = CM_F(x);
  if (m != FE_TONEAREST) fesetround(FE_TONEAREST);
  return y;
}

#ifdef MATHRI_TEST_RMODE
static double call_fn(double x) {
  fesetround(MATHRI_TEST_RMODE);
  double y = FN(x);
  fesetround(FE_TONEAREST);
  return y;
}
#else
#define call_fn(x) FN(x)
#endif

#if defined MATHRI_TEST_DIR || defined MATHRI_TEST_IN
/* MPFR's F(x) rounded down at 256 bits into s; its ternary value. */
static int mpfr_down(mpfr_t s, mpfr_t x, double xd) {
  mpfr_set_d(x, xd, MPFR_RNDN); /* exact, +-inf and NaN included */
  return MPFR_F(s, x, MPFR_RNDD);
}

/* RD and RU of F(x) by MPFR (hi the next binary64 above lo when F(x) is no binary64). */
static void mpfr_dir(mpfr_t s, mpfr_t x, double xd, double *lo, double *hi) {
  int inex = mpfr_down(s, x, xd);
  *lo = mpfr_get_d(s, MPFR_RNDD);
  *hi = mpfr_get_d(s, MPFR_RNDU);
  if (inex != 0 && *lo == *hi) *hi = nextafter(*hi, INFINITY);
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
    j->count++;
#ifdef MATHRI_TEST_DIR
    static const int modes[3] = {FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    for (int m = 0; m < 3; m++) {
      fesetround(modes[m]);
      double yd = FN(xd);
      int kept = fegetround() == modes[m];
      fesetround(FE_TONEAREST);
      double want = cm(xd, modes[m]);
      if (kept && same(yd, want)) continue;
      double lo, hi;
      mpfr_dir(s, x, xd, &lo, &hi);
      double w = m == 0 ? lo : m == 1 ? hi : signbit(lo) ? hi : lo;
      if (kept && same(yd, w)) { j->cmdis++; continue; }
      if (!j->dbad++) j->first_dbad = u_of(xd);
    }
#endif
#ifdef MATHRI_TEST_IN
    mathri_f64_in r = FN(xd);
    double lo = cm(xd, FE_DOWNWARD), hi = cm(xd, FE_UPWARD);
    if (!(same(r.lo, lo) && same(r.hi, hi))) {
      mpfr_dir(s, x, xd, &lo, &hi);
      if (same(r.lo, lo) && same(r.hi, hi)) j->cmdis++;
      else if (!j->bad++) j->first_bad = u_of(xd);
    }
    if (lo == hi) j->exact++;
#else
    double yd = call_fn(xd), want = cm(xd, FE_TONEAREST);
    if (same(yd, want)) continue;
    /* MPFR decides: F(x) at 256 bits, rounded to nearest */
    mpfr_set_d(x, xd, MPFR_RNDN);
    MPFR_F(s, x, MPFR_RNDN);
    double rn = mpfr_get_d(s, MPFR_RNDN); /* RN of a 256-bit RN: no hard case is that close */
    if (same(yd, rn)) { j->cmdis++; continue; }
    uint64_t xw = u_of(xd);
    if (j->cr || isnan(xd) || mpfr_nan_p(s) || !isfinite(rn) || !isfinite(yd)) {
      if (!j->bad++) j->first_bad = xw;
      continue;
    }
    j->measured++;
    mpfr_set_d(y, yd, MPFR_RNDN);
    mpfr_sub(e, y, s, MPFR_RNDN);
    mpfr_abs(e, e, MPFR_RNDN);
    long ex = mpfr_zero_p(s) ? -1022 : mpfr_get_exp(s) - 1; /* 2^ex <= |s| < 2^(ex+1) */
    if (ex < -1022) ex = -1022;
    mpfr_div_2si(e, e, ex - 52, MPFR_RNDN); /* the error in ulps */
    double u = mpfr_get_d(e, MPFR_RNDU);
    if (u > j->max_ulp) { j->max_ulp = u; j->argmax = xw; }
    mpfr_set_ui_2exp(b, 1, j->p, MPFR_RNDN);
    if (mpfr_cmp(e, b) > 0) { if (!j->bad++) j->first_bad = xw; }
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
      jobs[i] = (job){.cls = c, .p = p, .cr = cr, .seed = 0x636d3634u + (uint64_t)(c * 1000 + i),
                      .n = pool_share(n, i, J)};
    pool_run(jobs, sizeof *jobs, J, T, run);
    uint64_t cnt = 0, bad = 0, am = 0, fb = 0, ex = 0, db = 0, fdb = 0, dis = 0, meas = 0;
    double mx = 0;
    for (int i = 0; i < J; i++) {
      cnt += jobs[i].count; ex += jobs[i].exact; dis += jobs[i].cmdis; meas += jobs[i].measured;
      if (jobs[i].bad && !bad) fb = jobs[i].first_bad;
      bad += jobs[i].bad;
      if (jobs[i].dbad && !db) fdb = jobs[i].first_dbad;
      db += jobs[i].dbad;
      if (jobs[i].max_ulp > mx) { mx = jobs[i].max_ulp; am = jobs[i].argmax; }
    }
#ifdef MATHRI_TEST_IN
    (void)mx; (void)am; (void)meas;
    printf("%-30s %10llu inputs, %llu exact", names[c], (unsigned long long)cnt, (unsigned long long)ex);
    if (bad) printf(", %llu not [RD, RU] (first at %a)", (unsigned long long)bad, d_of(fb));
#else
    (void)ex;
    printf("%-30s %10llu inputs, ", names[c], (unsigned long long)cnt);
    if (cr) printf("%llu not correctly rounded", (unsigned long long)bad);
    else if (meas) printf("max %.4f ulp (at %a)", mx, d_of(am));
    else printf("max <= 0.5 ulp");
    if (bad && cr) printf(" (first at %a)", d_of(fb));
    else if (bad) printf(", %llu over 2^%d ulp or wrong specials (first at %a)", (unsigned long long)bad, p,
                         d_of(fb));
#endif
#ifdef MATHRI_TEST_DIR
    if (db) printf(", %llu wrong in RD, RU or RZ (first at %a)", (unsigned long long)db, d_of(fdb));
    else printf(", RD, RU, RZ correct");
#else
    (void)db; (void)fdb;
#endif
    if (dis) printf(" [CORE-MATH differs from MPFR on %llu]", (unsigned long long)dis);
    printf("\n");
    fail |= bad || db;
    free(jobs);
  }
  return fail;
}
