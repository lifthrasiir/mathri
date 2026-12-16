/* Random and targeted check of a binary64 sin against its promise `SinSpec64 f p`: for every finite x
 * the result is finite and |f(x) - sin(x)| <= 2^p ulp(sin(x)), with ulp(v) = 2^(max(e, -1022) - 52)
 * for 2^e <= |v| < 2^(e+1); NaN and infinities give NaN; +-0 come back as they are.  sin(x) is MPFR's
 * at 256 bits, and the comparison is done in MPFR, so the reported errors are exact to ~2^-200 ulp.
 * With P = cr the promise is `SinSpec64CR f`: every finite x gives sin(x) rounded to nearest-even.
 * With -DMATHRI_TEST_COS the function is a cos, and the promise `CosSpec64 f p` the same with cos,
 * without the clause on zeros (cos(+-0) = 1 is checked as any other input).
 * With -DMATHRI_TEST_TAN the function is a tan, and the promise `TanSpec64 f p` the same with tan.
 * With -DMATHRI_TEST_IN (P = in), FN is an interval version (`SinSpec64In` and the like): on every
 * finite word lo must be f(x) rounded down and hi f(x) rounded up (MPFR at 256 bits; hi the next
 * binary64 above lo when f(x) is no binary64 but within 2^-256 of one), so lo == hi exactly on the
 * exact results; NaN and infinities give [NaN, NaN].
 * With -DMATHRI_TEST_DIR (P = cr, a function that takes the directed modes from an interval version,
 * build with -frounding-math), FN called in round-down, round-up and round-toward-zero must also give
 * f(x) rounded in that mode (MPFR, as for -DMATHRI_TEST_IN; +-0 as they are, NaN for NaN and the
 * infinities), and leave the mode as it was.
 *
 * Usage: random_sin64 P N THREADS   (P an integer, cr or in; N inputs per class)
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

#ifdef MATHRI_TEST_COS
#define MPFR_F mpfr_cos
#define ZERO_AS_IS 0
#elif defined(MATHRI_TEST_TAN)
#define MPFR_F mpfr_tan
#define ZERO_AS_IS 1
#else
#define MPFR_F mpfr_sin
#define ZERO_AS_IS 1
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

/* A word moved by a random signed amount below 2^j words, j in [0, 44] uniform: from a few ulps
 * to about 2^-8 relative. */
static double nudge(uint64_t *s, double x) {
  int j = (int)(next(s) % 45);
  int64_t d = (int64_t)(next(s) & ((UINT64_C(1) << j) - 1));
  return d_of(u_of(x) + (uint64_t)((next(s) & 1) ? -d : d));
}

/* C_CW to C_NEARPI64 cover the Cody–Waite reduction of the binary64 sin, cos and tan, below 64
 * (|x| < 64 by word compare), and its border with Payne–Hanek. */
enum { C_BITS, C_SMALL, C_PI, C_NEARPI, C_BORDER, C_HUGE, C_CW, C_AT64, C_NEARPI64, C_FIXED, NCLASS };
static const char *names[NCLASS] = {"any word", "|x| in [2^-30, 2^40)", "[-pi, pi]",
                                    "near k pi/2", "2^-27..2^-25, 2^29..2^31", "|x| >= 2^500",
                                    "|x| in [2^-27, 64)", "[32, 128), near 64", "near k pi/2 < 64",
                                    "fixed hard cases"};

/* The hardest input for the reduction, words near pi/2, pi, 2pi, 3pi/2, and the branch borders. */
static const uint64_t fixed[] = {
    0x7506ac5b262ca1ff, /* 6381956970095103 * 2^797, the double closest to a multiple of pi/2 */
    0x3ff921fb54442d18, 0x400921fb54442d18, 0x401921fb54442d18, 0x4012d97c7f3321d2,
    0x7fefffffffffffff, 0x0000000000000001, 0x000fffffffffffff, 0x0010000000000000,
    0x3e3fffffffffffff, 0x3e40000000000000, 0x3e40000000000001,
    0x3e4fffffffffffff, 0x3e50000000000000, 0x3e50000000000001,
    0x41cfffffffffffff, 0x41d0000000000000, 0x41d0000000000001,
    0x7fe0000000000000, 0x4330000000000000, 0x4330000000000001, 0x3fe0000000000000,
    /* the exceptions of the strict axioms of the interval versions (sin, cos, tan) */
    0x3ebe0000000001c2, 0x3ece000000000708, 0x3fdfe767739d0f6d, 0x4046c6cbc45dc8de,
    0x416b951f1572eba5, 0x3e88000000000009, 0x3e98000000000024, 0x3ea8000000000090,
    0x3eb20000000000f3, 0x3eb8000000000240, 0x3ebe000000000465, 0x3ec20000000003cc,
    0x4056c6cbc45dc8de, 0x7516ac5b262ca1ff, 0x3eadfffffffffc7c, 0x3ebdfffffffff1f0,
    0x0000000000000000, 0x0000000000000000, /* +0 and -0 (odd entries are negated) */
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
  mpfr_t pih;
  mpfr_init2(pih, 2200);
  mpfr_const_pi(pih, MPFR_RNDN);
  mpfr_div_2ui(pih, pih, 1, MPFR_RNDN);
  mpfr_t k;
  mpfr_init2(k, 2200);
  uint64_t n = j->cls == C_FIXED ? sizeof fixed / sizeof fixed[0] : j->n;
  for (uint64_t it = 0; it < n; it++) {
    double xd;
    switch (j->cls) {
    case C_BITS: xd = d_of(next(&st)); break;
    case C_SMALL: xd = rand_exp(&st, -30, 39); break;
    case C_PI: xd = (double)(int64_t)(next(&st) >> 11) * 0x1p-53 * 2 * 3.14159265358979311600 - 3.14159265358979311600; break;
    case C_NEARPI: {
      /* the double nearest k pi/2, moved by up to 8 ulps; k up to 2^(10..1023) */
      int bits = 1 + (int)(next(&st) % 1020);
      uint64_t r = next(&st) >> (bits < 63 ? 64 - bits : 1);
      mpfr_set_ui(k, r ? r : 1, MPFR_RNDN);
      if (bits >= 63) mpfr_mul_2ui(k, k, (unsigned long)(bits - 63), MPFR_RNDN);
      mpfr_mul(k, k, pih, MPFR_RNDN);
      xd = mpfr_get_d(k, MPFR_RNDN);
      if (isinf(xd)) xd = 0x1.fffffffffffffp1023;
      int64_t d = (int64_t)(next(&st) % 17) - 8;
      xd = d_of(u_of(xd) + (uint64_t)d);
      if (next(&st) & 1) xd = -xd;
      break;
    }
    case C_BORDER: xd = (next(&st) & 1) ? rand_exp(&st, -28, -26) : rand_exp(&st, 29, 30); break;
    case C_HUGE: xd = rand_exp(&st, 500, 1023); break;
    case C_CW: xd = rand_exp(&st, -27, 5); break;
    case C_AT64: xd = (next(&st) & 1) ? rand_exp(&st, 5, 6) : nudge(&st, (next(&st) & 1) ? -64.0 : 64.0); break;
    case C_NEARPI64: {
      /* the double nearest k pi/2, k in [1, 40] (40 pi/2 < 64 < 41 pi/2), nudged */
      mpfr_mul_ui(k, pih, 1 + (unsigned long)(next(&st) % 40), MPFR_RNDN);
      xd = nudge(&st, mpfr_get_d(k, MPFR_RNDN));
      if (next(&st) & 1) xd = -xd;
      break;
    }
    default: xd = d_of(fixed[it]); if (it & 1) xd = -xd; break;
    }
#ifdef MATHRI_TEST_DIR
    {
      /* the directed roundings of f(x), and FN in each mode */
      double lo = NAN, hi = NAN;
      if (isfinite(xd)) {
        mpfr_set_d(x, xd, MPFR_RNDN);
        int inex = MPFR_F(s, x, MPFR_RNDD);
        lo = mpfr_get_d(s, MPFR_RNDD); hi = mpfr_get_d(s, MPFR_RNDU);
        if (inex != 0 && lo == hi) hi = nextafter(hi, INFINITY);
        if (ZERO_AS_IS && xd == 0) { lo = xd; hi = xd; }
      }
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
    mathri_f64_in r = FN(xd);
    j->count++;
    if (!isfinite(xd)) { if (!isnan(r.lo) || !isnan(r.hi)) j->special++; continue; }
    mpfr_set_d(x, xd, MPFR_RNDN);
    int inex = MPFR_F(s, x, MPFR_RNDD);
    double lo = mpfr_get_d(s, MPFR_RNDD), hi = mpfr_get_d(s, MPFR_RNDU);
    if (inex != 0 && lo == hi) hi = nextafter(hi, INFINITY);
    if (lo == hi) j->exact++;
    if (ZERO_AS_IS && xd == 0) { lo = xd; hi = xd; } /* [x, x] at the signed zeros */
    if (u_of(r.lo) != u_of(lo) || u_of(r.hi) != u_of(hi)) { if (!j->bad++) j->first_bad = u_of(xd); }
#else
    double yd = FN(xd);
    j->count++;
    if (!isfinite(xd)) { if (!isnan(yd)) j->special++; continue; }
    if (ZERO_AS_IS && xd == 0) { if (u_of(yd) != u_of(xd)) j->special++; continue; }
    if (!isfinite(yd)) { if (!j->bad++) j->first_bad = u_of(xd); continue; }
    mpfr_set_d(x, xd, MPFR_RNDN); /* exact */
    MPFR_F(s, x, MPFR_RNDN);
    mpfr_set_d(y, yd, MPFR_RNDN);
    mpfr_sub(e, y, s, MPFR_RNDN);
    mpfr_abs(e, e, MPFR_RNDN);
    long ex = mpfr_get_exp(s) - 1; /* 2^ex <= |s| < 2^(ex+1) */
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
  mpfr_clears(x, s, y, e, b, pih, k, (mpfr_ptr)0);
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
      jobs[i] = (job){.cls = c, .p = p, .cr = cr, .seed = 0x6d617468726900u + (uint64_t)(c * 1000 + i),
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
    (void)ex;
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
