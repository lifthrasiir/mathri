/* A binary64 pow or powr (FN(x, y); -DPOWR for powr) against MPFR on random and aimed pairs.

   P >= 0 (pN): within 2^P ulp of x^y, or +-inf where a value within 2^P ulp of x^y is beyond the
   largest finite binary64 (Mathri.Pow.PowSpec64, PowrSpec64).
   P < 0 (cr): bit for bit against RN(x^y), where FN does not fail (a run that fails returns a NaN
   for finite non-special arguments and is counted apart).
   Both: zeros, infinities, x = 1, y = 0, NaN and the invalid cases bit for bit against MPFR's
   mpfr_pow (C's Annex F) or mpfr_powr (IEEE 754's powr), any NaN for a NaN; powr is NaN on a NaN
   argument.
   With -DMATHRI_TEST_DIR (P < 0, a function correctly rounded in every mode, Mathri.Dir64Of2; build
   with -frounding-math): also in RD, RU and RZ, bit for bit against the rounding of that mode
   (tests/dir64.h), the largest finite value toward zero past it; the special results as in RN.
   With -DMATHRI_TEST_IN (an interval version, mathri_f64_in FN(double, double)): lo = RD(x^y) and
   hi = RU(x^y) bit for bit, so lo == hi exactly when x^y is a binary64 ([largest finite, +inf]
   above the range, [+0, 2^-1074] below it, negated and swapped for a negative x^y; Mathri.Pow.
   PowSpec64In, PowrSpec64In), the special values at both ends, NaN at both ends for a NaN.

   The pairs: random words; x a random word and y aimed at a result anywhere in 2^-1080 .. 2^1030
   (overflow and underflow included); x < 0 with integer y, odd and even; x near 1 with large y
   (|y| up to and past 2^64); small integers to integer powers (exact results); powers of two to
   half-integer and integer powers (exact, also subnormal); r^(2^k)·2^(2^k·d) to the powers n/2^k
   (exact results and midpoints); subnormal x; the special words; and, given CORE-MATH's pow.wc as
   the second argument, its hard pairs.

   cc -O2 -DFN=mathri_pow_p0 -DP=0 random_pow64.c mathri.o -lmpfr -lgmp; ./a.out [N [pow.wc]] */
#include <math.h>
#include <stdint.h>
#include <mpfr.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef MATHRI_TEST_DIR
#include "dir64.h"
#endif

#ifdef MATHRI_TEST_IN
typedef struct mathri_f64_in { double lo, hi; } mathri_f64_in;
mathri_f64_in FN(double, double);
#else
double FN(double, double);
#endif

static uint64_t b64(double f) { uint64_t u; memcpy(&u, &f, 8); return u; }
static double f64(uint64_t u) { double f; memcpy(&f, &u, 8); return f; }

static uint64_t st = 12345;
static uint64_t rnd64(void) {
  uint64_t z = (st += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}
static double unif(void) { return (double)(rnd64() >> 11) * 0x1p-53; }

static mpfr_t mx, my, mh, mt, mu, mw, md;
static long nbad, ntest, nfail __attribute__((unused));

static __attribute__((unused)) void bad(double x, double y, double got, const char *why) {
  if (nbad++ < 20) printf("BAD %s: x=%a y=%a got=%a\n", why, x, y, got);
}

#ifdef POWR
#define MPOW mpfr_powr
#else
#define MPOW mpfr_pow
#endif

#ifdef MATHRI_TEST_IN
static long nexact;

/* both ends against RD and RU of x^y at 256 bits */
static void check(double x, double y) {
  mathri_f64_in got = FN(x, y);
  ntest++;
  mpfr_set_d(mx, x, MPFR_RNDN);
  mpfr_set_d(my, y, MPFR_RNDN);
  int inex = MPOW(md, mx, my, MPFR_RNDD);
#ifdef POWR
  if (isnan(x) || isnan(y)) mpfr_set_nan(md);
#endif
  if (mpfr_nan_p(md)) {
    if (!isnan(got.lo) || !isnan(got.hi)) {
      if (nbad++ < 20) printf("BAD nan: x=%a y=%a got=[%a, %a]\n", x, y, got.lo, got.hi);
    }
    return;
  }
  double lo = mpfr_get_d(md, MPFR_RNDD), hi = mpfr_get_d(md, MPFR_RNDU);
  if (inex != 0 && lo == hi) hi = nextafter(hi, INFINITY);
  if (lo == hi) nexact++;
  if (b64(got.lo) != b64(lo) || b64(got.hi) != b64(hi))
    if (nbad++ < 20) printf("BAD encl: x=%a y=%a got=[%a, %a] want=[%a, %a]\n", x, y, got.lo, got.hi, lo, hi);
}
#else
static void check(double x, double y) {
#ifdef MATHRI_TEST_DIR
  /* the directed modes first: the specials (as in RN) and the roundings of x^y */
  {
    int db = 0;
    mpfr_set_d(mx, x, MPFR_RNDN);
    mpfr_set_d(my, y, MPFR_RNDN);
    int inex = MPOW(md, mx, my, MPFR_RNDD); /* 256 bits, no overflow */
#ifdef POWR
    if (isnan(x) || isnan(y)) mpfr_set_nan(md);
#endif
    DIR64_CHECK(md, inex, FN(x, y), db);
    if (db) bad(x, y, NAN, "directed");
  }
#endif
  double got = FN(x, y);
  ntest++;
  mpfr_set_d(mx, x, MPFR_RNDN);
  mpfr_set_d(my, y, MPFR_RNDN);
  mpfr_set_emin(-1073);
  mpfr_set_emax(1024);
  int tern = MPOW(mw, mx, my, MPFR_RNDN);
  mpfr_subnormalize(mw, tern, MPFR_RNDN);
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  double want = mpfr_get_d(mw, MPFR_RNDN);
#ifdef POWR
  if (isnan(x) || isnan(y)) want = NAN;
#endif
  if (isnan(want)) {
    if (!isnan(got)) bad(x, y, got, "nan");
    return;
  }
  int special = x == 0 || y == 0 || x == 1 || isinf(x) || isinf(y) || isnan(x) || isnan(y);
  if (special) {
    if (b64(got) != b64(want)) bad(x, y, got, "special");
    return;
  }
#if P < 0
  if (isnan(got)) {
    nfail++;
    return;
  }
  if (b64(got) != b64(want)) bad(x, y, got, "cr");
#else
  MPOW(mh, mx, my, MPFR_RNDN); /* 128 bits, no overflow */
  /* ulp(h) = 2^max(E - 52, -1074), 2^E <= |h| < 2^(E+1) */
  long E = mpfr_get_exp(mh) - 1;
  long ue = E - 52 < -1074 ? -1074 : E - 52;
  mpfr_set_ui_2exp(mu, 1, ue + P, MPFR_RNDN); /* 2^P ulp(h) */
  if (isinf(got)) {
    /* max64 < |h| + 2^P ulp(h), the sign of h */
    mpfr_abs(mt, mh, MPFR_RNDN);
    mpfr_add(mt, mt, mu, MPFR_RNDN);
    if ((got < 0) != (mpfr_sgn(mh) < 0) || mpfr_cmp_d(mt, 0x1.fffffffffffffp1023) <= 0)
      bad(x, y, got, "inf");
    return;
  }
  mpfr_set_d(mt, got, MPFR_RNDN);
  mpfr_sub(mt, mt, mh, MPFR_RNDN);
  mpfr_abs(mt, mt, MPFR_RNDN);
  if (isnan(got) || mpfr_cmp(mt, mu) > 0) bad(x, y, got, "ulp");
#endif
}
#endif

/* A random positive finite word other than 1. */
static double rpos(void) {
  for (;;) {
    double x = f64(rnd64() % 0x7ff0000000000000u);
    if (x != 1 && x != 0) return x;
  }
}

int main(int argc, char **argv) {
  long n = argc > 1 ? atol(argv[1]) : 1000000;
  mpfr_inits2(128, mx, my, mh, mt, mu, (mpfr_ptr)0);
  mpfr_init2(mw, 53);
  mpfr_init2(md, 256);
  for (long i = 0; i < n; i++) check(f64(rnd64()), f64(rnd64()));
  /* y aimed at x^y = 2^t, t in [-1080, 1030] */
  for (long i = 0; i < n; i++) {
    double x = rpos();
    double t = -1080 + 2110 * unif();
    double y = t / log2(x);
    check(x, y);
    check(x, f64(b64(y) + 1));
  }
  /* x < 0, integer y: odd and even */
  for (long i = 0; i < n; i++) {
    double x = rpos();
    double t = -1080 + 2110 * unif();
    double yy = rint(t / log2(x));
    if (fabs(yy) > 0x1p53 || yy == 0) continue;
    check(-x, yy);
    check(-x, yy + (yy > 0 ? -1 : 1));
  }
  /* x near 1, large y, past 2^64 too */
  for (long i = 0; i < n; i++) {
    int k = (int)(rnd64() % 64) - 32;
    double x = f64(0x3ff0000000000000u + k);
    double t = -1080 + 2110 * unif();
    double y = t / log2(x);
    if (k != 0) {
      check(x, y);
      check(-x, rint(y));
      check(x, ldexp(y, (int)(rnd64() % 16)));
    }
  }
  /* small integers to integer powers: exact results */
  for (long i = 0; i < n / 8; i++) {
    int a = (int)(rnd64() % 2000) + 2, m = (int)(rnd64() % 90) + 1;
    double x = (double)(rnd64() & 1 ? -a : a);
    check(x, (double)m);
    check(x, (double)-m);
    check(1.0 / x, (double)m);
  }
  /* powers of two: exact, subnormal ones included */
  for (int e = -1074; e <= 1023; e += 3)
    for (int m = -300; m <= 300; m += 7) {
      check(ldexp(1, e), (double)m);
      check(ldexp(1, e), (double)m / 2);
      check(ldexp(1, e), (double)m / 4);
    }
  /* exact results and midpoints: x = r^(2^k)·2^(2^k·d), y = n/2^k, x^y = r^n·2^(n·d) (the exact
     path of _cr; r^n above 2^53 or subnormal gives a midpoint) */
  for (uint64_t r = 3; r < 200; r += 2)
    for (int k = 0; k <= 5; k++) {
      uint64_t R = r;
      int ok = 1;
      for (int i = 0; i < k && ok; i++) {
        if (R >= 1u << 27) ok = 0;
        else R *= R;
      }
      if (!ok || R >= (uint64_t)1 << 53) continue;
      for (int nn = 1; nn <= 34; nn++) {
        if (k > 0 && nn % 2 == 0) continue;
        double lm = nn * log2((double)r);
        if (lm >= 54) break;
        for (int d = -1100; d <= 1100; d += 1 + (int)(rnd64() % 23)) {
          long ex = (long)d << k;
          if (ex < -1074 || ex > 1023 - 53) continue;
          double x = ldexp((double)R, (int)ex), y = (double)nn / (1 << k);
          check(x, y);
          check(x, -y);
        }
      }
    }
  /* subnormal x */
  for (long i = 0; i < n; i++) {
    double x = f64(rnd64() & 0x000fffffffffffffu);
    check(x, -1.5 + 3 * unif());
    check(x, (-1 + 2 * unif()) * 0x1p-4);
  }
  static const uint64_t sp[] = {
      0, 0x8000000000000000, 1, 0x8000000000000001, 0x000fffffffffffff, 0x0010000000000000,
      0x3ff0000000000000, 0xbff0000000000000, 0x3ff0000000000001, 0x3fefffffffffffff,
      0xbfefffffffffffff, 0x4000000000000000, 0xc000000000000000, 0x3fe0000000000000,
      0xbfe0000000000000, 0x3ff8000000000000, 0xbff8000000000000, 0x4008000000000000,
      0xc008000000000000, 0x4330000000000000, 0x4330000000000001, 0x4340000000000000,
      0xc330000000000001, 0x43efffffffffffff, 0x43f0000000000000, 0xc3f0000000000000,
      0x7fefffffffffffff, 0xffefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000,
      0x7ff8000000000000, 0xfff8000000000000, 0x7ff0000000000001, 0x7ff7ffffffffffff};
  for (unsigned i = 0; i < sizeof sp / sizeof *sp; i++)
    for (unsigned j = 0; j < sizeof sp / sizeof *sp; j++) check(f64(sp[i]), f64(sp[j]));
  /* the hard pairs of CORE-MATH's pow.wc, both signs of y, given as the second argument */
  if (argc > 2) {
    FILE *in = fopen(argv[2], "r");
    if (!in) { perror(argv[2]); return 2; }
    char line[512];
    while (fgets(line, sizeof line, in)) {
      char *h = strchr(line, '#');
      if (h) *h = 0;
      char *c = strchr(line, ',');
      if (!c) continue;
      *c = 0;
      char *e1, *e2;
      double x = strtod(line, &e1), y = strtod(c + 1, &e2);
      if (e1 == line || e2 == c + 1) continue;
      check(x, y);
      check(x, -y);
      check(-x, y);
    }
    fclose(in);
  }
#ifdef MATHRI_TEST_IN
  printf("%ld tests, %ld bad, %ld exact\n", ntest, nbad, nexact);
#else
  printf("%ld tests, %ld bad, %ld failed\n", ntest, nbad, nfail);
#endif
  return nbad != 0;
}
