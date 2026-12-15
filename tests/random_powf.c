/* A binary32 pow or powr (FN(x, y); -DPOWR for powr) against MPFR on random and aimed pairs.

   P < 0 (cr): bit for bit against RN(x^y).
   With -DMATHRI_TEST_IN (an interval version, mathri_f32_in FN(float, float)): lo = RD(x^y) and
   hi = RU(x^y) bit for bit (Mathri.Pow.F32.IN.Inst), the special values at both ends, any NaN for
   a NaN.
   With -DMATHRI_TEST_DIR (P < 0, a function correctly rounded in every mode, Mathri.Dir32Of2; build
   with -frounding-math): also in RD, RU and RZ, bit for bit against x^y rounded in that mode by
   MPFR (the largest finite value toward zero past it, any NaN for a NaN).
   P >= 0 (pN): within 2^P ulp of x^y, or +-inf where a value within 2^P ulp of x^y is beyond the
   largest finite binary32 (Mathri.Pow.PowSpec32, PowrSpec32).
   Both: zeros, infinities, x = 1, y = 0, NaN and the invalid cases bit for bit against MPFR's
   mpfr_pow (C's Annex F) or mpfr_powr (IEEE 754's powr), any NaN for a NaN. powr is NaN on a NaN
   argument (C's F.10.4.7 and IEEE 754's 9.2.1 give powr(+1, y) = 1 for finite y only), where
   mpfr_powr follows pow (powr(+1, NaN) = 1).

   The pairs: random words; x a random word and y aimed at a result anywhere in 2^-152 .. 2^130
   (overflow and underflow included); x < 0 with integer y, odd and even; x near 1 with large y;
   small integers to integer powers (exact results); powers of two to half-integer and integer
   powers (exact, also subnormal); subnormal x; the special words; and, given a file in the
   format of CORE-MATH's powf.wc (lines `x,y # k`), its hard pairs, also with -x for integer y.

   cc -O2 -DFN=mathri_powf_p0 -DP=0 random_powf.c mathri.o -lmpfr -lgmp; ./a.out [N [powf.wc]] */
#include <fenv.h>
#include <math.h>
#include <stdint.h>
#include <mpfr.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef MATHRI_TEST_IN
typedef struct mathri_f32_in { float lo, hi; } mathri_f32_in;
mathri_f32_in FN(float, float);
#else
float FN(float, float);
#endif

static uint32_t b32(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static float f32(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static uint64_t st = 12345;
static uint64_t rnd64(void) {
  uint64_t z = (st += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}
static double unif(void) { return (double)(rnd64() >> 11) * 0x1p-53; }

static mpfr_t mx, my, mh, mt, mu, mw;
static long nbad, ntest;

static __attribute__((unused)) void bad(float x, float y, float got, const char *why) {
  if (nbad++ < 20)
    printf("BAD %s: x=%a y=%a got=%a\n", why, (double)x, (double)y, (double)got);
}

#ifdef POWR
#define MPOW mpfr_powr
#else
#define MPOW mpfr_pow
#endif

#ifdef MATHRI_TEST_DIR
static const int dmodes[3] = {FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const mpfr_rnd_t drnd[3] = {MPFR_RNDD, MPFR_RNDU, MPFR_RNDZ};
static const char *dname[3] = {"RD", "RU", "RZ"};

/* FN in the directed mode k, against MPFR's x^y rounded in that mode. */
static void check_dir(float x, float y) {
  for (int k = 0; k < 3; k++) {
    fesetround(dmodes[k]);
    float got = FN(x, y);
    fesetround(FE_TONEAREST);
    mpfr_set_emin(-148);
    mpfr_set_emax(128);
    int tern = MPOW(mw, mx, my, drnd[k]);
    mpfr_subnormalize(mw, tern, drnd[k]);
    mpfr_set_emin(mpfr_get_emin_min());
    mpfr_set_emax(mpfr_get_emax_max());
    float want = mpfr_get_flt(mw, drnd[k]);
#ifdef POWR
    if (isnan(x) || isnan(y)) want = NAN;
#endif
    if (isnan(want) ? !isnan(got) : b32(got) != b32(want)) bad(x, y, got, dname[k]);
  }
}
#endif

#ifdef MATHRI_TEST_IN
/* x^y rounded in mode r to binary32 (24 bits in the binary32 exponent range) */
static float rnd32(mpfr_rnd_t r) {
  mpfr_set_emin(-148);
  mpfr_set_emax(128);
  int tern = MPOW(mw, mx, my, r);
  mpfr_subnormalize(mw, tern, r);
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  return mpfr_get_flt(mw, r);
}

/* both ends against RD and RU of x^y: lo == hi exactly when it is a binary32 */
static void check(float x, float y) {
  mathri_f32_in got = FN(x, y);
  ntest++;
  mpfr_set_flt(mx, x, MPFR_RNDN);
  mpfr_set_flt(my, y, MPFR_RNDN);
#ifdef POWR
  if (isnan(x) || isnan(y)) {
    if (!isnan(got.lo) || !isnan(got.hi)) bad(x, y, got.lo, "nan");
    return;
  }
#endif
  float lo = rnd32(MPFR_RNDD), hi = rnd32(MPFR_RNDU);
  if (isnan(lo)) {
    if (!isnan(got.lo) || !isnan(got.hi))
      if (nbad++ < 20)
        printf("BAD nan: x=%a y=%a got=[%a, %a]\n", (double)x, (double)y, (double)got.lo,
               (double)got.hi);
    return;
  }
  if (b32(got.lo) != b32(lo) || b32(got.hi) != b32(hi))
    if (nbad++ < 20)
      printf("BAD encl: x=%a y=%a got=[%a, %a] want=[%a, %a]\n", (double)x, (double)y, (double)got.lo,
             (double)got.hi, (double)lo, (double)hi);
}
#else
static void check(float x, float y) {
  float got = FN(x, y);
  ntest++;
  mpfr_set_flt(mx, x, MPFR_RNDN);
  mpfr_set_flt(my, y, MPFR_RNDN);
  /* RN(x^y) in binary32: MPFR rounds correctly to 24 bits in the binary32 exponent range */
  mpfr_set_emin(-148);
  mpfr_set_emax(128);
  int tern = MPOW(mw, mx, my, MPFR_RNDN);
  mpfr_subnormalize(mw, tern, MPFR_RNDN);
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  float want = mpfr_get_flt(mw, MPFR_RNDN);
#ifdef POWR
  if (isnan(x) || isnan(y)) want = NAN;
#endif
  if (isnan(want)) {
    if (!isnan(got)) bad(x, y, got, "nan");
#if defined(MATHRI_TEST_DIR) && P < 0
    check_dir(x, y);
#endif
    return;
  }
#if P < 0
  if (b32(got) != b32(want)) bad(x, y, got, "cr");
#ifdef MATHRI_TEST_DIR
  check_dir(x, y);
#endif
#else
  if (x == 0 || y == 0 || x == 1 || isinf(x) || isinf(y) || isnan(x) || isnan(y)) {
    if (b32(got) != b32(want)) bad(x, y, got, "special");
    return;
  }
  MPOW(mh, mx, my, MPFR_RNDN); /* 64 bits, no overflow */
  /* ulp(h) = 2^max(E - 23, -149), 2^E <= |h| < 2^(E+1) */
  long E = mpfr_get_exp(mh) - 1;
  long ue = E - 23 < -149 ? -149 : E - 23;
  mpfr_set_ui_2exp(mu, 1, ue + P, MPFR_RNDN); /* 2^P ulp(h) */
  if (isinf(got)) {
    /* max32 < |h| + 2^P ulp(h), the sign of h */
    mpfr_abs(mt, mh, MPFR_RNDN);
    mpfr_add(mt, mt, mu, MPFR_RNDN);
    if ((got < 0) != (mpfr_sgn(mh) < 0) || mpfr_cmp_d(mt, 0x1.fffffep127) <= 0)
      bad(x, y, got, "inf");
    return;
  }
  mpfr_set_flt(mt, got, MPFR_RNDN);
  mpfr_sub(mt, mt, mh, MPFR_RNDN);
  mpfr_abs(mt, mt, MPFR_RNDN);
  if (isnan(got) || mpfr_cmp(mt, mu) > 0) bad(x, y, got, "ulp");
#endif
}
#endif

/* A random positive finite word other than 1. */
static float rpos(void) {
  for (;;) {
    float x = f32((uint32_t)(rnd64() % 0x7f800000u));
    if (x != 1 && x != 0) return x;
  }
}

int main(int argc, char **argv) {
  long n = argc > 1 ? atol(argv[1]) : 1000000;
  mpfr_inits2(64, mx, my, mh, mt, mu, (mpfr_ptr)0);
  mpfr_init2(mw, 24);
  for (long i = 0; i < n; i++) check(f32((uint32_t)rnd64()), f32((uint32_t)rnd64()));
  /* y aimed at x^y = 2^t, t in [-152, 130] */
  for (long i = 0; i < n; i++) {
    float x = rpos();
    double t = -152 + 282 * unif();
    float y = (float)(t / log2((double)x));
    check(x, y);
    check(x, f32(b32(y) + 1));
  }
  /* x < 0, integer y: odd and even */
  for (long i = 0; i < n; i++) {
    float x = rpos();
    double t = -152 + 282 * unif();
    double yy = rint(t / log2((double)x));
    if (fabs(yy) > 0x1p24 || yy == 0) continue;
    check(-x, (float)yy);
    check(-x, (float)(yy + (yy > 0 ? -1 : 1)));
  }
  /* x near 1, large y */
  for (long i = 0; i < n; i++) {
    int k = (int)(rnd64() % 64) - 32;
    float x = f32((uint32_t)(0x3f800000 + k));
    double t = -152 + 282 * unif();
    float y = (float)(t / log2((double)x));
    if (k != 0) {
      check(x, y);
      check(-x, rintf(y));
    }
  }
  /* small integers to integer powers: exact results */
  for (long i = 0; i < n / 8; i++) {
    int a = (int)(rnd64() % 2000) + 2, m = (int)(rnd64() % 24) + 1;
    float x = (float)(rnd64() & 1 ? -a : a);
    check(x, (float)m);
    check(x, (float)-m);
    check(1.0f / x, (float)m);
  }
  /* powers of two: exact, subnormal ones included */
  for (int e = -149; e <= 127; e++)
    for (int m = -300; m <= 300; m++) {
      check(ldexpf(1, e), (float)m);
      check(ldexpf(1, e), (float)m / 2);
      check(ldexpf(1, e), (float)m / 4);
    }
  /* subnormal x */
  for (long i = 0; i < n; i++) {
    float x = f32((uint32_t)rnd64() & 0x007fffff);
    check(x, -1.5f + 3 * (float)unif());
    check(x, (float)(-1 + 2 * unif()) * 0x1p-4f);
  }
  static const uint32_t sp[] = {0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x3f800000,
                                0xbf800000, 0x3f800001, 0x3f7fffff, 0xbf7fffff, 0x40000000,
                                0xc0000000, 0x3f000000, 0xbf000000, 0x3fc00000, 0xbfc00000,
                                0x40400000, 0xc0400000, 0x4b000000, 0x4b000001, 0x4b800000,
                                0xcb000001, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000,
                                0x7fc00000, 0xffc00000, 0x7f800001, 0x7fbfffff};
  for (unsigned i = 0; i < sizeof sp / sizeof *sp; i++)
    for (unsigned j = 0; j < sizeof sp / sizeof *sp; j++) check(f32(sp[i]), f32(sp[j]));
  if (argc > 2) {
    FILE *f = fopen(argv[2], "r");
    if (!f) {
      perror(argv[2]);
      return 2;
    }
    char line[256];
    long nh = 0;
    while (fgets(line, sizeof line, f)) {
      double x, y;
      if (line[0] == '#' || sscanf(line, "%la,%la", &x, &y) != 2) continue;
      nh++;
      check((float)x, (float)y);
      if (rint(y) == y) check((float)-x, (float)y);
    }
    fclose(f);
    printf("%ld hard pairs\n", nh);
  }
  printf("%ld tests, %ld bad\n", ntest, nbad);
  return nbad != 0;
}
