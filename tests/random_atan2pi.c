/* A binary64 atan2pi (FN, first argument y) against MPFR (mpfr_atan2pi) on random and hard pairs.

   P < 0 (cr): bit for bit against RN(atan2(y, x)/pi).
   With -DMATHRI_TEST_DIR (P < 0, a function correctly rounded in every mode; build with
   -frounding-math): also in RD, RU and RZ, bit for bit against atan2(y, x)/pi rounded in that mode
   by MPFR (any NaN for a NaN).
   P >= 0 (pN): within 2^P ulp of atan2(y, x)/pi (Mathri.Atanpi.Atan2piSpec64).
   Both: NaN on a NaN; zeros and infinities bit for bit against RN of C23's values (as MPFR has
   them: atan2pi(±0, -0) = ±1, atan2pi(±∞, -∞) = ±3/4, …).

   The pairs: random words; close exponents; every quadrant near the axes and the diagonals; the
   ratios 2^-120 … 1, across the tiny range (x > 0, |y/x| ≤ 2^-55) and the clamp; the tiny range
   aimed at a midpoint of the result, normal or subnormal, and at the least subnormals; the
   continued-fraction convergents of tan(πm) for random midpoints m (the hard cases of rounding);
   subnormals, and pairs that need the prescaling (both below 2^-968); the special words. The
   convergents also aim at binary64 values (the hard cases of the directed modes). An optional file
   in the format of CORE-MATH's atan2pi.wc (lines `y,x`) adds its hard pairs, with every sign.

   cc -O2 -DFN=mathri_atan2pi_p0 -DP=0 random_atan2pi.c mathri.o -lmpfr -lgmp; ./a.out [N [atan2pi.wc]] */
#include <fenv.h>
#include <math.h>
#include <stdint.h> /* before mpfr.h: mpfr_get_uj */
#include <mpfr.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

static mpfr_t mx, my, mh, mt, mu, mw;
static long nbad, ntest, nhard;

static void bad(double y, double x, double got, const char *why) {
  if (nbad++ < 20) printf("BAD %s: y=%a x=%a got=%a\n", why, y, x, got);
}

/* atan2(y, x)/pi rounded to binary64 in the mode r by MPFR, with my, mx set */
static double atan2_r(mpfr_rnd_t r) {
  mpfr_set_emin(-1073);
  mpfr_set_emax(1024);
  int tern = mpfr_atan2pi(mw, my, mx, r);
  mpfr_subnormalize(mw, tern, r);
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  return mpfr_get_d(mw, r);
}

#ifdef MATHRI_TEST_IN
static void check(double y, double x) {
  mathri_f64_in got = FN(y, x);
  ntest++;
  if (isnan(x) || isnan(y)) {
    if (!isnan(got.lo) || !isnan(got.hi)) bad(y, x, got.lo, "nan");
    return;
  }
  mpfr_set_d(mx, x, MPFR_RNDN);
  mpfr_set_d(my, y, MPFR_RNDN);
  if (b64(got.lo) != b64(atan2_r(MPFR_RNDD))) bad(y, x, got.lo, "lo");
  if (b64(got.hi) != b64(atan2_r(MPFR_RNDU))) bad(y, x, got.hi, "hi");
}
#else
#if defined(MATHRI_TEST_DIR) && P < 0
static const int dmodes[3] = {FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const mpfr_rnd_t drnd[3] = {MPFR_RNDD, MPFR_RNDU, MPFR_RNDZ};
static const char *dname[3] = {"RD", "RU", "RZ"};

/* FN in the directed mode k, against MPFR's atan2(y, x)/pi rounded in that mode (mx, my set). */
static void check_dir(double y, double x) {
  for (int k = 0; k < 3; k++) {
    fesetround(dmodes[k]);
    double got = FN(y, x);
    fesetround(FE_TONEAREST);
    if (isnan(x) || isnan(y)) {
      if (!isnan(got)) bad(y, x, got, dname[k]);
      continue;
    }
    if (b64(got) != b64(atan2_r(drnd[k]))) bad(y, x, got, dname[k]);
  }
}
#define CHECK_DIR(y, x) check_dir(y, x)
#else
#define CHECK_DIR(y, x) ((void)0)
#endif

static void check(double y, double x) {
  double got = FN(y, x);
  ntest++;
  mpfr_set_d(mx, x, MPFR_RNDN);
  mpfr_set_d(my, y, MPFR_RNDN);
  if (isnan(x) || isnan(y)) {
    if (!isnan(got)) bad(y, x, got, "nan");
    CHECK_DIR(y, x);
    return;
  }
  double want = atan2_r(MPFR_RNDN); /* RN(atan2(y, x)/pi) */
#if P < 0
  if (b64(got) != b64(want)) bad(y, x, got, "cr");
  CHECK_DIR(y, x);
#else
  if (x == 0 || y == 0 || isinf(x) || isinf(y)) {
    if (b64(got) != b64(want)) bad(y, x, got, "special");
    return;
  }
  mpfr_atan2pi(mh, my, mx, MPFR_RNDN); /* 128 bits */
  /* ulp(h) = 2^max(E - 52, -1074), 2^E <= |h| < 2^(E+1) */
  long E = mpfr_get_exp(mh) - 1;
  long ue = E - 52 < -1074 ? -1074 : E - 52;
  mpfr_set_ui_2exp(mu, 1, ue + P, MPFR_RNDN); /* 2^P ulp(h) */
  mpfr_set_d(mt, got, MPFR_RNDN);
  mpfr_sub(mt, mt, mh, MPFR_RNDN);
  mpfr_abs(mt, mt, MPFR_RNDN);
  if (isnan(got) || isinf(got) || mpfr_cmp(mt, mu) > 0) bad(y, x, got, "ulp");
#endif
}
#endif

/* (±y, ±x) */
static void check4(double y, double x) {
  check(y, x);
  check(-y, x);
  check(y, -x);
  check(-y, -x);
}

/* The convergents p/q of β·2^-d (β = |tan(πm)|) for a random midpoint m in [2^-54, 1) (a random
   binary64 m for `exact`): each pair (kp, kq) in [2^52, 2^53)^2, at a random scale, with
   y = kp·2^(s + d) and x = ±kq·2^s. */
static void hard(mpfr_t m, mpfr_t b, mpfr_t t, mpfr_t pi2, int exact) {
  uint64_t w = 0x3c90000000000000u + rnd64() % (0x3fefffffffffffffu - 0x3c90000000000000u);
  mpfr_set_d(m, f64(w), MPFR_RNDN);
  if (!exact) {
    mpfr_set_d(t, f64(w + 1), MPFR_RNDN);
    mpfr_add(m, m, t, MPFR_RNDN);
    mpfr_mul_2si(m, m, -1, MPFR_RNDN);
  }
  int side = mpfr_cmp(m, pi2) < 0 ? 1 : -1;
  mpfr_tanpi(b, m, MPFR_RNDN);
  mpfr_abs(b, b, MPFR_RNDN);
  int d = (int)mpfr_get_exp(b) - (int)(rnd64() % 2);
  mpfr_mul_2si(t, b, -d, MPFR_RNDN); /* in [1/2, 2) */
  /* continued fraction of t */
  unsigned __int128 p0 = 0, q0 = 1, p1 = 1, q1 = 0;
  for (int it = 0; it < 80; it++) {
    mpfr_t a;
    mpfr_init2(a, mpfr_get_prec(t));
    mpfr_floor(a, t);
    if (mpfr_cmp_ui(a, 1u << 30) > 0) { mpfr_clear(a); break; }
    uint64_t aq = mpfr_get_ui(a, MPFR_RNDZ);
    mpfr_sub(t, t, a, MPFR_RNDN);
    mpfr_clear(a);
    unsigned __int128 p2 = aq * p1 + p0, q2 = aq * q1 + q0;
    if (q2 >= ((unsigned __int128)1 << 53) || p2 >= ((unsigned __int128)1 << 54)) break;
    uint64_t p = (uint64_t)p2, q = (uint64_t)q2;
    uint64_t mxv = p > q ? p : q, mn = p < q ? p : q;
    if (mn > 0) {
      uint64_t klo = ((1ull << 52) + mn - 1) / mn, khi = ((1ull << 53) - 1) / mxv;
      if (klo <= khi) {
        uint64_t k = klo + rnd64() % (khi - klo + 1);
        int s = (int)(rnd64() % 1600) - 800 - 53;
        double y = ldexp((double)(k * p), s + d), x = ldexp((double)(k * q), s);
        if (side < 0) x = -x;
        if (y != 0 && x != 0 && !isinf(y) && !isinf(x)) {
          nhard++;
          check(y, x);
          check(-y, x);
          check(f64(b64(y) + 1), x);
          check(y, f64(b64(x) + 1));
        }
      }
    }
    p0 = p1; q0 = q1; p1 = p2; q1 = q2;
    if (mpfr_zero_p(t)) break;
    mpfr_ui_div(t, 1, t, MPFR_RNDN);
  }
}

int main(int argc, char **argv) {
  long n = argc > 1 ? atol(argv[1]) : 1000000;
  mpfr_inits2(128, mx, my, mh, mt, mu, (mpfr_ptr)0);
  mpfr_init2(mw, 53);
  for (long i = 0; i < n; i++) check(f64(rnd64()), f64(rnd64()));
  /* close exponents, every quadrant */
  for (long i = 0; i < n; i++) {
    uint64_t a = rnd64() & 0x7fffffffffffffffu;
    uint64_t b = (a & 0x7ff0000000000000u) + (rnd64() & 0x003fffffffffffffu) - 0x0010000000000000u;
    check4(f64(a), f64(b & 0x7fffffffffffffffu));
  }
  /* near the diagonals: |y| within a few ulp of |x| */
  for (long i = 0; i < n; i++) {
    uint64_t a = rnd64() % 0x7fe0000000000000u + 0x0010000000000000u;
    check4(f64(a), f64(a + rnd64() % 9 - 4));
  }
  /* the ratios 2^-120 … 2^0: the tiny range, the clamp, both sides of the axes */
  for (long i = 0; i < n; i++) {
    uint64_t a = rnd64() % 0x7f80000000000000u + 0x0780000000000000u;
    uint64_t sh = (rnd64() % 121) << 52;
    double big = f64(a),
           small = f64(a - sh + (rnd64() & 0x000fffffffffffffu) - 0x0008000000000000u);
    check4(small, big);
    check4(big, small);
  }
  /* the tiny range aimed at a midpoint m of the result, normal (2^-1022 ≤ m ≤ 2^-56) or subnormal:
     x > 0, y about π·m·x */
  {
    mpfr_t pi;
    mpfr_init2(pi, 128);
    mpfr_const_pi(pi, MPFR_RNDN);
    for (long i = 0; i < n; i++) {
      int e = (int)(rnd64() % 1021) - 1076; /* 2^e ≤ m < 2^(e+1), e in [-1076, -56] */
      if (e >= -1022) {
        mpfr_set_ui(mt, (rnd64() & 0x000fffffffffffffu) | 0x0010000000000000u, MPFR_RNDN);
        mpfr_add_d(mt, mt, 0.5, MPFR_RNDN);
        mpfr_mul_2si(mt, mt, e - 52, MPFR_RNDN);
      } else {
        uint64_t k = e < -1074 ? 0 : rnd64() % (1ull << (e + 1074 + 1));
        mpfr_set_ui(mt, k, MPFR_RNDN);
        mpfr_add_d(mt, mt, 0.5, MPFR_RNDN);
        mpfr_mul_2si(mt, mt, -1074, MPFR_RNDN);
      }
      mpfr_mul(mt, mt, pi, MPFR_RNDN);
      /* x large enough for y = π·m·x to be normal */
      double x = f64((rnd64() % 0x0500000000000000u) + 0x7a00000000000000u);
      if (e > -600) x = f64(rnd64() % 0x7fd0000000000000u + 0x0010000000000000u);
      mpfr_mul_d(mt, mt, x, MPFR_RNDN);
      double y0 = mpfr_get_d(mt, MPFR_RNDN);
      if (y0 == 0 || isinf(y0)) continue;
      for (int k = -2; k <= 2; k++) check(f64(b64(y0) + k), x);
    }
    mpfr_clear(pi);
  }
  /* the hard cases */
  {
    mpfr_t m, b, t, pi2;
    mpfr_inits2(512, m, b, t, pi2, (mpfr_ptr)0);
    mpfr_set_d(pi2, 0.5, MPFR_RNDN);
    for (long i = 0; i < n / 16; i++) hard(m, b, t, pi2, 0);
#if (defined(MATHRI_TEST_DIR) && P < 0) || defined(MATHRI_TEST_IN)
    for (long i = 0; i < n / 16; i++) hard(m, b, t, pi2, 1);
#endif
    mpfr_clears(m, b, t, pi2, (mpfr_ptr)0);
  }
  /* subnormals and the prescaling range (both below 2^-968) */
  for (long i = 0; i < n; i++) {
    check4(f64(rnd64() & 0x000fffffffffffffu), f64(rnd64() & 0x000fffffffffffffu));
    check4(f64(rnd64() & 0x000fffffffffffffu), f64(rnd64() & 0x7fffffffffffffffu));
    check4(f64(rnd64() % 0x0380000000000000u), f64(rnd64() % 0x0380000000000000u));
  }
  static const uint64_t sp[] = {0, 0x8000000000000000u, 1, 0x8000000000000001u,
                                0x000fffffffffffffu, 0x0010000000000000u, 0x3ff0000000000000u,
                                0xbff0000000000000u, 0x7fefffffffffffffu, 0xffefffffffffffffu,
                                0x7ff0000000000000u, 0xfff0000000000000u, 0x7ff8000000000000u,
                                0xfff8000000000000u, 0x7ff0000000000001u, 0x7ff7ffffffffffffu,
                                0x0370000000000000u, 0x036fffffffffffffu, 0x0360000000000000u,
                                0x3c90000000000000u, 0x3c80000000000000u, 0x0350000000000000u};
  for (unsigned i = 0; i < sizeof sp / sizeof *sp; i++)
    for (unsigned j = 0; j < sizeof sp / sizeof *sp; j++) check(f64(sp[i]), f64(sp[j]));
  if (argc > 2) {
    FILE *f = fopen(argv[2], "r");
    if (!f) {
      perror(argv[2]);
      return 2;
    }
    char line[256];
    long nh = 0;
    while (fgets(line, sizeof line, f)) {
      double y, x;
      if (line[0] == '#' || sscanf(line, "%la,%la", &y, &x) != 2) continue;
      nh++;
      check4(y, x);
    }
    fclose(f);
    printf("%ld hard pairs\n", nh);
  }
  printf("%ld tests (%ld hard ratios), %ld bad\n", ntest, nhard, nbad);
  return nbad != 0;
}
