/* compoundn (FN(x, n), n an int64_t), binary32 or binary64 (-DF64), against MPFR's
   mpfr_compound_si on random and aimed pairs.

   P < 0 (cr): bit for bit against RN((1 + x)^n) (Mathri.Compoundn.CompoundnSpec32CR, 64CR).
   With -DMATHRI_TEST_IN (an interval version, mathri_f32_in FN(float, int64_t) or with -DF64
   mathri_f64_in FN(double, int64_t)):
   lo = RD((1 + x)^n) and hi = RU((1 + x)^n) bit for bit
   (Mathri.Compoundn.CompoundnSpec32In, 64In), the
   special values at both ends, any NaN for a NaN.
   With -DMATHRI_TEST_DIR (P < 0, a function correctly rounded in every mode; build with
   -frounding-math): also in RD, RU and RZ, bit for bit against (1 + x)^n rounded in that mode, and
   overflow raised exactly where that rounding with an unbounded exponent passes the largest finite
   value (MathriEmit.dirOverflow).
   P >= 0 (pN): within 2^P ulp of (1 + x)^n, or +inf where a value within 2^P ulp of (1 + x)^n is
   beyond the largest finite value (Mathri.Compoundn.CompoundnSpec32, CompoundnSpec64).
   Both: n = 0, zeros, x = -1, infinities, NaN and x < -1 bit for bit against mpfr_compound_si (C's
   Annex F, F.10.4.2; n = 0 gives 1 even for a NaN), any NaN for a NaN.
   The reference is (1 + x)^n to 200 bits in the same mode, rounded to the format: MPFR 4.2.2's mpfr_compound_si
   misrounds at precision 24 (a wrong rounding direction in its log2p1, fixed on MPFR's master by
   7759068dc).

   The pairs: random words with small n, with n of 32 and of 64 random bits; tiny x with large n
   (where n·x is moderate, the hard regime of the binary32 search); x = 2^k - 1 (exact powers of
   two) and x near -1; n = -1, 1, 2 over the whole range; subnormal x; the special words with the
   special integers; x around the overflow threshold.

   cc -O2 [-DF64] -DFN=mathri_compoundnf_p0 -DP=0 random_compoundn.c mathri.o -lmpfr -lgmp
   ./a.out [N] */
#include <fenv.h>
#include <float.h>
#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <mpfr.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef F64
typedef double T;
typedef uint64_t U;
#define PREC 53
#define EMIN (-1073)
#define EMAX 1024
#define SUBS 1074
#define MAXF DBL_MAX
#define NAME "compoundn"
#define mpfr_set_T mpfr_set_d
#define mpfr_get_T mpfr_get_d
#define IN_T mathri_f64_in
#else
typedef float T;
typedef uint32_t U;
#define PREC 24
#define EMIN (-148)
#define EMAX 128
#define SUBS 149
#define MAXF FLT_MAX
#define NAME "compoundnf"
#define mpfr_set_T mpfr_set_flt
#define mpfr_get_T mpfr_get_flt
#define IN_T mathri_f32_in
#endif

#ifdef MATHRI_TEST_IN
typedef struct IN_T { T lo, hi; } IN_T;
IN_T FN(T, int64_t);
#else
T FN(T, int64_t);
#endif

static U bits(T f) { U u; memcpy(&u, &f, sizeof u); return u; }
static T of_bits(U u) { T f; memcpy(&f, &u, sizeof f); return f; }

static uint64_t st = 12345;
static uint64_t rnd64(void) {
  uint64_t z = (st += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}
static double unif(void) { return (double)(rnd64() >> 11) * 0x1p-53; }

static mpfr_t mx, mh, mt, mu, mw;
static long nbad, ntest;

static __attribute__((unused)) void bad(T x, long long n, T got, const char *why) {
  if (nbad++ < 20) printf("BAD %s: x=%a n=%lld got=%a\n", why, (double)x, n, (double)got);
}

/* compoundn(x, n) for any 64-bit n. mpfr_compound_si takes a long, which is 32 bits on Windows
   (LLP64): beyond, the special inputs (0, x <= -1, infinities, NaN) go to mpfr_compound_si with an n
   of the same sign, and the others to mpfr_pow_sj on 1 + x, computed exactly. */
static int compound(mpfr_ptr r, mpfr_srcptr x, long long n, mpfr_rnd_t m) {
  if (n >= LONG_MIN && n <= LONG_MAX) return mpfr_compound_si(r, x, (long)n, m);
  if (!mpfr_number_p(x) || mpfr_zero_p(x) || mpfr_cmp_si(x, -1) <= 0)
    return mpfr_compound_si(r, x, n > 0 ? LONG_MAX : LONG_MIN, m);
  mpfr_exp_t emin = mpfr_get_emin(), emax = mpfr_get_emax();
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  mpfr_t t;
  mpfr_init2(t, 1200); /* 1 + x exact for any binary64 x */
  mpfr_add_ui(t, x, 1, MPFR_RNDN);
  mpfr_set_emin(emin);
  mpfr_set_emax(emax);
  int tern = mpfr_pow_sj(r, t, (intmax_t)n, m);
  mpfr_clear(t);
  return tern;
}

/* (1 + x)^n (x in mx) rounded in the mode m to the format: to 200 bits in m, then to PREC bits in
   the format's exponent range in m (exact in the directed modes: the format's numbers are among the
   200-bit ones) */
static __attribute__((unused)) T rnd_T(long long n, mpfr_rnd_t m) {
  compound(mh, mx, n, m);
  mpfr_set_emin(EMIN);
  mpfr_set_emax(EMAX);
  int tern = mpfr_set(mw, mh, m);
  tern = mpfr_check_range(mw, tern, m);
  mpfr_subnormalize(mw, tern, m);
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  return mpfr_get_T(mw, m);
}

#ifdef MATHRI_TEST_DIR
static const int dmodes[3] = {FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const mpfr_rnd_t drnd[3] = {MPFR_RNDD, MPFR_RNDU, MPFR_RNDZ};
static const char *dname[3] = {"RD", "RU", "RZ"};

/* FN in the directed mode k, against (1 + x)^n rounded in that mode; the overflow flag where that
   rounding with an unbounded exponent passes the largest finite value */
static void check_dir(T x, long long n) {
  for (int k = 0; k < 3; k++) {
    fesetround(dmodes[k]);
    feclearexcept(FE_ALL_EXCEPT);
    T got = FN(x, n);
    int ovf = fetestexcept(FE_OVERFLOW) != 0;
    fesetround(FE_TONEAREST);
    T want = rnd_T(n, drnd[k]);
    if (isnan(want) ? !isnan(got) : bits(got) != bits(want)) bad(x, n, got, dname[k]);
    if (isnan(want) || isinf(x) || x == 0 || x == -1 || n == 0) continue;
    mpfr_set(mw, mh, drnd[k]); /* PREC bits, MPFR's whole exponent range */
    if (ovf != (mpfr_cmp_d(mw, (double)MAXF) > 0))
      bad(x, n, got, ovf ? "spurious overflow" : "no overflow");
  }
}
#endif

#ifdef MATHRI_TEST_IN
/* both ends against RD and RU of (1 + x)^n: lo == hi exactly when it is in the format */
static void check(T x, long long n) {
  IN_T got = FN(x, n);
  ntest++;
  mpfr_set_T(mx, x, MPFR_RNDN);
  T lo = rnd_T(n, MPFR_RNDD), hi = rnd_T(n, MPFR_RNDU);
  if (isnan(lo)) {
    if (!isnan(got.lo) || !isnan(got.hi))
      if (nbad++ < 20)
        printf("BAD nan: x=%a n=%lld got=[%a, %a]\n", (double)x, n, (double)got.lo, (double)got.hi);
    return;
  }
  if (bits(got.lo) != bits(lo) || bits(got.hi) != bits(hi))
    if (nbad++ < 20)
      printf("BAD encl: x=%a n=%lld got=[%a, %a] want=[%a, %a]\n", (double)x, n, (double)got.lo,
             (double)got.hi, (double)lo, (double)hi);
}
#else
static void check(T x, long long n) {
  T got = FN(x, n);
  ntest++;
  mpfr_set_T(mx, x, MPFR_RNDN);
  compound(mh, mx, n, MPFR_RNDN);
  /* RN in the format: (1 + x)^n to 200 bits, rounded to PREC bits in the format's exponent range */
  mpfr_set_emin(EMIN);
  mpfr_set_emax(EMAX);
  int tern = mpfr_set(mw, mh, MPFR_RNDN);
  tern = mpfr_check_range(mw, tern, MPFR_RNDN);
  mpfr_subnormalize(mw, tern, MPFR_RNDN);
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  T want = mpfr_get_T(mw, MPFR_RNDN);
  if (isnan(want)) {
    if (!isnan(got)) bad(x, n, got, "nan");
#if defined(MATHRI_TEST_DIR) && P < 0
    check_dir(x, n);
#endif
    return;
  }
#if P < 0
  if (bits(got) != bits(want)) bad(x, n, got, "cr");
#ifdef MATHRI_TEST_DIR
  check_dir(x, n);
#endif
  return;
#endif
  if (n == 0 || x == 0 || x == -1 || isinf(x) || isnan(x)) {
    if (bits(got) != bits(want)) bad(x, n, got, "special");
    return;
  }
  /* ulp(h) = 2^max(E - PREC + 1, -SUBS), 2^E <= |h| < 2^(E+1) */
  long E = mpfr_get_exp(mh) - 1;
  long ue = E - (PREC - 1) < -SUBS ? -SUBS : E - (PREC - 1);
  mpfr_set_ui_2exp(mu, 1, ue + P, MPFR_RNDN); /* 2^P ulp(h) */
  if (isinf(got)) {
    /* +inf, max < h + 2^P ulp(h) */
    mpfr_add(mt, mh, mu, MPFR_RNDN);
    if (got < 0 || mpfr_cmp_d(mt, (double)MAXF) <= 0) bad(x, n, got, "inf");
    return;
  }
  mpfr_set_T(mt, got, MPFR_RNDN);
  mpfr_sub(mt, mt, mh, MPFR_RNDN);
  mpfr_abs(mt, mt, MPFR_RNDN);
  if (isnan(got) || mpfr_cmp(mt, mu) > 0) bad(x, n, got, "ulp");
}
#endif

/* A random finite word above -1, not zero. */
static T rdom(void) {
  for (;;) {
    T x = of_bits((U)rnd64());
    if (isfinite(x) && x != 0 && x > -1) return x;
  }
}

/* A random n of up to 63 bits, either sign, not zero. */
static long long rbig(void) {
  long long n = (long long)(rnd64() >> (rnd64() % 64 + 1));
  if (n == 0) n = 1;
  return rnd64() & 1 ? -n : n;
}

int main(int argc, char **argv) {
  long N = argc > 1 ? atol(argv[1]) : 1000000;
  mpfr_inits2(200, mx, mh, mt, mu, (mpfr_ptr)0);
  mpfr_init2(mw, PREC);
  for (long i = 0; i < N; i++) {
    uint64_t r = rnd64();
    T x = of_bits((U)rnd64());
    check(x, (long long)(r % 41) - 20);
    check(x, (long long)(int32_t)(uint32_t)r);
    check(x, (long long)rnd64());
    check(rdom(), rbig());
  }
  /* tiny x, n with n·log2(1 + x) in [-160, 140]: the results across the whole range */
  for (long i = 0; i < N; i++) {
    int k = (int)(rnd64() % (SUBS - 1)) + 1; /* |x| ~ 2^-k */
    T x = (T)ldexp(1.0 + unif(), -k);
    if (rnd64() & 1) x = -x;
    double l = log2(1.0 + (double)x);
    if (x != 0 && x > -1 && l != 0) {
      double t = -160 + 300 * unif();
      double nd = t / l;
      if (fabs(nd) < 0x1p63) check(x, (long long)nd);
    }
  }
  /* x = 2^k - 1 (exact powers of two), x near -1 */
  for (long i = 0; i < N; i++) {
    int k = (int)(rnd64() % 40) - 20;
    T x = (T)(ldexp(1.0, k) - 1);
    long long n = (long long)(rnd64() % 400) - 200;
    check(x, n);
    check(of_bits(bits(x) + 1), n);
    check(of_bits(bits(x) - 1), n);
    T y = of_bits(bits((T)-1) - 1 - (U)(rnd64() % 1000)); /* -1 + a few ulp */
    check(y, (long long)(rnd64() % 41) - 20);
    check(y, rbig());
  }
  /* n = +-1, 2 over the whole range */
  for (long i = 0; i < N; i++) {
    T x = rdom();
    check(x, 1);
    check(x, -1);
    check(x, 2);
    check(x, -2);
  }
  /* subnormal x */
  for (long i = 0; i < N; i++) {
    U mant = (U)rnd64() & (((U)1 << (PREC - 1)) - 1);
    T x = of_bits(mant | ((U)(rnd64() & 1) << (sizeof(U) * 8 - 1)));
    check(x, (long long)(rnd64() % 21) - 10);
    check(x, rbig());
  }
  /* special words and integers */
  const T sw[] = {0, -(T)0, INFINITY, -INFINITY, NAN, -NAN, 1, -1, of_bits(1), -of_bits(1), MAXF, -MAXF,
                  2, -2, 0.5, -0.5, -1.5, 3, of_bits(bits((T)-1) - 1), of_bits(bits((T)-1) + 1)};
  static const long long sn[] = {0, 1, -1, 2, -2, 3, -3, 127, 128, -149, -150, 0x1000001,
                                 0x20000000000001, 0x7fffffffffffffff, -0x7fffffffffffffff - 1};
  for (unsigned i = 0; i < sizeof sw / sizeof *sw; i++)
    for (unsigned j = 0; j < sizeof sn / sizeof *sn; j++) check(sw[i], sn[j]);
  /* results around the overflow threshold 2^EMAX: x next to 2^(EMAX/n) - 1, and the exact ones */
  static const long long on[] = {2, 4, 8, 3, -3, 5, -5, 21, -21, EMAX - 1, 1 - EMAX, EMAX + 1,
                                 -EMAX - 1, 13113, 100001, -100001, 0x20000000000001,
                                 -0x20000000000001};
  for (unsigned i = 0; i < sizeof on / sizeof *on; i++) {
    double e = (double)EMAX / (double)on[i];
    T t = (T)(fabs(e) < 1 ? expm1(e * 0.69314718055994530942) : exp2(e) - 1);
    for (int d = -4; d <= 4; d++) check(of_bits(bits(t) + (U)d), on[i]);
  }
  for (int k = 1; k <= 32; k *= 2) check((T)(ldexp(1.0, -k) - 1), -EMAX / k); /* = 2^EMAX */
  printf("%s: %ld pairs, %ld bad\n", NAME, ntest, nbad);
  return nbad != 0;
}
