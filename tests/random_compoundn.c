/* compoundn (FN(x, n), n a long long), binary32 or binary64 (-DF64), against MPFR's
   mpfr_compound_si on random and aimed pairs.

   P >= 0 (pN): within 2^P ulp of (1 + x)^n, or +inf where a value within 2^P ulp of (1 + x)^n is
   beyond the largest finite value (Mathri.Compoundn.CompoundnSpec32, CompoundnSpec64). There is no
   cr. n = 0, zeros, x = -1, infinities, NaN and x < -1 bit for bit against mpfr_compound_si (C's
   Annex F, F.10.4.2; n = 0 gives 1 even for a NaN), any NaN for a NaN.

   The pairs: random words with small n, with n of 32 and of 64 random bits; tiny x with large n
   (where n·x is moderate, the hard regime of the binary32 search); x = 2^k - 1 (exact powers of
   two) and x near -1; n = -1, 1, 2 over the whole range; subnormal x; the special words with the
   special integers.

   cc -O2 [-DF64] -DFN=mathri_compoundnf_p0 -DP=0 random_compoundn.c mathri.o -lmpfr -lgmp
   ./a.out [N] */
#include <float.h>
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
#endif

#if P < 0
#error "compoundn has no cr"
#endif

T FN(T, long long);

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

static void bad(T x, long long n, T got, const char *why) {
  if (nbad++ < 20) printf("BAD %s: x=%a n=%lld got=%a\n", why, (double)x, n, (double)got);
}

static void check(T x, long long n) {
  T got = FN(x, n);
  ntest++;
  mpfr_set_T(mx, x, MPFR_RNDN);
  /* RN in the format: MPFR rounds correctly to PREC bits in the format's exponent range */
  mpfr_set_emin(EMIN);
  mpfr_set_emax(EMAX);
  int tern = mpfr_compound_si(mw, mx, (long)n, MPFR_RNDN);
  mpfr_subnormalize(mw, tern, MPFR_RNDN);
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  T want = mpfr_get_T(mw, MPFR_RNDN);
  if (isnan(want)) {
    if (!isnan(got)) bad(x, n, got, "nan");
    return;
  }
  if (n == 0 || x == 0 || x == -1 || isinf(x) || isnan(x)) {
    if (bits(got) != bits(want)) bad(x, n, got, "special");
    return;
  }
  mpfr_compound_si(mh, mx, (long)n, MPFR_RNDN);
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
  printf("%s: %ld pairs, %ld bad\n", NAME, ntest, nbad);
  return nbad != 0;
}
