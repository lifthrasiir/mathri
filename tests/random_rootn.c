/* rootn (FN(x, n), n an int64_t), binary32 or binary64 (-DF64), against MPFR's mpfr_rootn_si on
   random and aimed pairs.

   P < 0 (cr): bit for bit against RN(x^(1/n)).
   With -DMATHRI_TEST_IN (an interval version, mathri_f32_in FN(float, int64_t) or with -DF64
   mathri_f64_in FN(double, int64_t)):
   lo = RD(x^(1/n)) and hi = RU(x^(1/n)) bit for bit (Mathri.Rootn.RootnSpec32In, 64In), the special
   values at both ends, any NaN for a NaN.
   With -DMATHRI_TEST_DIR (P < 0, a function correctly rounded in every mode; build with
   -frounding-math): also in RD, RU and RZ, bit for bit against x^(1/n) rounded in that mode by
   MPFR, and overflow raised exactly where that rounding with an unbounded exponent passes the
   largest finite value (only n = -1 and |x| <= 2^-128: MathriEmit.dirOverflow).
   P >= 0 (pN): within 2^P ulp of x^(1/n), or +-inf where a value within 2^P ulp of x^(1/n) is
   beyond the largest finite value (Mathri.Rootn.RootnSpec32, RootnSpec64).
   Both: n = 0, zeros, infinities, NaN and x < 0 with n even bit for bit against mpfr_rootn_si (C's
   Annex F, F.10.4.8; n = 0 gives a NaN), any NaN for a NaN.

   The pairs: random words with small n, with n of 32 and of 64 random bits; x near +-1 with large n;
   x = m^n for midpoints m (the hardest cases of rootnf_tmd's kind, and the closest pair
   tools/tmd_rootnf.c found), and for representable m (exact roots); n = -1 and n = 1 over the whole
   range (1/x overflows for the least subnormals), and n = -1 on the words around 2^-128;
   subnormal x; the special words with the special integers.

   cc -O2 [-DF64] -DFN=mathri_rootnf_p0 -DP=0 random_rootn.c mathri.o -lmpfr -lgmp; ./a.out [N] */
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
#define NAME "rootn"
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
#define NAME "rootnf"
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

/* rootn(x, n) for any 64-bit n. mpfr_rootn_si takes a long, which is 32 bits on Windows (LLP64),
   and MPFR 4.2.2 returns an exact 1 for any finite x != 0 and n <= -2^33 (2^(-2^-33) = 1 rounded
   down, ternary 0): beyond |n| = 2^31, the special inputs go to mpfr_rootn_si with an n of the same
   sign and parity, and the others as exp2(log2|x|/n) in Ziv's loop (|x|^(1/n) is then within 2^-21
   of 1, never exact but for x = 1). */
static int rootn(mpfr_ptr r, mpfr_srcptr x, long long n, mpfr_rnd_t m) {
  if (n >= -0x80000000LL && n <= 0x7fffffffLL) return mpfr_rootn_si(r, x, (long)n, m);
  long nl = n > 0 ? LONG_MAX - (n % 2 == 0) : LONG_MIN + (n % 2 != 0);
  if (!mpfr_number_p(x) || mpfr_zero_p(x) || (mpfr_sgn(x) < 0 && n % 2 == 0))
    return mpfr_rootn_si(r, x, nl, m);
  int neg = mpfr_sgn(x) < 0;
  if (mpfr_cmpabs_ui(x, 1) == 0) return mpfr_set_si(r, neg ? -1 : 1, m);
  mpfr_rnd_t ma = !neg ? m : m == MPFR_RNDU ? MPFR_RNDD : m == MPFR_RNDD ? MPFR_RNDU : m;
  mpfr_exp_t emin = mpfr_get_emin(), emax = mpfr_get_emax();
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  mpfr_t t, nn;
  mpfr_init2(nn, 64);
  mpfr_set_sj(nn, (intmax_t)n, MPFR_RNDN);
  mpfr_prec_t pr = mpfr_get_prec(r);
  for (mpfr_prec_t p = pr + 64;; p *= 2) {
    mpfr_init2(t, p);
    mpfr_abs(t, x, MPFR_RNDN);
    mpfr_log2(t, t, MPFR_RNDN);
    mpfr_div(t, t, nn, MPFR_RNDN);
    mpfr_exp2(t, t, MPFR_RNDN);
    if (mpfr_can_round(t, p - 8, MPFR_RNDN, MPFR_RNDZ, pr + (ma == MPFR_RNDN))) break;
    mpfr_clear(t);
  }
  mpfr_set_emin(emin);
  mpfr_set_emax(emax);
  int tern = mpfr_set(r, t, ma);
  mpfr_clear(t);
  mpfr_clear(nn);
  if (neg) {
    mpfr_neg(r, r, MPFR_RNDN);
    tern = -tern;
  }
  return tern;
}

/* x^(1/n) rounded in the mode m to the format (PREC bits in its exponent range) */
static __attribute__((unused)) T rnd_T(long long n, mpfr_rnd_t m) {
  mpfr_set_emin(EMIN);
  mpfr_set_emax(EMAX);
  int tern = rootn(mw, mx, n, m);
  mpfr_subnormalize(mw, tern, m);
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  return mpfr_get_T(mw, m);
}

#ifdef MATHRI_TEST_DIR
static const int dmodes[3] = {FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const mpfr_rnd_t drnd[3] = {MPFR_RNDD, MPFR_RNDU, MPFR_RNDZ};
static const char *dname[3] = {"RD", "RU", "RZ"};

/* FN in the directed mode k, against MPFR's x^(1/n) rounded in that mode; the overflow flag where
   that rounding with an unbounded exponent passes the largest finite value */
static void check_dir(T x, long long n) {
  for (int k = 0; k < 3; k++) {
    fesetround(dmodes[k]);
    feclearexcept(FE_ALL_EXCEPT);
    T got = FN(x, n);
    int ovf = fetestexcept(FE_OVERFLOW) != 0;
    fesetround(FE_TONEAREST);
    T want = rnd_T(n, drnd[k]);
    if (isnan(want) ? !isnan(got) : bits(got) != bits(want)) bad(x, n, got, dname[k]);
    if (isnan(want) || isinf(x) || x == 0) continue;
    rootn(mw, mx, n, drnd[k]); /* PREC bits, MPFR's whole exponent range */
    if (ovf != (mpfr_cmp_d(mw, (double)MAXF) > 0 || mpfr_cmp_d(mw, -(double)MAXF) < 0))
      bad(x, n, got, ovf ? "spurious overflow" : "no overflow");
  }
}
#endif

#ifdef MATHRI_TEST_IN
/* both ends against RD and RU of x^(1/n): lo == hi exactly when it is in the format */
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
  /* RN in the format: MPFR rounds correctly to PREC bits in the format's exponent range */
  mpfr_set_emin(EMIN);
  mpfr_set_emax(EMAX);
  int tern = rootn(mw, mx, n, MPFR_RNDN);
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
#else
  if (x == 0 || isinf(x)) {
    if (bits(got) != bits(want)) bad(x, n, got, "special");
    return;
  }
  rootn(mh, mx, n, MPFR_RNDN);
  /* ulp(h) = 2^max(E - PREC + 1, -SUBS), 2^E <= |h| < 2^(E+1) */
  long E = mpfr_get_exp(mh) - 1;
  long ue = E - (PREC - 1) < -SUBS ? -SUBS : E - (PREC - 1);
  mpfr_set_ui_2exp(mu, 1, ue + P, MPFR_RNDN); /* 2^P ulp(h) */
  if (isinf(got)) {
    /* max < |h| + 2^P ulp(h), the sign of h */
    mpfr_abs(mt, mh, MPFR_RNDN);
    mpfr_add(mt, mt, mu, MPFR_RNDN);
    if ((got < 0) != (mpfr_sgn(mh) < 0) || mpfr_cmp_d(mt, (double)MAXF) <= 0) bad(x, n, got, "inf");
    return;
  }
  mpfr_set_T(mt, got, MPFR_RNDN);
  mpfr_sub(mt, mt, mh, MPFR_RNDN);
  mpfr_abs(mt, mt, MPFR_RNDN);
  if (isnan(got) || mpfr_cmp(mt, mu) > 0) bad(x, n, got, "ulp");
#endif
}
#endif

/* A random finite nonzero word. */
static T rfin(void) {
  for (;;) {
    T x = of_bits((U)rnd64());
    if (isfinite(x) && x != 0) return x;
  }
}

/* x = m^n rounded, for the binary64 m (any sign of n); 0 when out of range */
static T pow_of(mpfr_srcptr m, long long n) {
  mpfr_set_emin(EMIN);
  mpfr_set_emax(EMAX);
  int tern = mpfr_pow_sj(mw, m, (intmax_t)n, MPFR_RNDN);
  mpfr_subnormalize(mw, tern, MPFR_RNDN);
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  return mpfr_get_T(mw, MPFR_RNDN);
}

int main(int argc, char **argv) {
  long N = argc > 1 ? atol(argv[1]) : 1000000;
  mpfr_inits2(160, mx, mh, mt, mu, (mpfr_ptr)0);
  mpfr_init2(mw, PREC);
  mpfr_t mm;
  mpfr_init2(mm, PREC + 1);
  for (long i = 0; i < N; i++) {
    uint64_t r = rnd64();
    T x = of_bits((U)rnd64());
    check(x, (long long)(r % 41) - 20);
    check(x, (long long)(int32_t)(uint32_t)r);
    check(x, (long long)rnd64());
  }
  /* x near +-1: 1 + k ulp, large n */
  for (long i = 0; i < N; i++) {
    int k = (int)(rnd64() % 64) - 32;
    T x = of_bits(bits((T)1) + (U)(int64_t)k);
    if (rnd64() & 1) x = -x;
    long long n = (long long)(rnd64() >> (rnd64() % 64));
    if (n == 0) n = 3;
    if (rnd64() & 1) n = -n;
    check(x, n);
  }
  /* x = m^n rounded for a midpoint m (PREC + 1 bits, odd last bit) and for a representable m */
  for (long i = 0; i < N; i++) {
    long long n = (long long)(rnd64() % 200) + 2;
    if (rnd64() & 3) n = (long long)(rnd64() >> (rnd64() % 64 + 1)) + 2;
    if (rnd64() & 1) n = -n;
    double t = (-SUBS + 1 + (SUBS + EMAX - 2) * unif()) / (double)n; /* log2 m, m^n in range */
    mpfr_set_d(mm, ldexp(1.0 + unif(), (int)floor(t)), MPFR_RNDN);
    mpfr_set_d(mt, t - floor(t), MPFR_RNDN);
    mpfr_ui_pow(mt, 2, mt, MPFR_RNDN);
    mpfr_mul_2si(mt, mt, (long)floor(t), MPFR_RNDN);
    mpfr_set(mm, mt, MPFR_RNDN);
    mpfr_nextabove(mm); /* PREC + 1 bits: either a midpoint or a representable value */
    T x = pow_of(mm, n);
    if (x != 0 && isfinite(x)) {
      check(x, n);
      check(of_bits(bits(x) + 1), n);
      check(of_bits(bits(x) - 1), n);
      if (n % 2) check(-x, n);
    }
  }
#ifndef F64
  check(0x1.737448p+62f, -1454496471);   /* closest to a midpoint (rootnf_tmd) */
  check(0x1.ae6b22p-52f, 595995026);     /* closest to a binary32 (rootnf_in_tmd) */
#endif
  /* n = -1 around 2^-(EMAX): 1/|x| reaches 2^EMAX (overflow in every mode) exactly up to there */
  for (int k = -64; k <= 64; k++) {
    T x = of_bits(bits((T)ldexp(1.0, -EMAX)) + (U)(int64_t)k);
    check(x, -1);
    check(-x, -1);
  }
  /* n = +-1 and +-2 over the whole range, x = 2^k */
  for (long i = 0; i < N; i++) {
    T x = rfin();
    check(x, 1);
    check(x, -1);
    check(fabs(x), 2);
    check(fabs(x), -2);
    int k = (int)(rnd64() % (SUBS + EMAX)) - SUBS;
    check((T)ldexp(1.0, k), (long long)(rnd64() % 9) - 4);
  }
  /* subnormal x */
  for (long i = 0; i < N; i++) {
    U mant = (U)rnd64() & (((U)1 << (PREC - 1)) - 1);
    T x = of_bits(mant | ((U)(rnd64() & 1) << (sizeof(U) * 8 - 1)));
    check(x, (long long)(rnd64() % 21) - 10);
  }
  /* special words and integers */
  const T sw[] = {0, -(T)0, INFINITY, -INFINITY, NAN, -NAN, 1, -1, of_bits(1), -of_bits(1), MAXF, -MAXF,
                  2, -2, 0.5, -0.5, 8, -8, 27, -27};
  static const long long sn[] = {0, 1, -1, 2, -2, 3, -3, 127, 128, -149, -150, 0x1000001,
                                 0x20000000000001, 0x7fffffffffffffff, -0x7fffffffffffffff - 1};
  for (unsigned i = 0; i < sizeof sw / sizeof *sw; i++)
    for (unsigned j = 0; j < sizeof sn / sizeof *sn; j++) check(sw[i], sn[j]);
  printf("%s: %ld pairs, %ld bad\n", NAME, ntest, nbad);
  return nbad != 0;
}
