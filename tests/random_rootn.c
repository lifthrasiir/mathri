/* The pairs and the special results of rootn, of an int64_t n, binary64 or with -DF32 binary32: on n = 0,
 * zeros, infinities, NaN and x < 0 with n even, those of MPFR's mpfr_rootn_si (C's Annex F, F.10.4.8; n = 0
 * gives a NaN). An infinity is also right where a value within 2^p ulp of x^(1/n) is beyond the largest
 * finite one. cr raises overflow in the directed modes only for n = -1 and |x| <= 2^-128 (2^-1024).
 *
 * The pairs: random words with small n, with n of 32 and of 64 random bits; x near +-1 with large n;
 * x = m^n for midpoints m (the hardest cases of rootnf_tmd's kind, and the closest pair
 * tools/tmd/tmd_rootnf.c found), and for representable m (exact roots); n = -1 and n = 1 over the whole
 * range (1/x overflows for the least subnormals), and n = -1 on the words around 2^-128;
 * subnormal x; the special words with the special integers.
 *
 * Every program of the function runs on every pair, in each mode it is tested in, against one
 * computation of the reference: tests/onepass_run.h, which also says what a result must be.
 *
 * Usage: random_rootn N THREADS
 * Build: tools/checklib.py (onepass).
 */
#define INTARG
#define INF_OK
#define OVERFLOW_FLAG
#include "onepass.h"

/* The pairs come from one thread. */
static uint64_t st = 12345;
static uint64_t rnd64(void) { return next(&st); }
static double unif(void) { return unif_in(&st, 0, 1); }
static void check(T x, int64_t y);

/* A random finite nonzero word. */
static T rfin(void) {
  for (;;) {
    T x = of_bits((U)rnd64());
    if (isfinite(x) && x != 0) return x;
  }
}

static mpfr_t mw; /* PREC bits */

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

static int reference(mpfr_t s, mpfr_t x, mpfr_t y, const arg_t *a, mpfr_rnd_t r) {
  (void)y;
  return rootn(s, x, a->y, r);
}

static int special(const arg_t *a, U *w) {
  (void)w;
  return a->x == 0 || isinf(a->x) ? S_RN : S_NONE;
}

static int overflow_free(const arg_t *a) { return a->x == 0 || isinf(a->x); }

static void pairs(long N, const char *file) {
  (void)file;
  mpfr_t mt, mm;
  mpfr_init2(mt, 160);
  mpfr_init2(mm, PREC + 1);
  mpfr_init2(mw, PREC);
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
#ifdef F32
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
  mpfr_clears(mt, mm, mw, (mpfr_ptr)0);
}

#include "onepass_run.h"
