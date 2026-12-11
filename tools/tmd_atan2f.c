/*
 * The hard-to-round cases of the binary32 atan2 (`Mathri.TMD.atan2f_tmd`), found exhaustively.
 *
 * Every pair of positive finite binary32 y and nonzero finite x is, up to a common power of two,
 * y/x = (Y/X)·2^d with integers 2^23 ≤ Y, X < 2^24 (a subnormal significand is shifted up), so
 * Y/X ∈ (1/2, 2). atan2(y, x) is atan(y/x) for x > 0 and π - atan(y/|x|) for x < 0 (odd in y).
 *
 * For every rounding boundary m of binary32 (a midpoint of two consecutive positive binary32,
 * 2^-27 - 2^-52 ≤ m < π), let β = |tan m| (x > 0 for m < π/2, x < 0 above), and for the two d with
 * β' = β·2^-d ∈ [1/2, 2), look for Y/X near β'. A pair with |atan2(y, x) - m| < T·m has
 * |Y/X - β'| < δ' with δ' ≈ T·m·(1 + β²)·2^-d (atan' = 1/(1 + z²)); the program checks that
 * δ' (doubled) stays below 2^-49 ≤ 1/(2X²) for every m, so by Legendre's theorem the fraction Y/X,
 * in lowest terms p/q with q ≤ X < 2^24, is a convergent of β'. The continued fraction of β' is
 * computed from a 100-bit rounding of β' (exact enough for every convergent of denominator below
 * 2^30), every convergent p/q with q < 2^24 that has a multiple (kp, kq) in [2^23, 2^24)^2 is
 * checked with MPFR, and those within T·m are printed with their distance.
 *
 * Below 2^-27, results come only from x > 0 and |y/x| < 2^-26.9; that range is proved apart
 * (atan z rounds as z there).
 *
 *   cc -O2 -o tmd_atan2f tools/tmd_atan2f.c -lmpfr -lgmp -lpthread
 *   ./tmd_atan2f [log2(1/T), default 80]
 *
 * Output: one line per hard ratio `p q d side log2(dist/m) RN-word`, then the summary.
 */
#include <stdint.h> /* before mpfr.h: mpfr_get_uj */
#include <mpfr.h>
#include <math.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NT 10
#define CHUNK (1u << 16)
#define MAXF 100000

typedef unsigned __int128 u128;

static int TBITS = 80;
static uint32_t w0, w1; /* words of the lower floats of the midpoints, [w0, w1] */
static uint32_t next_w;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;

typedef struct { uint64_t p, q; int d, side; double l2; uint32_t rn; } hit;
static hit found[MAXF];
static int nfound = 0;
static double worst_l2 = 0;      /* the smallest log2(dist/m) seen among checked candidates */
static double max_dprime_l2 = -1000; /* the largest log2(2δ') over every m */
static uint64_t ncand = 0;

static float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

/* check one convergent p/q of β' (side, d): its exact distance */
static void check(uint64_t p, uint64_t q, int d, int side, mpfr_t m, mpfr_t pi, mpfr_t z,
                  mpfr_t t) {
  /* some multiple (kp, kq) with both in [2^23, 2^24) */
  uint64_t mx = p > q ? p : q, mn = p < q ? p : q;
  uint64_t klo = ((1u << 23) + mn - 1) / mn, khi = ((1u << 24) - 1) / mx;
  if (klo > khi) return;
  mpfr_set_ui(z, p, MPFR_RNDN);
  mpfr_div_ui(z, z, q, MPFR_RNDN);
  mpfr_mul_2si(z, z, d, MPFR_RNDN);
  mpfr_atan(z, z, MPFR_RNDN);
  if (side < 0) mpfr_sub(z, pi, z, MPFR_RNDN);
  mpfr_sub(t, z, m, MPFR_RNDN);
  mpfr_div(t, t, m, MPFR_RNDN);
  double r = fabs(mpfr_get_d(t, MPFR_RNDN));
  double l2 = r == 0 ? -1e9 : log2(r);
  pthread_mutex_lock(&mu);
  ncand++;
  if (l2 < worst_l2) worst_l2 = l2;
  if (l2 < -TBITS) {
    if (nfound < MAXF) {
      float rf = mpfr_get_flt(z, MPFR_RNDN);
      uint32_t ru; memcpy(&ru, &rf, 4);
      found[nfound++] = (hit){p, q, d, side, l2, ru};
    }
  }
  pthread_mutex_unlock(&mu);
}

static void *run(void *arg) {
  (void)arg;
  mpfr_t m, pi, pi2, b, z, t, dp;
  mpfr_inits2(256, m, pi, pi2, b, z, t, dp, (mpfr_ptr)0);
  mpfr_const_pi(pi, MPFR_RNDN);
  mpfr_mul_2si(pi2, pi, -1, MPFR_RNDN);
  double local_max = -1000;
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t a = next_w;
    next_w = a > w1 ? a : (w1 - a + 1 < CHUNK ? w1 + 1 : a + CHUNK);
    uint32_t e = next_w;
    pthread_mutex_unlock(&mu);
    if (a > w1) break;
    for (uint32_t w = a; w < e; w++) {
      /* m = (f(w) + f(w+1))/2, exact */
      mpfr_set_flt(m, u2f(w), MPFR_RNDN);
      mpfr_set_flt(t, u2f(w + 1), MPFR_RNDN);
      mpfr_add(m, m, t, MPFR_RNDN);
      mpfr_mul_2si(m, m, -1, MPFR_RNDN);
      int side = mpfr_cmp(m, pi2) < 0 ? 1 : -1;
      mpfr_tan(b, m, MPFR_RNDN);
      mpfr_abs(b, b, MPFR_RNDN);
      /* δ'·2^d = 2·T·m·(1 + β²) (2: slack); per d, δ' = that·2^-d */
      mpfr_sqr(dp, b, MPFR_RNDU);
      mpfr_add_ui(dp, dp, 1, MPFR_RNDU);
      mpfr_mul(dp, dp, m, MPFR_RNDU);
      mpfr_mul_2si(dp, dp, 1 - TBITS, MPFR_RNDU);
      long eb = mpfr_get_exp(b); /* β = f·2^eb, f ∈ [1/2, 1) */
      for (int k = 0; k < 2; k++) {
        int d = (int)eb - k; /* β' = β·2^-d ∈ [1/2, 1) or [1, 2) */
        mpfr_mul_2si(t, b, -d, MPFR_RNDN);
        double dpl = log2(mpfr_get_d(dp, MPFR_RNDU)) - d;
        if (dpl > local_max) local_max = dpl;
        /* B = round(β'·2^100) */
        mpfr_mul_2si(t, t, 100, MPFR_RNDN);
        mpfr_rint(t, t, MPFR_RNDN);
        u128 B = 0;
        {
          mpfr_t hi; mpfr_init2(hi, 256);
          mpfr_div_2si(hi, t, 64, MPFR_RNDZ);
          mpfr_rint(hi, hi, MPFR_RNDZ);
          uint64_t h = (uint64_t)mpfr_get_uj(hi, MPFR_RNDZ); /* unsigned long: 32 bits on Windows */
          mpfr_mul_2si(hi, hi, 64, MPFR_RNDN);
          mpfr_sub(hi, t, hi, MPFR_RNDN);
          uint64_t l = (uint64_t)mpfr_get_uj(hi, MPFR_RNDZ);
          B = ((u128)h << 64) | l;
          mpfr_clear(hi);
        }
        /* continued fraction of B/2^100 */
        u128 num = B, den = (u128)1 << 100;
        uint64_t p0 = 0, q0 = 1, p1 = 1, q1 = 0; /* p_{-2}/q_{-2} = 0/1, p_{-1}/q_{-1} = 1/0 */
        while (den != 0) {
          u128 aq = num / den;
          u128 r = num - aq * den;
          if (aq >> 40) break; /* the next convergent is past 2^24 anyway */
          uint64_t ai = (uint64_t)aq;
          u128 p2 = (u128)ai * p1 + p0, q2 = (u128)ai * q1 + q0;
          if (q2 >= (1u << 24) || p2 >= (1u << 25)) break;
          check((uint64_t)p2, (uint64_t)q2, d, side, m, pi, z, t);
          p0 = p1; q0 = q1; p1 = (uint64_t)p2; q1 = (uint64_t)q2;
          num = den; den = r;
        }
      }
    }
  }
  pthread_mutex_lock(&mu);
  if (local_max > max_dprime_l2) max_dprime_l2 = local_max;
  pthread_mutex_unlock(&mu);
  mpfr_clears(m, pi, pi2, b, z, t, dp, (mpfr_ptr)0);
  return 0;
}

static int cmp(const void *a, const void *b) {
  double x = ((const hit *)a)->l2, y = ((const hit *)b)->l2;
  return x < y ? -1 : x > y;
}

int main(int argc, char **argv) {
  if (argc > 1) TBITS = atoi(argv[1]);
  w0 = 0x31ffffffu;  /* the float below 2^-27: its midpoint with 2^-27 is the first */
  w1 = 0x40490fdau;  /* the float below RN(π): its midpoint with RN(π) is below π */
  if (argc > 3) { w0 = strtoul(argv[2], 0, 16); w1 = strtoul(argv[3], 0, 16); }
  next_w = w0;
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  for (int i = 0; i < nfound; i++)
    printf("%llu %llu %d %+d %.2f 0x%08x\n", (unsigned long long)found[i].p,
           (unsigned long long)found[i].q, found[i].d, found[i].side, found[i].l2, found[i].rn);
  printf("# midpoints 0x%08x..0x%08x, T = 2^-%d: %d hard ratio(s), %llu candidates, "
         "closest 2^%.2f, max 2δ' = 2^%.2f (Legendre needs <= 2^-49)\n",
         w0, w1, TBITS, nfound, (unsigned long long)ncand, worst_l2, max_dprime_l2);
  return max_dprime_l2 <= -49 ? 0 : 3;
}
