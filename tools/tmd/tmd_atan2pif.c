/*
 * The hard-to-round cases of the binary32 atan2pi (`Mathri.TMD.atan2pif_tmd`), found exhaustively,
 * by the search of `tools/tmd/tmd_atan2f.c` on atan2pi(y, x) = atan2(y, x)/π.
 *
 * Every pair of positive finite binary32 y and nonzero finite x is, up to a common power of two,
 * y/x = (Y/X)·2^d with integers 2^23 ≤ Y, X < 2^24 (a subnormal significand is shifted up).
 * atan2pi(y, x) is atan(y/x)/π for x > 0 and 1 - atan(y/|x|)/π for x < 0 (odd in y).
 *
 * The boundaries m are the whole 25-bit grid of (0, 1): every binary32 value and every midpoint
 * between two consecutive ones, down to the subnormals (the boundaries of every rounding mode at
 * once). z/π does not round as z, so there is no tiny range proved apart; only m = 1/2 and m = 1 are
 * left out, which only |x/y| → 0 (x > 0 or x < 0 with y/|x| → 0) approaches: the program treats
 * those ratios on their own. For every m, β = tan(π·m) (x > 0, m < 1/2) or tan(π·(1 - m))
 * (x < 0, m > 1/2), and for the two d with β' = β·2^-d ∈ [1/2, 2), a pair with
 * |atan2pi(y, x) - m| < T·m has |Y/X - β'| < δ' with δ' ≈ T·m·π·(1 + β²)·2^-d; the program checks
 * that δ' (doubled) stays below 2^-49 ≤ 1/(2X²), so by Legendre's theorem Y/X is a convergent of β',
 * and every convergent p/q with q < 2^24 that has a multiple in [2^23, 2^24)^2 is checked with MPFR.
 * The exact cases y = ±x (1/4, 3/4) come out at distance 0.
 *
 *   cc -O2 -o tmd_atan2pif tools/tmd/tmd_atan2pif.c -lmpfr -lgmp -lpthread -lm
 *   ./tmd_atan2pif [log2(1/T), default 80] [w0 w1]
 *
 * Words w0..w1 (default 0x00000000..0x3f800000) give the value f(w) (w ≥ 1) and the midpoint of
 * f(w), f(w + 1) (w < 0x3f800000). Output: one line per hard ratio `p q d side log2(dist/m) w kind`
 * (kind 0: midpoint above f(w), 1: the value f(w)), then the summary. Splitting [w0, w1] into jobs
 * gives the same union.
 */
#include <stdint.h> /* before mpfr.h: mpfr_get_uj */
#include <mpfr.h>
#include <math.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#define MAXT 256
#define CHUNK (1u << 16)
#define MAXF 100000
#define PREC 160 /* bits: β' to 100 bits, distances to 2^-80 */

typedef unsigned __int128 u128;

static int TBITS = 80;
static uint32_t w0, w1; /* words of the lower floats of the midpoints (or of the values), [w0, w1] */
static uint32_t next_w;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;

typedef struct { uint64_t p, q; int d, side; double l2; uint32_t w; int kind; } hit;
static hit found[MAXF];
static int nfound = 0;
static double worst_l2 = 0;      /* the smallest log2(dist/m) seen among checked candidates */
static double max_dprime_l2 = -1000; /* the largest log2(2δ') over every m */
static uint64_t ncand = 0, nfilt = 0; /* MPFR-checked candidates, filtered ones */
static time_t t_start, t_last; /* progress to stderr every 30 s */

static float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

/* check one convergent p/q of β' (side, d): its exact distance */
static void check(uint64_t p, uint64_t q, int d, int side, mpfr_t m, mpfr_t pi, mpfr_t z,
                  mpfr_t t, uint32_t w, int kind, u128 B, double F) {
  /* some multiple (kp, kq) with both in [2^23, 2^24) */
  uint64_t mx = p > q ? p : q, mn = p < q ? p : q;
  /* the convergent 0/1 has no such multiple; klo = 0 there (as AArch64's division by zero gives)
     keeps the counts of the recorded runs, and x86 would trap */
  uint64_t klo = mn ? ((1u << 23) + mn - 1) / mn : 0, khi = ((1u << 24) - 1) / mx;
  if (klo > khi) return;
  /* the filter: |p/q - B/2^100|, times F = 2^d/((1 + β²)·π·m), estimates the relative distance
     (to first order, with B within 2^-100 of β'); only those below 2^-(T - 8) go to MPFR */
  {
    u128 a = (u128)p << 100, b = (u128)q * B;
    u128 e = a > b ? a - b : b - a;
    double est = ldexp((double)e / (double)q, -100) * F;
    if (est > ldexp(1.0, 8 - TBITS)) {
      pthread_mutex_lock(&mu); nfilt++; pthread_mutex_unlock(&mu);
      return;
    }
  }
  mpfr_set_ui(z, p, MPFR_RNDN);
  mpfr_div_ui(z, z, q, MPFR_RNDN);
  mpfr_mul_2si(z, z, d, MPFR_RNDN);
  mpfr_atan(z, z, MPFR_RNDN);
  mpfr_div(z, z, pi, MPFR_RNDN);
  if (side < 0) mpfr_ui_sub(z, 1, z, MPFR_RNDN);
  mpfr_sub(t, z, m, MPFR_RNDN);
  mpfr_div(t, t, m, MPFR_RNDN);
  double r = fabs(mpfr_get_d(t, MPFR_RNDN));
  double l2 = r == 0 ? -1e9 : log2(r);
  pthread_mutex_lock(&mu);
  ncand++;
  if (l2 < worst_l2) worst_l2 = l2;
  if (l2 < -TBITS) {
    if (nfound < MAXF) {
      found[nfound++] = (hit){p, q, d, side, l2, w, kind};
    }
  }
  pthread_mutex_unlock(&mu);
}

static void *run(void *arg) {
  (void)arg;
  mpfr_t m, pi, b, z, t, dp;
  mpfr_inits2(PREC, m, pi, b, z, t, dp, (mpfr_ptr)0);
  mpfr_const_pi(pi, MPFR_RNDN);
  double local_max = -1000;
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t a = next_w;
    next_w = a > w1 ? a : (w1 - a + 1 < CHUNK ? w1 + 1 : a + CHUNK);
    uint32_t e = next_w;
    time_t now = time(0);
    if (now - t_last >= 30) {
      t_last = now;
      fprintf(stderr, "progress %.2f%% (0x%08x), %lds, %d hard, %llu candidates\n",
              100.0 * (double)(a - w0) / ((double)w1 - w0 + 1), a, (long)(now - t_start), nfound,
              (unsigned long long)ncand);
    }
    pthread_mutex_unlock(&mu);
    if (a > w1) break;
    for (uint32_t w = a; w < e; w++) {
      for (int kind = 0; kind < 2; kind++) {
        if (kind == 0 && w >= 0x3f800000u) continue;          /* no midpoint above 1 */
        if (kind == 1 && (w == 0 || w == 0x3f000000u || w >= 0x3f800000u)) continue; /* 0, 1/2, 1 */
        /* m = f(w) or (f(w) + f(w+1))/2, exact */
        mpfr_set_flt(m, u2f(w), MPFR_RNDN);
        if (kind == 0) {
          mpfr_set_flt(t, u2f(w + 1), MPFR_RNDN);
          mpfr_add(m, m, t, MPFR_RNDN);
          mpfr_mul_2si(m, m, -1, MPFR_RNDN);
        }
        int side = mpfr_cmp_d(m, 0.5) < 0 ? 1 : -1;
        /* β = tan(π·m) or tan(π·(1 - m)) */
        if (side > 0) mpfr_set(b, m, MPFR_RNDN); else mpfr_ui_sub(b, 1, m, MPFR_RNDN);
        mpfr_mul(b, b, pi, MPFR_RNDN);
        mpfr_tan(b, b, MPFR_RNDN);
        /* δ'·2^d = 2·T·m·π·(1 + β²) (2: slack); per d, δ' = that·2^-d */
        mpfr_sqr(dp, b, MPFR_RNDU);
        mpfr_add_ui(dp, dp, 1, MPFR_RNDU);
        mpfr_mul(dp, dp, m, MPFR_RNDU);
        mpfr_mul_ui(dp, dp, 4, MPFR_RNDU); /* π < 4 */
        mpfr_mul_2si(dp, dp, 1 - TBITS, MPFR_RNDU);
        /* F·2^-d = 1/((1 + β²)·π·m), for the filter */
        mpfr_sqr(z, b, MPFR_RNDN);
        mpfr_add_ui(z, z, 1, MPFR_RNDN);
        mpfr_mul(z, z, pi, MPFR_RNDN);
        mpfr_mul(z, z, m, MPFR_RNDN);
        mpfr_ui_div(z, 1, z, MPFR_RNDN);
        long eb = mpfr_get_exp(b); /* β = f·2^eb, f ∈ [1/2, 1) */
        double Fb; /* 2^eb/((1 + β²)·π·m); F = Fb·2^-k (z is scratch for check from here on) */
        { mpfr_t g; mpfr_init2(g, 64); mpfr_mul_2si(g, z, eb, MPFR_RNDN); Fb = mpfr_get_d(g, MPFR_RNDN); mpfr_clear(g); }
        for (int k = 0; k < 2; k++) {
          int d = (int)eb - k; /* β' = β·2^-d ∈ [1/2, 1) or [1, 2) */
          double F = ldexp(Fb, -k);
          mpfr_mul_2si(t, b, -d, MPFR_RNDN);
          double dpl = log2(mpfr_get_d_2exp(&(long){0}, dp, MPFR_RNDU)) + (double)mpfr_get_exp(dp) - d;
          if (dpl > local_max) local_max = dpl;
          /* B = round(β'·2^100) */
          mpfr_mul_2si(t, t, 100, MPFR_RNDN);
          mpfr_rint(t, t, MPFR_RNDN);
          u128 B = 0;
          {
            mpfr_t hi; mpfr_init2(hi, 256);
            mpfr_div_2si(hi, t, 64, MPFR_RNDZ);
            mpfr_rint(hi, hi, MPFR_RNDZ);
            uint64_t h = (uint64_t)mpfr_get_uj(hi, MPFR_RNDZ);
            mpfr_mul_2si(hi, hi, 64, MPFR_RNDN);
            mpfr_sub(hi, t, hi, MPFR_RNDN);
            uint64_t l = (uint64_t)mpfr_get_uj(hi, MPFR_RNDZ);
            B = ((u128)h << 64) | l;
            mpfr_clear(hi);
          }
          /* continued fraction of B/2^100 */
          u128 num = B, den = (u128)1 << 100;
          uint64_t p0 = 0, q0 = 1, p1 = 1, q1 = 0;
          while (den != 0) {
            u128 aq = num / den;
            u128 r = num - aq * den;
            if (aq >> 40) break;
            uint64_t ai = (uint64_t)aq;
            u128 p2 = (u128)ai * p1 + p0, q2 = (u128)ai * q1 + q0;
            if (q2 >= (1u << 24) || p2 >= (1u << 25)) break;
            check((uint64_t)p2, (uint64_t)q2, d, side, m, pi, z, t, w, kind, B, F);
            p0 = p1; q0 = q1; p1 = (uint64_t)p2; q1 = (uint64_t)q2;
            num = den; den = r;
          }
        }
      }
    }
  }
  pthread_mutex_lock(&mu);
  if (local_max > max_dprime_l2) max_dprime_l2 = local_max;
  pthread_mutex_unlock(&mu);
  mpfr_clears(m, pi, b, z, t, dp, (mpfr_ptr)0);
  return 0;
}

static int cmp(const void *a, const void *b) {
  double x = ((const hit *)a)->l2, y = ((const hit *)b)->l2;
  return x < y ? -1 : x > y;
}

int main(int argc, char **argv) {
  if (argc > 1) TBITS = atoi(argv[1]);
  w0 = 0; w1 = 0x3f800000u;
  if (argc > 3) { w0 = strtoul(argv[2], 0, 16); w1 = strtoul(argv[3], 0, 16); }
  next_w = w0;
  t_start = t_last = time(0);
  int nt = getenv("TMD_THREADS") ? atoi(getenv("TMD_THREADS")) : (int)sysconf(_SC_NPROCESSORS_ONLN);
  if (nt < 1) nt = 1;
  if (nt > MAXT) nt = MAXT;
  pthread_t th[MAXT];
  for (int i = 0; i < nt; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < nt; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  for (int i = 0; i < nfound; i++)
    printf("%llu %llu %d %+d %.2f 0x%08x %d\n", (unsigned long long)found[i].p,
           (unsigned long long)found[i].q, found[i].d, found[i].side, found[i].l2, found[i].w, found[i].kind);
  printf("# 0x%08x..0x%08x, T = 2^-%d: %d hard ratio(s), %llu candidates, "
         "closest 2^%.2f, max 2δ' = 2^%.2f (Legendre needs <= 2^-49); %llu filtered out\n",
         w0, w1, TBITS, nfound, (unsigned long long)ncand, worst_l2, max_dprime_l2,
         (unsigned long long)nfilt);
  return max_dprime_l2 <= -49 ? 0 : 3;
}
