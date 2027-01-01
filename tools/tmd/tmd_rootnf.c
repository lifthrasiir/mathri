/* The hard cases of rootnf: x^(1/n) for binary32 x > 0 and integers n != 0.

   v = x^(1/n) lies within d·v of a binary32 midpoint m (an odd multiple of half an ulp, 2^-150 and
   the overflow midpoint 0x1.ffffffp127 included) only if x = v^n lies within about |n|·d of m^n.
   So the tool runs over the midpoints m instead of the inputs: for each m and each sign s, it takes
   n = 1, 2, ... while m^(s·n) stays in [2^-150, 2^128] (a range a little wider than that of the
   positive binary32 x), and computes the relative distance of m^(s·n) to the nearest positive
   binary32. m^(s·n) moves away from 1 as n grows, so the first n out of range ends the run, and
   every pair (x, n) whose v is near a midpoint is met. The largest |n| met is below 2^32; for
   |n| >= 2^32, v lies in (1 - 2^-25, 1 + 2^-24) and rounds to 1 from far.

   The power runs in double-double, multiplying (or dividing) by m at each step, about 2^-104 of
   error per step, and starts again from MPFR (160 bits) every 2^16 steps: the filter is off by less
   than 2^-86 relatively. Every pair whose x-distance is within |n|·2^-(F-1) (F = 80 by default) is
   checked with MPFR at 256 bits: v = x^(1/n) against its nearest midpoint. The tool reports the
   pairs within 2^-T (T = 100 by default, an exact midpoint included) and the least v-distance.
   No m^n is a binary32 (m has an odd significand above 2^24: M^n is odd and too long for n >= 2,
   and m^n is not dyadic for n <= -1), so no v is an exact midpoint; the tool checks it anyway.

   With `in` first (./tmd_rootnf in [T] [THREADS] [F]) it decides the strict axiom of the interval
   version (`mathri_rootnf_in`) instead: the same run over the binary32 numbers y (the integer
   multiples of the ulp, the subnormal ones included) in place of the midpoints, and the distance
   of v to the nearest binary32. Many y^n are binary32 numbers x (v = y exactly): the filter meets
   them at distance 0, and MPFR confirms each (`mpfr_rootn_si` exact); they are counted, not
   reported. Left out: n = 1 (v = x, a binary32) and y = 1 (v = 1 only for x = 1; for x != 1,
   |log2 v| >= 2^-24/|n|, so |v - 1| > 2^-57·v for |n| < 2^32).

   cc -O2 -o tmd_rootnf tools/tmd/tmd_rootnf.c -lmpfr -lgmp -lpthread
   ./tmd_rootnf [in] [T] [THREADS] [F]
*/
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

static int T = 100, NT = 10, F = 80, IN = 0;
#define BLOCK (1L << 16)   /* midpoints per job far from 1 */
#define NCHUNK (1L << 22)  /* steps per job near 1 */
#define SYNC (1L << 16)    /* steps between restarts from MPFR */
#define NINF (1L << 40)
static double FILT;        /* 2^-(F-1) */
static double maxdev;      /* the largest |log2 d_filter - log2 d_exact| among the checked pairs */

typedef struct {
  int E, s;       /* the binade of m, the sign of n */
  long K0, K1;    /* m = (2K+1)·2^(q-1), K0 <= K <= K1 */
  long n0, n1;    /* n0 <= n <= n1 */
} job_t;

static job_t *jobs;
static long njobs, cap;
static atomic_long next, done_pairs, done_jobs;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static double best = 1e9; /* log2 of the least relative v-distance */
static double bestm, bestx;
static long bestn, npairs, nflag, nclose, nmaxseen, nexact;

static int ulpexp(int E) { return E >= -126 ? E - 23 : -149; }
static double midpoint(int E, long K) {
  return IN ? ldexp((double)K, ulpexp(E)) : ldexp(2.0 * (double)K + 1, ulpexp(E) - 1);
}

static void push(job_t j) {
  if (njobs == cap) cap = cap ? 2 * cap : 1 << 16, jobs = realloc(jobs, sizeof *jobs * (size_t)cap);
  jobs[njobs++] = j;
}

/* m^n at 160 bits as h + l */
static void resync(mpfr_t v, mpfr_t t, double m, long n, double *h, double *l) {
  mpfr_set_d(t, m, MPFR_RNDN);
  mpfr_pow_si(v, t, n, MPFR_RNDN);
  *h = mpfr_get_d(v, MPFR_RNDN);
  mpfr_sub_d(v, v, *h, MPFR_RNDN);
  *l = mpfr_get_d(v, MPFR_RNDN);
}

/* the relative distance from x^(1/n) to the nearest binary32 midpoint, at 256 bits (log2) */
static double exact_dist(double x, long n, int *exact) {
  mpfr_t v, t, r;
  mpfr_inits2(256, v, t, r, (mpfr_ptr)0);
  mpfr_set_d(t, x, MPFR_RNDN);
  int tern = mpfr_rootn_si(v, t, n, MPFR_RNDN);
  long e = mpfr_get_exp(v) - 1;
  long q = e >= -126 ? e - 23 : -149;
  mpfr_mul_2si(r, v, -q, MPFR_RNDN); /* v / ulp */
  if (!IN) mpfr_sub_d(r, r, 0.5, MPFR_RNDN);
  *exact = 0;
  if (IN && tern == 0 && mpfr_integer_p(r)) *exact = 1; /* v is that binary32 */
  mpfr_rint(t, r, MPFR_RNDN);
  mpfr_sub(r, r, t, MPFR_RNDN);
  mpfr_abs(r, r, MPFR_RNDN);
  mpfr_mul_2si(r, r, q, MPFR_RNDN);
  mpfr_div(r, r, v, MPFR_RNDN);
  double d;
  if (mpfr_zero_p(r)) d = -1e9;
  else {
    long ee;
    double mm = mpfr_get_d_2exp(&ee, r, MPFR_RNDN);
    d = log2(mm) + (double)ee;
  }
  mpfr_clears(v, t, r, (mpfr_ptr)0);
  return d;
}

static void *run(void *arg) {
  (void)arg;
  mpfr_t v, t;
  mpfr_inits2(160, v, t, (mpfr_ptr)0);
  long lpairs = 0, lnmax = 0;
  for (;;) {
    long j = atomic_fetch_add(&next, 1);
    if (j >= njobs) break;
    job_t J = jobs[j];
    long jp = 0;
    for (long K = J.K0; K <= J.K1; K++) {
      const double m = midpoint(J.E, K);
      if (IN && m == 1.0) continue; /* v = 1 only for x = 1 */
      double h = 0, l = 0;
      for (long n = J.n0; n <= J.n1; n++) {
        if (IN && J.s > 0 && n == 1) {
          /* v = x: skip the pair, but keep the power */
          resync(v, t, m, 1, &h, &l);
          double p = h * m, e2 = fma(h, m, -p);
          h = p, l = e2;
          continue;
        }
        if ((n - J.n0) % SYNC == 0) resync(v, t, m, J.s * n, &h, &l);
        if (h < 0x1p-150 || h >= 0x1p128) break; /* out of range: stays out */
        jp++;
        if (n > lnmax) lnmax = n;
        /* the nearest positive binary32 to h + l */
        int ex = ilogb(h);
        int q = ex >= -126 ? ex - 23 : -149;
        double a = ldexp(h, -q), r = nearbyint(a);
        if (r == 0) r = 1;
        if (ex == 127 && r == 0x1p24) r = 0x1p24 - 1;
        double dx = fabs((a - r) + ldexp(l, -q)) / a; /* relative x-distance */
        double dv = dx / (double)n;                   /* about the v-distance */
        if (dx < (double)n * FILT) {
          double x = ldexp(r, q);
          int ex1;
          double de = exact_dist(x, J.s * n, &ex1);
          pthread_mutex_lock(&mu);
          nflag++;
          if (ex1) {
            nexact++;
            pthread_mutex_unlock(&mu);
            goto step;
          }
          double dev = fabs(log2(dv) - de);
          if (dev > maxdev) maxdev = dev;
          if (de < best) best = de, bestm = m, bestx = x, bestn = J.s * n;
          if (de < -T) {
            nclose++;
            printf("%a,%ld # 2^%.2f\n", x, J.s * n, de);
            fflush(stdout);
          }
          pthread_mutex_unlock(&mu);
        } else if (log2(dv) < best) {
          pthread_mutex_lock(&mu);
          double dl = log2(dv);
          if (dl < best) best = dl, bestm = m, bestx = ldexp(r, q), bestn = J.s * n;
          pthread_mutex_unlock(&mu);
        }
      step:;
        /* the next power: times m for s > 0, over m for s < 0, in double-double */
        double s, tt;
        if (J.s > 0) {
          double p = h * m, e = fma(h, m, -p), qq = fma(l, m, e);
          s = p + qq;
          tt = qq - (s - p);
        } else {
          double q1 = h / m, rr = fma(-q1, m, h), q2 = (rr + l) / m;
          s = q1 + q2;
          tt = q2 - (s - q1);
        }
        h = s, l = tt;
      }
    }
    lpairs += jp;
    atomic_fetch_add(&done_pairs, jp);
    atomic_fetch_add(&done_jobs, 1);
  }
  pthread_mutex_lock(&mu);
  npairs += lpairs;
  if (lnmax > nmaxseen) nmaxseen = lnmax;
  pthread_mutex_unlock(&mu);
  mpfr_clears(v, t, (mpfr_ptr)0);
  mpfr_free_cache();
  return 0;
}

/* an upper estimate of the last n with m^(s·n) in [2^-150, 2^128] */
static long nmax_est(double m, int s) {
  double L = s * log2(m);
  if (L == 0) return NINF;
  double lim = L > 0 ? 128 : 150;
  return (long)(lim / fabs(L) * 1.001) + 16;
}

static volatile int finished;
static void *progress(void *arg) {
  time_t t0 = *(time_t *)arg;
  while (!finished) {
    for (int i = 0; i < 30 && !finished; i++) sleep(1);
    if (finished) break;
    pthread_mutex_lock(&mu);
    printf("# progress: %ld/%ld jobs, %.3e pairs, %ld checked with MPFR, closest 2^%.2f, %lds\n",
           atomic_load(&done_jobs), njobs, (double)atomic_load(&done_pairs), nflag, best,
           (long)(time(0) - t0));
    fflush(stdout);
    pthread_mutex_unlock(&mu);
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc > 1 && !strcmp(argv[1], "in")) IN = 1, argv++, argc--;
  if (argc > 1) T = atoi(argv[1]);
  if (argc > 2) NT = atoi(argv[2]);
  if (argc > 3) F = atoi(argv[3]);
  FILT = ldexp(1, -(F - 1));
  /* jobs: every binade E of the midpoints, both signs; long runs (near 1) split in n. The longest
     runs (next to 1) come first, so that they do not finish last. */
  for (int pass = 0; pass < 2; pass++)
    for (int E = -150; E <= 127; E++) {
      int q = ulpexp(E);
      if (IN && E == -150) continue; /* no binary32 below 2^-149 */
      long K0 = E == -150 ? 0 : 1L << (E - q), K1 = E == -150 ? 0 : (1L << (E - q + 1)) - 1;
      for (int s = -1; s <= 1; s += 2)
        for (long b = K0; b <= K1; b += BLOCK) {
          long b1 = b + BLOCK - 1 < K1 ? b + BLOCK - 1 : K1;
          long e0 = nmax_est(midpoint(E, b), s), e1 = nmax_est(midpoint(E, b1), s);
          int big = (e0 > e1 ? e0 : e1) > NCHUNK;
          if (big != (pass == 0)) continue;
          if (!big) {
            push((job_t){E, s, b, b1, 1, NINF});
            continue;
          }
          for (long K = b; K <= b1; K++) {
            long e = nmax_est(midpoint(E, K), s);
            if (e <= NCHUNK) {
              push((job_t){E, s, K, K, 1, NINF});
              continue;
            }
            for (long n0 = 1; n0 <= e; n0 += NCHUNK)
              push((job_t){E, s, K, K, n0, n0 + NCHUNK > e ? NINF : n0 + NCHUNK - 1});
          }
        }
    }
  printf("# %s: %ld jobs, T = 2^-%d, filter 2^-%d (v), %d threads\n", IN ? "binary32 numbers" : "midpoints",
         njobs, T, F, NT);
  fflush(stdout);
  time_t t0 = time(0);
  pthread_t th[64], pr;
  pthread_create(&pr, 0, progress, &t0);
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  finished = 1;
  pthread_join(pr, 0);
  printf("# T = 2^-%d: %ld pair(s) (m, n) with m^n in [2^-150, 2^128], largest |n| %ld; %ld checked "
         "with MPFR (%ld exact: v a binary32), %ld within 2^-T, closest 2^%.2f at x = %a, n = %ld (m = %a); "
         "filter 2^-%d off by at most 2^%.2f relatively; %lds\n",
         T, npairs, nmaxseen, nflag, nexact, nclose, best, bestx, bestn, bestm, F,
         maxdev > 0 ? log2(exp2(maxdev) - 1) : -1e9, (long)(time(0) - t0));
  return nclose != 0 || nmaxseen >= (1L << 32);
}
