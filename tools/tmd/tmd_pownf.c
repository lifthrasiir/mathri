/* The hard cases of pownf beyond the search for powf: x^n for binary32 x > 0 and integers n with
   |n| >= 2^24, whose x^n lies in [2^-151, 2^128].

   CORE-MATH's search for powf (powf.wc) covers the binary32 y, so the integers |n| < 2^24. For
   |n| >= 2^24, x^n stays in [2^-152, 2^129] only for x next to 1: x = 1 + k·2^-23 or 1 - k·2^-24
   with small k. x^(2^24) grows with x and x^(-2^24) falls, so the tool takes k = 1, 2, ... on each
   side of 1 until x^(2^24) and x^(-2^24) are both out of [2^-152, 2^129] (checked with MPFR); for
   each such x and sign s, x^(s·m) moves away from 1 as m grows, so it takes m = 2^24, 2^24 + 1, ...
   until x^(s·m) leaves the range, and checks that it did.

   For each x^n in [2^-151, 2^128] it computes the relative distance to the nearest binary32
   midpoint (the odd multiples of half an ulp, 2^-150 included). The power runs in double-double,
   multiplying (or dividing) by x at each step, about 2^-104 of error per step, and starts again
   from MPFR (160 bits) every 2^16 steps: the filter is off by less than 2^-86 relatively. Every pair
   it finds within 2^-64 is checked with MPFR at 256 bits; the tool reports those within 2^-T
   (T = 100 by default, an exact midpoint included) and the least distance. A third argument F
   widens the filter to 2^-F, to check it against MPFR on more pairs.

   cc -O2 -o tmd_pownf tools/tmd/tmd_pownf.c -lmpfr -lgmp -lpthread
   ./tmd_pownf [T] [THREADS] [F]     # 10 threads: about 30 s

   With `in` first (./tmd_pownf in [T] [THREADS] [F]) it audits the strict axiom of the interval
   version (`mathri_pownf_in`) instead: the distance is to the nearest binary32 (the integer
   multiples of the ulp), not to the nearest midpoint, with the same pairs, filter and T = 100. The
   closest is 2^-59.43, at x = 0x1.fffffep-1, n = 595995026 (2^-61.40 for the midpoints). */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int T = 100, NT = 10, in_mode;
#define M0 16777216L        /* 2^24 */
#define CHUNK (1L << 22)    /* steps per job */
#define SYNC (1L << 16)     /* steps between restarts from MPFR */
static double FILTER = 0x1p-64; /* the filter's threshold */
static double maxdev; /* the largest |log2 d - log2 d_exact| among the checked pairs */

typedef struct {
  float x;
  int s;          /* the sign of n */
  long mmax;      /* an estimate of the last m in range, with a margin */
  int ended;      /* the power left the range */
  long mend;      /* the first m out of range */
} item_t;

typedef struct {
  int item;
  long m0, m1;
} job_t;

static item_t items[1024];
static int nitems;
static job_t *jobs;
static long njobs;
static atomic_long next;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static double best = 1e9; /* log2 of the least relative distance */
static float bestx;
static long bestn, npairs, nflag, nclose;

/* x^n at 160 bits as (h, l)·2^E, h in [1, 2) */
static void sync(mpfr_t v, mpfr_t t, float x, long n, double *h, double *l, long *E) {
  mpfr_set_flt(t, x, MPFR_RNDN);
  mpfr_pow_si(v, t, n, MPFR_RNDN);
  long e = mpfr_get_exp(v) - 1;
  mpfr_mul_2si(v, v, -e, MPFR_RNDN);
  *h = mpfr_get_d(v, MPFR_RNDN);
  mpfr_sub_d(v, v, *h, MPFR_RNDN);
  *l = mpfr_get_d(v, MPFR_RNDN);
  *E = e;
}

/* the relative distance from x^n to the nearest binary32 midpoint (in mode: binary32), exactly at
   256 bits */
static double exact_dist(float x, long n) {
  mpfr_t v, t, r;
  mpfr_inits2(256, v, t, r, (mpfr_ptr)0);
  mpfr_set_flt(t, x, MPFR_RNDN);
  mpfr_pow_si(v, t, n, MPFR_RNDN);
  long e = mpfr_get_exp(v) - 1;
  long q = e >= -126 ? e - 23 : -149;
  mpfr_mul_2si(r, v, -q, MPFR_RNDN); /* v / ulp */
  if (!in_mode) mpfr_sub_d(r, r, 0.5, MPFR_RNDN);
  mpfr_rint(t, r, MPFR_RNDN);
  mpfr_sub(r, r, t, MPFR_RNDN);
  mpfr_abs(r, r, MPFR_RNDN);
  mpfr_mul_2si(r, r, q, MPFR_RNDN);
  mpfr_div(r, r, v, MPFR_RNDN);
  double d;
  if (mpfr_zero_p(r)) d = -1e9;
  else {
    long ee;
    double m = mpfr_get_d_2exp(&ee, r, MPFR_RNDN);
    d = log2(m) + (double)ee;
  }
  mpfr_clears(v, t, r, (mpfr_ptr)0);
  return d;
}

static void *run(void *arg) {
  (void)arg;
  mpfr_t v, t;
  mpfr_inits2(160, v, t, (mpfr_ptr)0);
  long lpairs = 0;
  for (;;) {
    long j = atomic_fetch_add(&next, 1);
    if (j >= njobs) break;
    job_t J = jobs[j];
    item_t *I = &items[J.item];
    const double x = I->x;
    double h = 0, l = 0;
    long E = 0;
    for (long m = J.m0; m <= J.m1; m++) {
      if ((m - J.m0) % SYNC == 0) sync(v, t, I->x, I->s * m, &h, &l, &E);
      if (E < -152 || E >= 129) { /* out of [2^-152, 2^129] */
        pthread_mutex_lock(&mu);
        if (!I->ended || m < I->mend) I->ended = 1, I->mend = m;
        pthread_mutex_unlock(&mu);
        break;
      }
      if (E >= -151 && E <= 127) {
        lpairs++;
        long q = E >= -126 ? E - 23 : -149;
        double a = ldexp(h, (int)(E - q)), w = in_mode ? a : a - 0.5, r = nearbyint(w);
        double d = fabs((w - r) + ldexp(l, (int)(E - q))) / a;
        if (d < FILTER) {
          double de = exact_dist(I->x, I->s * m);
          pthread_mutex_lock(&mu);
          nflag++;
          if (fabs(log2(d) - de) > maxdev) maxdev = fabs(log2(d) - de);
          if (de < best) best = de, bestx = I->x, bestn = I->s * m;
          if (de < -T) {
            nclose++;
            printf("%a,%ld # 2^%.2f\n", (double)I->x, I->s * m, de);
            fflush(stdout);
          }
          pthread_mutex_unlock(&mu);
        } else {
          double dl = log2(d);
          if (dl < best) {
            pthread_mutex_lock(&mu);
            if (dl < best) best = dl, bestx = I->x, bestn = I->s * m;
            pthread_mutex_unlock(&mu);
          }
        }
      }
      /* the next power: times x for s > 0, over x for s < 0, in double-double */
      double s, tt;
      if (I->s > 0) {
        double p = h * x, e = fma(h, x, -p), qq = l * x + e;
        s = p + qq;
        tt = qq - (s - p);
      } else {
        double q1 = h / x, rr = fma(-q1, x, h), q2 = (rr + l) / x;
        s = q1 + q2;
        tt = q2 - (s - q1);
      }
      h = s, l = tt;
      if (h >= 2) h *= 0.5, l *= 0.5, E++;
      else if (h < 1) h *= 2, l *= 2, E--;
    }
  }
  pthread_mutex_lock(&mu);
  npairs += lpairs;
  pthread_mutex_unlock(&mu);
  mpfr_clears(v, t, (mpfr_ptr)0);
  mpfr_free_cache();
  return 0;
}

/* whether x^n lies in [2^-152, 2^129] */
static int in_range(float x, long n) {
  mpfr_t v, t;
  mpfr_inits2(64, v, t, (mpfr_ptr)0);
  mpfr_set_flt(t, x, MPFR_RNDN);
  mpfr_pow_si(v, t, n, MPFR_RNDN);
  long e = mpfr_get_exp(v) - 1;
  mpfr_clears(v, t, (mpfr_ptr)0);
  return e >= -152 && e < 129;
}

int main(int argc, char **argv) {
  in_mode = argc > 1 && !strcmp(argv[1], "in");
  argc -= in_mode;
  argv += in_mode;
  if (argc > 1) T = atoi(argv[1]);
  if (argc > 2) NT = atoi(argv[2]);
  if (argc > 3) FILTER = ldexp(1, -atoi(argv[3]));
  /* the x next to 1 whose power 2^24 or -2^24 is in range */
  int kmax[2] = {0, 0};
  for (int side = 0; side < 2; side++)
    for (int k = 1;; k++) {
      float x = side == 0 ? 1.0f + (float)k * 0x1p-23f : 1.0f - (float)k * 0x1p-24f;
      int up = in_range(x, M0), down = in_range(x, -M0);
      if (!up && !down) {
        kmax[side] = k - 1;
        break;
      }
      for (int s = -1; s <= 1; s += 2) {
        if (!(s > 0 ? up : down)) continue;
        double L = fabs(log2((double)x)), lim = (s > 0) == (x > 1) ? 129 : 152;
        items[nitems++] = (item_t){x, s, (long)(lim / L * 1.001) + 16, 0, 0};
      }
    }
  for (int i = 0; i < nitems; i++) njobs += (items[i].mmax - M0) / CHUNK + 1;
  jobs = malloc(sizeof *jobs * (size_t)njobs);
  long nj = 0;
  for (int i = 0; i < nitems; i++)
    for (long m0 = M0; m0 <= items[i].mmax; m0 += CHUNK) {
      long m1 = m0 + CHUNK - 1 < items[i].mmax ? m0 + CHUNK - 1 : items[i].mmax;
      jobs[nj++] = (job_t){i, m0, m1};
    }
  printf("# x = 1 + k 2^-23 for k <= %d, 1 - k 2^-24 for k <= %d: %d (x, sign) pairs, %ld jobs\n",
         kmax[0], kmax[1], nitems, njobs);
  fflush(stdout);
  pthread_t th[64];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  int ok = 1;
  for (int i = 0; i < nitems; i++)
    if (!items[i].ended || in_range(items[i].x, items[i].s * items[i].mend)) {
      printf("# not ended: x = %a, sign %d\n", (double)items[i].x, items[i].s);
      ok = 0;
    }
  printf("# |n| >= 2^24, T = 2^-%d%s: %ld pair(s) in [2^-151, 2^128], %ld checked with MPFR, %ld "
         "within 2^-T, closest 2^%.2f at x = %a, n = %ld; ranges %s; filter 2^%.0f off by at most "
         "2^%.2f relatively\n",
         T, in_mode ? ", distance to a binary32" : "", npairs, nflag, nclose, best, (double)bestx,
         bestn, ok ? "complete" : "INCOMPLETE", log2(FILTER),
         maxdev > 0 ? log2(exp2(maxdev) - 1) : -1e9);
  return !ok || nclose != 0;
}
