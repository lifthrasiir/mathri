/*
 * The table-maker's-dilemma fact behind `mathri_tgammaf_cr` (docs/tgamma.md), decided with MPFR for
 * every binary32 x of the domain of `Mathri.TMD.tgammaf_cell` (`Mathri/Tgamma/F32/CR/TMD.lean`):
 * x finite, 2^-128 < |x|, -42.5 <= x < XHI = 0x1.18522p5, x not a negative integer, x none of the
 * integers 1 … 14 (where Γ(x) is a binary32), and x none of the powers of two ±2^-k, k > 40.
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within b(x) of
 * |Γ(x)|, and |Γ(x)| lies strictly between the points n and n + 1, where
 *   b(x) = 2^-BT·|Γ(x)|  for |x| < 2^-18,
 *          2^-BS·|Γ(x)|  for -5/2 <= x < 13/2,
 *          2^-BL·|Γ(x)|  otherwise.
 *
 * Each input is first approximated in double-double (the kernel's algorithm: Γ(3 + t), |t| <= 1/2,
 * by a polynomial of degree 32 within 2^-118, and the product of the shifts x + j; within 2^-100 of
 * Γ(x) on 300000 random inputs against MPFR). Only when that value, widened by b(x) and 2^-80|Γ(x)|,
 * meets the grid is x decided with MPFR: Γ(x) enclosed at 64 bits, then at 160 bits, as in
 * tools/tmd/tmd_erff_cell.c. The listing is that of the 160-bit test.
 *
 *   cc -O2 -o tmd_tgammaf_cell tools/tmd/tmd_tgammaf_cell.c -lmpfr -lgmp -lpthread
 *   ./tmd_tgammaf_cell 50 48 46 | diff - <(sed -n '/^-- BEGIN tgammafCellNear/,/^-- END tgammafCellNear/p' Mathri/Tgamma/F32/CR/TMD.lean)
 *
 * NTHREADS sets the threads (default 10). Progress goes to stderr every 30 s.
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXE 65536
#define XHI 0x420c2910u
#define CHUNK (1u << 18)
#define NCH ((1u << 31) / CHUNK) /* per sign */

typedef struct { uint32_t x, y; } entry;
typedef struct { double h, l; } dd;

static long BT, BS, BL;

static const dd GC[33] = {{0x1.0000000000000p+1,-0x1.da00000000000p-302},
 {0x1.d8773039049e7p+0,0x1.6cb90701fbfabp-57},
 {0x1.3f18547938453p+0,0x1.0fab2db03b086p-57},
 {0x1.2665a2bdcf38bp-1,-0x1.eb1cefe0eff65p-55},
 {0x1.d73187d1582e8p-3,0x1.38bafbb755becp-57},
 {0x1.2defd42705e3dp-4,0x1.9b02979cb58e5p-58},
 {0x1.691f1cf9aab71p-6,-0x1.6d0ea721473d0p-61},
 {0x1.6516ec8f419d1p-8,0x1.9b24673c66917p-64},
 {0x1.6343551826c2cp-10,0x1.cd6555da2294fp-64},
 {0x1.15a5dc3630bf5p-12,-0x1.fc18eb1b646d6p-66},
 {0x1.00b449ce69f12p-14,-0x1.cc3c47b108d5ap-69},
 {0x1.1d665e68521c0p-17,0x1.310e78f48fcb8p-71},
 {0x1.42f39ed5058bdp-19,0x1.bf3b5da8a6a2ap-73},
 {0x1.7a0f4ffdac1f9p-24,0x1.24d84c777d5fep-78},
 {0x1.ea9541fcb2445p-24,0x1.69cba1d52a51ep-80},
 {-0x1.184909ded80fap-26,0x1.b8799b1d27f4fp-80},
 {0x1.284d15d0e9f2dp-27,0x1.43837d3c05a54p-81},
 {-0x1.4f80b65b4b8efp-29,-0x1.f62ceb2803179p-83},
 {0x1.dfe3dfa697852p-31,0x1.e1f6fa63166c4p-85},
 {-0x1.382793a0d7606p-32,0x1.a0c60da2bdfd8p-86},
 {0x1.a47e0cabb24fcp-34,-0x1.57696d89adc93p-88},
 {-0x1.1790464df6ba9p-35,-0x1.aed914796cc2ap-89},
 {0x1.7556cc5b42c5fp-37,-0x1.c8c9e8260ea0cp-93},
 {-0x1.f1c47c7689574p-39,0x1.61bb6b963768cp-93},
 {0x1.4bf79e2366ca3p-40,-0x1.d5aa602df7ccep-96},
 {-0x1.baa7a6184d3ecp-42,0x1.bac8c7fd781b8p-96},
 {0x1.2725e55bf203fp-43,-0x1.b079910731162p-100},
 {-0x1.8a50380d78a9cp-45,-0x1.13747ddf7d0f4p-99},
 {0x1.06e5885807a3cp-46,-0x1.94c92ae4c229fp-100},
 {-0x1.5404b05400ac3p-48,-0x1.3b340914ea32dp-102},
 {0x1.c560e06dbe125p-50,0x1.6a19f7bfd6ae6p-107},
 {-0x1.88210b4d58e4dp-51,0x1.abb57ffe6592ep-105},
 {0x1.056ce148d6811p-52,-0x1.bf83aaadf5bcfp-106}};

static dd two_sum(double a, double b) { double s = a + b, bb = s - a; return (dd){s, (a - (s - bb)) + (b - bb)}; }
static dd dd_add(dd a, dd b) { dd s = two_sum(a.h, b.h); s.l += a.l + b.l; return two_sum(s.h, s.l); }
static dd dd_mul(dd a, dd b) {
  double p = a.h * b.h, e = fma(a.h, b.h, -p);
  e += a.h * b.l + a.l * b.h;
  return two_sum(p, e);
}
static dd dd_div(dd a, dd b) {
  double q1 = a.h / b.h;
  dd r = dd_add(a, dd_mul((dd){-q1, 0}, b));
  double q2 = r.h / b.h;
  r = dd_add(r, dd_mul((dd){-q2, 0}, b));
  double q3 = r.h / b.h;
  dd q = two_sum(q1, q2);
  return dd_add(q, (dd){q3, 0});
}

/* Γ(x) in double-double, -42.5 <= x < XHI, x not a pole, |x| > 2^-128. */
static dd gamma_dd(float xf) {
  double x = xf;
  double k = floor(x - 2.5);             /* x - k in [2.5, 3.5) */
  dd t = two_sum(x, -(k + 3));           /* x - k - 3 in [-1/2, 1/2), exact */
  int n = (int)(sizeof GC / sizeof GC[0]);
  dd p = GC[n - 1];
  for (int j = n - 2; j >= 0; j--) p = dd_add(GC[j], dd_mul(t, p));
  int kk = (int)k;
  dd w = {1, 0};
  if (kk > 0) { for (int j = 1; j <= kk; j++) w = dd_mul(w, two_sum(x, -j)); return dd_mul(p, w); }
  if (kk < 0) { for (int j = 0; j < -kk; j++) w = dd_mul(w, two_sum(x, j)); return dd_div(p, w); }
  return p;
}

/* b(x)/|Γ(x)| as a power of two: the exponent. */
static long bexp(float x) {
  if (fabsf(x) < 0x1p-18f) return BT;
  if (x >= -2.5f && x < 6.5f) return BS;
  return BL;
}

/* Whether |v|·(1 ± 2^-e) and the slack is certainly inside one open cell of the 25-bit grid
 * (v the double-double value, normal or subnormal range of binary32). */
static int dd_inside(dd v, long e) {
  double ah = fabs(v.h), al = v.h < 0 ? -v.l : v.l;
  if (!(ah < 0x1.fffffep127)) return 0;
  int ex = ilogb(ah);
  int s = ex - 24 < -150 ? -150 : ex - 24;            /* the spacing 2^s of the grid around ah */
  double q = ldexp(ah, -s), R = nearbyint(q);
  double d = fabs((q - R) + ldexp(al, -s));           /* distance to the nearest grid point, in 2^s */
  double need = ldexp(ah, -s) * (ldexp(1.0, -e) + 0x1p-80) + 0x1p-60;
  return d > need;
}


/* The index n of the greatest point of the 25-bit grid at or below v > 0, with *on set when v is
 * that point; t is scratch. */
static uint32_t idx25(mpfr_t v, mpfr_t t, int *on) {
  float w = mpfr_get_flt(v, MPFR_RNDD);
  uint32_t u;
  memcpy(&u, &w, 4);
  if (u >= 0x7f7fffffu) { fprintf(stderr, "beyond the grid\n"); exit(1); }
  float w1 = nextafterf(w, 2 * w + 1);
  mpfr_set_prec(t, 64);
  mpfr_set_flt(t, w, MPFR_RNDN);
  mpfr_add_d(t, t, (double)w1, MPFR_RNDN); /* exact */
  mpfr_div_2ui(t, t, 1, MPFR_RNDN);
  int c = mpfr_cmp(v, t);
  *on = c == 0 || mpfr_cmp_d(v, (double)w) == 0;
  return 2 * u + (c >= 0);
}

/* Whether [lo - b, hi + b], b = 2^-e·hi, lies strictly inside one cell n (returned in *n). */
static int inside(mpfr_t lo, mpfr_t hi, mpfr_t b, mpfr_t t, long e, uint32_t *n) {
  int on1, on2;
  mpfr_mul_2si(b, hi, -e, MPFR_RNDU);
  mpfr_sub(lo, lo, b, MPFR_RNDD);
  mpfr_add(hi, hi, b, MPFR_RNDU);
  if (mpfr_sgn(lo) <= 0) return 0;
  *n = idx25(lo, t, &on1);
  return idx25(hi, t, &on2) == *n && !on1 && !on2;
}

/* |Γ(x)| enclosed: lo = RD, hi = RU of |Γ(x)| at the precision of lo, hi. */
static void agamma(mpfr_t lo, mpfr_t hi, mpfr_t x) {
  mpfr_gamma(lo, x, MPFR_RNDD);
  mpfr_gamma(hi, x, MPFR_RNDU);
  if (mpfr_sgn(lo) < 0) { mpfr_neg(lo, lo, MPFR_RNDN); mpfr_neg(hi, hi, MPFR_RNDN); mpfr_swap(lo, hi); }
}

static int in_domain(uint32_t u) {
  uint32_t a = u & 0x7fffffffu;
  float x; memcpy(&x, &u, 4);
  if (a <= 0x00200000u || a >= 0x7f800000u) return 0;      /* |x| <= 2^-128, inf, NaN */
  if (!(u >> 31) && u >= XHI) return 0;
  if ((u >> 31) && u > 0xc22a0000u) return 0;             /* x < -42.5 */
  if (x == floorf(x) && (x < 0 || x <= 14)) return 0;     /* poles, exact results */
  if ((a & 0x7fffffu) == 0 && a < 0x2b800000u) return 0;  /* 2^-k, k > 40 (k >= 41: a < 2^-40's word 0x2b800000) */
  if (a == 0x00400000u) return 0;                         /* 2^-127 */
  return 1;
}

static uint32_t next_chunk = 0, done = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;
static unsigned long nmpfr = 0;

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, b, t, lo1, hi1, b1;
  mpfr_init2(x, 24);
  mpfr_init2(t, 64);
  mpfr_inits2(64, lo, hi, b, (mpfr_ptr)0);
  mpfr_inits2(160, lo1, hi1, b1, (mpfr_ptr)0);
  unsigned long nm = 0;
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= 2 * NCH) break;
    uint32_t c = (ci < NCH) ? ci * CHUNK : 0x80000000u + (ci - NCH) * CHUNK;
    for (uint32_t u = c; u != c + CHUNK; u++) {
      if (!in_domain(u)) continue;
      float xf; memcpy(&xf, &u, 4);
      long e = bexp(xf);
      if (dd_inside(gamma_dd(xf), e)) continue;
      nm++;
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      uint32_t n;
      agamma(lo, hi, x);
      if (inside(lo, hi, b, t, e, &n)) continue;
      agamma(lo1, hi1, x);
      int on1, on2;
      n = idx25(lo1, t, &on1);
      if (idx25(hi1, t, &on2) != n || on1 || on2) {
        fprintf(stderr, "cell not decided at 0x%08x\n", u); exit(1);
      }
      uint32_t n2;
      if (!inside(lo1, hi1, b1, t, e, &n2)) {
        pthread_mutex_lock(&mu);
        if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
        found[nfound].x = u; found[nfound].y = n; nfound++;
        pthread_mutex_unlock(&mu);
      }
    }
    pthread_mutex_lock(&mu);
    done++;
    pthread_mutex_unlock(&mu);
  }
  pthread_mutex_lock(&mu);
  nmpfr += nm;
  pthread_mutex_unlock(&mu);
  mpfr_clears(x, lo, hi, b, t, lo1, hi1, b1, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(int argc, char **argv) {
  if (argc != 4) { fprintf(stderr, "usage: tmd_tgammaf_cell BT BS BL\n"); return 2; }
  BT = strtol(argv[1], 0, 10); BS = strtol(argv[2], 0, 10); BL = strtol(argv[3], 0, 10);
  int nt = getenv("NTHREADS") ? atoi(getenv("NTHREADS")) : 10;
  if (nt < 1 || nt > 256) nt = 10;
  pthread_t th[256];
  time_t t0 = time(0), last = t0;
  for (int i = 0; i < nt; i++) pthread_create(&th[i], 0, run, 0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t d = done; int nf = nfound;
    pthread_mutex_unlock(&mu);
    if (d >= 2 * NCH) break;
    struct timespec ts = {1, 0};
    nanosleep(&ts, 0);
    time_t now = time(0);
    if (now - last >= 30) {
      last = now;
      fprintf(stderr, "%u/%u chunks, %d listed, %lds\n", d, (unsigned)(2 * NCH), nf, (long)(now - t0));
    }
  }
  for (int i = 0; i < nt; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN tgammafCellNear\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END tgammafCellNear\n");
  fprintf(stderr, "done: %d listed, %lu sent to MPFR, %lds\n", nfound, nmpfr, (long)(time(0) - t0));
  return 0;
}
