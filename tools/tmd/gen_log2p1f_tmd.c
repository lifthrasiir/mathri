/*
 * The table-maker's-dilemma fact behind `mathri_log2p1f_cr` (docs/log2p1f.md), decided with MPFR for
 * every finite binary32 x with -1 < x, x != 0 (f(x) = log2(1 + x) enclosed in [lo, hi] at 320 bits,
 * directed roundings).
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within the margin
 * b(x) of |f(x)|, and |f(x)| lies strictly between the points n and n + 1. The margin is
 * b(x) = 2^-N·|f(x)| when |x| < 1/16 and 2^-F·|f(x)| otherwise. Left out: the inputs with an exact
 * f(x), x = 2^k - 1 (an integer).
 *
 *   CM=../core-math/src/binary64/log2p1
 *   cc -O2 -I$CM -o gen_log2p1f_tmd tools/tmd/gen_log2p1f_tmd.c $CM/log2p1.c -lmpfr -lgmp -lpthread
 *   ./gen_log2p1f_tmd 48 50 | diff - <(sed -n '/^-- BEGIN log2p1fCellNear/,/^-- END log2p1fCellNear/p' Mathri/Log2p1/F32/CR/TMD.lean)
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NT 10
#define MAXE 65536
#define CHUNK (1u << 16)
/* the words 1 .. 0x7f7fffff (0 < x < +inf) and 0x80000001 .. 0xbf7fffff (-1 < x < 0) */
#define NPOS (0x7f800000u / CHUNK)
#define NNEG (0x3f800000u / CHUNK)

typedef struct { uint32_t x, y; } entry;

static long near_m = 0, far_m = 0;

/* The index n of the greatest point of the 25-bit grid at or below v > 0, with *on set when v is
 * that point; t is scratch. */
static uint32_t idx25(mpfr_t v, mpfr_t t, int *on) {
  float w = mpfr_get_flt(v, MPFR_RNDD);
  uint32_t u;
  memcpy(&u, &w, 4);
  if (u >= 0x7f7fffffu) { fprintf(stderr, "beyond the grid\n"); exit(1); }
  float w1 = nextafterf(w, 2 * w + 1);
  mpfr_set_flt(t, w, MPFR_RNDN);
  mpfr_add_d(t, t, (double)w1, MPFR_RNDN);
  mpfr_div_2ui(t, t, 1, MPFR_RNDN);
  int c = mpfr_cmp(v, t);
  *on = c == 0 || mpfr_cmp_d(v, (double)w) == 0;
  return 2 * u + (c >= 0);
}

double cr_log2p1(double);

/* Whether the binary64 a = |f(x)| > 0 lies within d of a point of the 25-bit grid. */
static int near_grid(double a, double d) {
  int e;
  frexp(a, &e); /* 2^(e-1) <= a < 2^e */
  int q = e - 1 - 24;
  if (q < -150) q = -150;
  double s = ldexp(a, -q); /* exact */
  double r = s - floor(s);
  if (r > 0.5) r = 1 - r;
  return ldexp(r, q) <= d;
}

static uint32_t next_chunk = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, b, t;
  mpfr_inits2(320, x, lo, hi, b, t, (mpfr_ptr)0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= NPOS + NNEG) break;
    uint32_t c = ci < NPOS ? ci * CHUNK : 0x80000000u + (ci - NPOS) * CHUNK;
    uint32_t e = c + CHUNK;
    for (uint32_t u = (c & 0x7fffffffu) ? c : c + 1; u < e; u++) {
      float xf; memcpy(&xf, &u, 4);
      {
        double fd = cr_log2p1((double)xf);
        double a = fabs(fd);
        double m = fabsf(xf) < 1.0f / 16 ? ldexp(1.0, -(int)near_m) : ldexp(1.0, -(int)far_m);
        if (a != 0 && !near_grid(a, 2 * m * a + ldexp(a, -50))) continue;
      }
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      int neg = xf < 0;
      /* |f(x)| in [lo, hi] */
      int ex = mpfr_log2p1(lo, x, neg ? MPFR_RNDU : MPFR_RNDD);
      if (ex == 0) continue; /* x = 2^k - 1: an integer */
      mpfr_log2p1(hi, x, neg ? MPFR_RNDD : MPFR_RNDU);
      mpfr_abs(lo, lo, MPFR_RNDN);
      mpfr_abs(hi, hi, MPFR_RNDN);
      long m = fabsf(xf) < 1.0f / 16 ? near_m : far_m;
      mpfr_mul_2si(b, hi, -m, MPFR_RNDU);
      int on1, on2, on3, on4;
      uint32_t n = idx25(lo, t, &on1);
      if (idx25(hi, t, &on2) != n || on1 || on2) {
        fprintf(stderr, "cell not decided at 0x%08x\n", u); exit(1);
      }
      mpfr_sub(lo, lo, b, MPFR_RNDD);
      mpfr_add(hi, hi, b, MPFR_RNDU);
      if (idx25(lo, t, &on3) != n || on3 || idx25(hi, t, &on4) != n || on4) {
        pthread_mutex_lock(&mu);
        if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
        found[nfound].x = u; found[nfound].y = n; nfound++;
        pthread_mutex_unlock(&mu);
      }
    }
  }
  mpfr_clears(x, lo, hi, b, t, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: gen_log2p1f_tmd N F\n"); return 2; }
  near_m = strtol(argv[1], 0, 10);
  far_m = strtol(argv[2], 0, 10);
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN log2p1fCellNear\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END log2p1fCellNear\n");
  return 0;
}
