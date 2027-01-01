/*
 * The table-maker's-dilemma fact behind the binary32 log10p1 (`Mathri.TMD.log10p1f_cell` in
 * `Mathri/Log10p1/F32/CR/TMD.lean`; docs/log10p1f.md, docs/cellpoly.md), decided with MPFR
 * (F enclosed in [lo, hi] at 128 bits, directed roundings), on the grid of binary32 values and
 * midpoints (the 25-bit grid, whose n-th point is `Mathri.F32.g25 n`), for |F| = |log10(1 + x)|.
 *
 * For every word x of the enumerated set, x is listed in `log10p1fCellNear` with n exactly when
 * some point of the grid lies within b = K·2^-M·|F(x)| of |F(x)|, and |F(x)| lies strictly between
 * the points n and n + 1. The enumerated set is every finite x > -1, x != 0, but the seven
 * x = 10^k - 1 (k = 1 … 7), where F(x) = k: words 0x00000001 .. 0x7f7fffff and
 * 0x80000001 .. 0xbf7fffff. Elsewhere F is never on the grid (log10 of a rational that is no power
 * of 10 is irrational), which the tool checks: MPFR's inexact flag must be set.
 *
 * A first pass, in binary64 without MPFR, takes |log1p(x)/ln 10| from the system's log1p (within a
 * few ulp), pads it by a relative 2^-40, far beyond its error, and leaves out x when that
 * enclosure, widened by b, stays inside one cell; the other inputs are decided at 128 bits with
 * directed roundings. -DSLOW uses the former first pass, MPFR at 64 bits (same output, ~2^32 MPFR
 * calls); `./tmd_log10p1f_cell K M I0 I1` runs the word indices [I0, I1) only, to compare them.
 *
 *   cc -O2 -o tmd_log10p1f_cell tools/tmd/tmd_log10p1f_cell.c -lmpfr -lgmp -lpthread
 *   ./tmd_log10p1f_cell 3 50 | diff - <(sed -n "/^-- BEGIN log10p1fCellNear/,/^-- END log10p1fCellNear/p" \
 *       Mathri/Log10p1/F32/CR/TMD.lean)
 *
 * -DNT=n sets the number of threads (default 8). Progress (fraction done, elapsed time) goes to
 * stderr every 1/64 of the words.
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifndef NT
#define NT 8
#endif
#define MAXE 100000
#define CHUNK (1u << 16)

typedef struct { uint32_t x, n; } entry;

static unsigned long cell_k;
static long cell_m;
static uint32_t nchunk, total;
static uint32_t next_chunk = 0;
static struct timespec t_start;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

#define NPOS 0x7f7fffffu /* words 1 .. 0x7f7fffff */
#define NNEG 0x3f7fffffu /* words 0x80000001 .. 0xbf7fffff */

static uint32_t word_of(uint32_t i) { return i < NPOS ? i + 1 : 0x80000001u + (i - NPOS); }

static int exact_word(uint32_t u) {
  static const uint32_t ex[7] = {0x41100000u, 0x42c60000u, 0x4479c000u, 0x461c3c00u,
                                 0x47c34f80u, 0x497423f0u, 0x4b18967fu};
  for (int i = 0; i < 7; i++) if (u == ex[i]) return 1;
  return 0;
}

/* The index n of the greatest point of the 25-bit grid at or below v > 0, with *on set when v is
 * that point; t is scratch. Exits if v is not below the largest finite binary32. */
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

/* [lo, hi] ∋ |F(x)|, from F rounded down and up. Returns MPFR's ternary of the downward one. */
static int absF(mpfr_t lo, mpfr_t hi, mpfr_t x) {
  int t = mpfr_log10p1(lo, x, MPFR_RNDD);
  mpfr_log10p1(hi, x, MPFR_RNDU);
  if (mpfr_sgn(lo) < 0) {
    mpfr_swap(lo, hi);
    mpfr_neg(lo, lo, MPFR_RNDN);
    mpfr_neg(hi, hi, MPFR_RNDN);
  }
  return t;
}

/* The index n of the greatest point of the 25-bit grid at or below the double v > 0, with *on set
 * when v is that point; -1 at or past the largest finite binary32. */
static int64_t idx25d(double v, int *on) {
  float w = (float)v;
  if ((double)w > v) w = nextafterf(w, 0);
  uint32_t u;
  memcpy(&u, &w, 4);
  if (u >= 0x7f7fffffu) return -1;
  float w1 = nextafterf(w, INFINITY);
  double mid = ((double)w + (double)w1) / 2; /* exact */
  *on = v == mid || v == (double)w;
  return 2 * (int64_t)u + (v >= mid);
}

/* Whether |F(x)| ± b surely lies in one cell, in binary64 without MPFR: |log1p(x)/ln 10| from the
 * system's log1p (within a few ulp), padded by a relative 2^-40, far beyond its error. */
static int fastfar(float xf) {
  double v = fabs(log1p((double)xf) / M_LN10);
  const double P = 0x1p-40;
  double b = ldexp((double)cell_k * v * (1 + P), (int)-cell_m) * (1 + P);
  double lo = v * (1 - P) - b, hi = v * (1 + P) + b;
  if (!(lo > 0)) return 0;
  int on1, on2;
  int64_t n1 = idx25d(lo, &on1), n2 = idx25d(hi, &on2);
  return n1 >= 0 && n1 == n2 && !on1 && !on2;
}

/* Whether |F(x)| ± b surely lies in one cell, from F rounded to nearest at 64 bits (-DSLOW). */
static int far64(mpfr_t x, mpfr_t y, mpfr_t lo, mpfr_t hi, mpfr_t b, mpfr_t t) {
  mpfr_log10p1(y, x, MPFR_RNDN);
  mpfr_abs(y, y, MPFR_RNDN);
  mpfr_set(lo, y, MPFR_RNDN);
  mpfr_nextbelow(lo);
  mpfr_set(hi, y, MPFR_RNDN);
  mpfr_nextabove(hi);
  mpfr_mul_ui(b, hi, cell_k, MPFR_RNDU);
  mpfr_mul_2si(b, b, -cell_m, MPFR_RNDU);
  mpfr_sub(lo, lo, b, MPFR_RNDD);
  mpfr_add(hi, hi, b, MPFR_RNDU);
  if (mpfr_sgn(lo) <= 0) return 0;
  int on1, on2;
  uint32_t n = idx25(lo, t, &on1);
  return idx25(hi, t, &on2) == n && !on1 && !on2;
}

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, b, t, y6, lo6, hi6, b6, t6;
  mpfr_inits2(128, x, lo, hi, b, t, (mpfr_ptr)0);
  mpfr_inits2(64, y6, lo6, hi6, b6, t6, (mpfr_ptr)0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = next_chunk++;
    static double last = -100;
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    double el = ts.tv_sec - t_start.tv_sec + (ts.tv_nsec - t_start.tv_nsec) * 1e-9;
    if (ci < nchunk && (ci % ((nchunk + 63) / 64) == 0 || el - last >= 30)) {
      last = el;
      fprintf(stderr, "progress %.4f elapsed %.0fs\n", (double)ci / nchunk, el);
    }
    pthread_mutex_unlock(&mu);
    if (ci >= nchunk) break;
    uint32_t c = ci * CHUNK, e = total - c > CHUNK ? c + CHUNK : total;
    for (uint32_t i = c; i < e; i++) {
      uint32_t u = word_of(i);
      if (exact_word(u)) continue;
      float xf;
      memcpy(&xf, &u, 4);
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
#ifdef SLOW
      if (far64(x, y6, lo6, hi6, b6, t6)) continue;
#else
      if (fastfar(xf)) continue;
#endif
      if (absF(lo, hi, x) == 0) { fprintf(stderr, "exact F at 0x%08x\n", u); exit(1); }
      mpfr_mul_ui(b, hi, cell_k, MPFR_RNDU);
      mpfr_mul_2si(b, b, -cell_m, MPFR_RNDU);
      int on1, on2, on3, on4;
      uint32_t n = idx25(lo, t, &on1);
      if (idx25(hi, t, &on2) != n || on1 || on2) {
        fprintf(stderr, "cell not decided at 0x%08x\n", u);
        exit(1);
      }
      mpfr_sub(lo, lo, b, MPFR_RNDD);
      mpfr_add(hi, hi, b, MPFR_RNDU);
      if (mpfr_sgn(lo) <= 0 || idx25(lo, t, &on3) != n || on3 || idx25(hi, t, &on4) != n || on4) {
        pthread_mutex_lock(&mu);
        if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
        found[nfound].x = u;
        found[nfound].n = n;
        nfound++;
        pthread_mutex_unlock(&mu);
      }
    }
  }
  mpfr_clears(x, lo, hi, b, t, y6, lo6, hi6, b6, t6, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(int argc, char **argv) {
  if (argc != 3 && argc != 5) {
    fprintf(stderr, "usage: tmd_log10p1f_cell K M [I0 I1]\n");
    return 2;
  }
  cell_k = strtoul(argv[1], 0, 10);
  cell_m = strtol(argv[2], 0, 10);
  total = NPOS + NNEG;
  clock_gettime(CLOCK_MONOTONIC, &t_start);
  if (argc == 5) { /* a sample: the word indices [I0, I1) (hex), for validation */
    next_chunk = (uint32_t)(strtoul(argv[3], 0, 16) / CHUNK);
    total = (uint32_t)strtoul(argv[4], 0, 16);
  }
  nchunk = (total + CHUNK - 1) / CHUNK;
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN log10p1fCellNear\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].n, i + 1 < nfound ? "," : "");
  printf("-- END log10p1fCellNear\n");
  return 0;
}
