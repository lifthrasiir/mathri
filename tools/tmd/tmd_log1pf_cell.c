/*
 * The table-maker's-dilemma fact behind the one-polynomial binary32 log1p
 * (`Mathri.TMD.log1pf_cell` in `Mathri/Log1p/F32/CR/TMD.lean`; docs/log1pf.md), decided with
 * MPFR as `tools/tmd/tmd_asinhf_cell.c` does (F enclosed in [lo, hi] at 128 bits, directed roundings),
 * on the grid of binary32 values and midpoints (the 25-bit grid, `Mathri.F32.g25 n`).
 *
 * F(x) = |log1p(x)|. For every word x of the enumerated set, x is listed in `log1pfCellNear` with n
 * exactly when some point of the grid lies within b = K·2^-M·F(x) of F(x), and F(x) lies strictly
 * between the points n and n + 1. The enumerated set is the main domain of the program,
 * 2^-25 <= |x|, -1 < x < inf: the words 0x33000000 .. 0x7f7fffff and 0xb3000000 .. 0xbf7fffff.
 * F is never on the grid there (log1p of a rational other than 0 is transcendental), which the
 * tool checks: MPFR's inexact flag must be set.
 *
 *   cc -O2 -o tmd_log1pf_cell tools/tmd/tmd_log1pf_cell.c -lmpfr -lgmp -lpthread
 *   ./tmd_log1pf_cell 3 50 | diff - <(sed -n "/^-- BEGIN log1pfCellNear/,/^-- END log1pfCellNear/p" \
 *     Mathri/Log1p/F32/CR/TMD.lean)
 *
 * -DNT=n sets the number of threads (default 8).
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef NT
#define NT 8
#endif
#define MAXE 100000
#define CHUNK (1u << 16)

typedef struct { uint32_t x, n; } entry;
typedef int (*mfun)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);

static mfun fun;

/* |log1p(x)|, rounded in rnd (towards -inf or +inf, or to nearest). */
static int alog1p(mpfr_ptr y, mpfr_srcptr x, mpfr_rnd_t rnd) {
  if (mpfr_sgn(x) > 0) return mpfr_log1p(y, x, rnd);
  mpfr_rnd_t r = rnd == MPFR_RNDD ? MPFR_RNDU : rnd == MPFR_RNDU ? MPFR_RNDD : rnd;
  int t = mpfr_log1p(y, x, r);
  mpfr_neg(y, y, MPFR_RNDN);
  return -t;
}
static unsigned long cell_k;
static long cell_m;
static uint32_t s0, n0, nchunk;
static uint32_t next_chunk = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

/* The index n of the greatest point of the 25-bit grid at or below v > 0, with *on set when v is
 * that point; t is scratch. Exits if v is not below the largest finite binary32. */
static uint32_t idx25(mpfr_t v, mpfr_t t, int *on) {
  float w = mpfr_get_flt(v, MPFR_RNDD);
  uint32_t u;
  memcpy(&u, &w, 4);
  if (u >= 0x7f7fffffu) { fprintf(stderr, "beyond the grid\n"); exit(1); }
  float w1 = nextafterf(w, 2 * w + 1);
  /* t = (w + w1)/2, exact at 128 bits */
  mpfr_set_flt(t, w, MPFR_RNDN);
  mpfr_add_d(t, t, (double)w1, MPFR_RNDN);
  mpfr_div_2ui(t, t, 1, MPFR_RNDN);
  int c = mpfr_cmp(v, t);
  *on = c == 0 || mpfr_cmp_d(v, (double)w) == 0;
  return 2 * u + (c >= 0);
}

/* Whether F(x) ± b surely lies in one cell, from F rounded to nearest at 64 bits (y, lo, hi, b, t
 * at 64 bits). */
static int far64(mpfr_t x, mpfr_t y, mpfr_t lo, mpfr_t hi, mpfr_t b, mpfr_t t) {
  fun(y, x, MPFR_RNDN);
  mpfr_set(lo, y, MPFR_RNDN);
  mpfr_nextbelow(lo);
  mpfr_set(hi, y, MPFR_RNDN);
  mpfr_nextabove(hi);
  mpfr_mul_ui(b, hi, cell_k, MPFR_RNDU);
  mpfr_mul_2si(b, b, -cell_m, MPFR_RNDU);
  mpfr_sub(lo, lo, b, MPFR_RNDD);
  mpfr_add(hi, hi, b, MPFR_RNDU);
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
    pthread_mutex_unlock(&mu);
    if (ci >= nchunk) break;
    uint32_t c = s0 + ci * CHUNK, e = n0 - c > CHUNK ? c + CHUNK : n0;
    for (uint32_t u = c; u < e; u++) {
      float xf;
      memcpy(&xf, &u, 4);
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      if (far64(x, y6, lo6, hi6, b6, t6)) continue;
      if (fun(lo, x, MPFR_RNDD) == 0) { fprintf(stderr, "exact F at 0x%08x\n", u); exit(1); }
      fun(hi, x, MPFR_RNDU);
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
      if (idx25(lo, t, &on3) != n || on3 || idx25(hi, t, &on4) != n || on4) {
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
  if (argc != 3) {
    fprintf(stderr, "usage: tmd_log1pf_cell K M\n");
    return 2;
  }
  fun = alog1p;
  cell_k = strtoul(argv[1], 0, 10);
  cell_m = strtol(argv[2], 0, 10);
  static const uint32_t S[2] = {0x33000000u, 0xb3000000u}, N[2] = {0x7f800000u, 0xbf800000u};
  for (int r = 0; r < 2; r++) {
    s0 = S[r]; n0 = N[r]; next_chunk = 0;
    nchunk = (n0 - s0 + CHUNK - 1) / CHUNK;
    pthread_t th[NT];
    for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
    for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  }
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN log1pfCellNear\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].n, i + 1 < nfound ? "," : "");
  printf("-- END log1pfCellNear\n");
  return 0;
}
