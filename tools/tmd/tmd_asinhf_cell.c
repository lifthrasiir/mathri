/*
 * The table-maker's-dilemma facts behind the one-polynomial binary32 asinh, acosh and atanh
 * (`Mathri.TMD.asinhf_cell`, `acoshf_cell`, `atanhf_cell` in
 * `Mathri/Asinh/F32/CR/CellPoly/TMD.lean`; docs/cellpoly.md, docs/asinhf.md "CellPoly"), decided
 * with MPFR (F enclosed in [lo, hi] at 128 bits, directed roundings), on the grid of binary32 values
 * and midpoints (the 25-bit grid, whose n-th point is `Mathri.F32.g25 n`).
 *
 * For every word x of the enumerated set, x is listed in `<f>fCellNear` with n exactly when some
 * point of the grid lies within b = K·2^-M·F(x) of F(x), and F(x) lies strictly between the points
 * n and n + 1. The enumerated sets are the positive words of the polynomial's domain (asinh and
 * atanh are odd, and the programs work on |x|):
 *   asinh: 2^-12 ≤ x < inf  (words 0x39800000 .. 0x7f7fffff);
 *   acosh: 1 < x < inf      (words 0x3f800001 .. 0x7f7fffff);
 *   atanh: 2^-12 ≤ x < 1    (words 0x39800000 .. 0x3f7fffff).
 * F is never on the grid there (asinh, acosh and atanh of a rational other than 0 and 1 are
 * transcendental), which the tool checks: MPFR's inexact flag must be set.
 *
 * A first pass encloses F between the neighbours of MPFR's F rounded to nearest at 64 bits, and
 * leaves out x when that enclosure, widened by b, stays inside one cell; the other inputs are
 * decided at 128 bits with directed roundings.
 *
 *   cc -O2 -o tmd_asinhf_cell tools/tmd/tmd_asinhf_cell.c -lmpfr -lgmp -lpthread
 *   for f in asinh acosh atanh; do
 *     ./tmd_asinhf_cell $f 1 48 | diff - <(sed -n "/^-- BEGIN ${f}fCellNear/,/^-- END ${f}fCellNear/p" \
 *       Mathri/Asinh/F32/CR/CellPoly/TMD.lean)
 *   done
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
  if (argc != 4) {
    fprintf(stderr, "usage: tmd_asinhf_cell asinh|acosh|atanh K M\n");
    return 2;
  }
  const char *f = argv[1];
  if (strcmp(f, "asinh") == 0) { fun = mpfr_asinh; s0 = 0x39800000u; n0 = 0x7f800000u; }
  else if (strcmp(f, "acosh") == 0) { fun = mpfr_acosh; s0 = 0x3f800001u; n0 = 0x7f800000u; }
  else if (strcmp(f, "atanh") == 0) { fun = mpfr_atanh; s0 = 0x39800000u; n0 = 0x3f800000u; }
  else { fprintf(stderr, "unknown function %s\n", f); return 2; }
  cell_k = strtoul(argv[2], 0, 10);
  cell_m = strtol(argv[3], 0, 10);
  nchunk = (n0 - s0 + CHUNK - 1) / CHUNK;
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN %sfCellNear\n", f);
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].n, i + 1 < nfound ? "," : "");
  printf("-- END %sfCellNear\n", f);
  return 0;
}
