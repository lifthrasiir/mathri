/*
 * The table-maker's-dilemma fact behind the CellPoly program of the binary32 expm1
 * (`Mathri.TMD.expm1f_cell` in `Mathri/Expm1/F32/CR/TMD.lean`), on the grid of binary32 values
 * and midpoints (the 25-bit grid, whose n-th point is `Mathri.F32.g25 n`), decided with MPFR
 * (expm1 enclosed in [lo, hi] at 128 bits, directed roundings).
 *
 * The enumerated words are those of 2^-25 <= x < 0x1.62e43p6 (0x33000000 to 0x42b17218,
 * exclusive: below, the program has its own path; above, e^x - 1 >= 2^128) and of
 * -18 < x <= -2^-25 (0xb3000000 to 0xc1900000, exclusive: from -18 down, the program returns a
 * constant). The cell is that of |expm1 x|. x is listed with n exactly when some point of the grid
 * lies within b = K·2^-M·|F| of |F|, and |F| lies strictly between the points n and n + 1:
 *
 *   cc -O2 -o gen_expm1f_cell tools/tmd/gen_expm1f_cell.c -lmpfr -lgmp -lpthread
 *   ./gen_expm1f_cell 1 48 | diff - <(sed -n "/^-- BEGIN expm1fCellNear/,/^-- END expm1fCellNear/p" \
 *     Mathri/Expm1/F32/CR/TMD.lean)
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

typedef struct { uint32_t x, y; } entry;

static unsigned long cell_k;
static long cell_m;
/* the enumerated words: [s0, n0) and [s1, n1) */
static const uint32_t s0 = 0x33000000u, n0 = 0x42b17218u, s1 = 0xb3000000u, n1 = 0xc1900000u;
static uint32_t nchunk0, nchunk;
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

static void one(uint32_t u, mpfr_t x, mpfr_t lo, mpfr_t hi, mpfr_t b, mpfr_t t) {
  float xf;
  memcpy(&xf, &u, 4);
  mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
  if (u >> 31) {
    /* |F| = -expm1(x): lo = -RU(expm1 x), hi = -RD(expm1 x) */
    if (mpfr_expm1(hi, x, MPFR_RNDD) == 0) { fprintf(stderr, "exact F at 0x%08x\n", u); exit(1); }
    mpfr_expm1(lo, x, MPFR_RNDU);
    mpfr_neg(lo, lo, MPFR_RNDN);
    mpfr_neg(hi, hi, MPFR_RNDN);
  } else {
    if (mpfr_expm1(lo, x, MPFR_RNDD) == 0) { fprintf(stderr, "exact F at 0x%08x\n", u); exit(1); }
    mpfr_expm1(hi, x, MPFR_RNDU);
  }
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
    found[nfound].y = n;
    nfound++;
    pthread_mutex_unlock(&mu);
  }
}

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, b, t;
  mpfr_inits2(128, x, lo, hi, b, t, (mpfr_ptr)0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= nchunk) break;
    uint32_t s = ci < nchunk0 ? s0 : s1, e = ci < nchunk0 ? n0 : n1;
    uint32_t c = ci < nchunk0 ? ci : ci - nchunk0;
    for (uint64_t k = (uint64_t)c * CHUNK; k < (uint64_t)(c + 1) * CHUNK; k++)
      if (s + k < e) one(s + (uint32_t)k, x, lo, hi, b, t);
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
  if (argc != 3) {
    fprintf(stderr, "usage: %s K M\n", argv[0]);
    return 2;
  }
  cell_k = strtoul(argv[1], 0, 10);
  cell_m = strtol(argv[2], 0, 10);
  nchunk0 = (uint32_t)(((uint64_t)(n0 - s0) + CHUNK - 1) / CHUNK);
  nchunk = nchunk0 + (uint32_t)(((uint64_t)(n1 - s1) + CHUNK - 1) / CHUNK);
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN expm1fCellNear\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END expm1fCellNear\n");
  return 0;
}
