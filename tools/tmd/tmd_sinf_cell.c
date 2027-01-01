/*
 * The table-maker's-dilemma facts behind the CellPoly programs of the binary32 sin, cos and tan
 * (`Mathri.TMD.sinf_cell`, `cosf_cell`, `tanf_cell`; docs/cellpoly.md), decided with MPFR for every
 * positive finite binary32 x >= 2^-12 (f(x) enclosed in [lo, hi] at 128 bits, directed roundings).
 * Negative inputs follow by parity: |f(-x)| = |f(x)|.
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within
 * b = K·2^-M·|f(x)| of |f(x)|, and |f(x)| lies strictly between the points n and n + 1. Every
 * unlisted x has |f(x)| ± b strictly inside one cell. f(x) is never 0 nor on the grid (π is
 * irrational, and sin, cos and tan of a nonzero rational are transcendental).
 *
 *   cc -O2 -o tmd_sinf_cell tools/tmd/tmd_sinf_cell.c -lmpfr -lgmp -lpthread
 *   ./tmd_sinf_cell sinf K M | diff - <(sed -n '/^-- BEGIN sinfCellNear/,/^-- END sinfCellNear/p' \
 *       Mathri/Sin/F32/CR/CellPoly/TMD.lean)
 *
 * and the same with `cosf` (Mathri/Cos/F32/CR/CellPoly/TMD.lean, cosfCellNear) and `tanf`
 * (Mathri/Tan/F32/CR/CellPoly/TMD.lean, tanfCellNear). The threads: $TMD_THREADS (default 8).
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define LO 0x39800000u /* 2^-12 */
#define HI 0x7f800000u /* +inf */
#define CHUNK (1u << 16)
#define MAXE 65536

typedef struct { uint32_t x, n; } entry;

static int (*fn)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
static unsigned long cell_k;
static long cell_m;

/* The index n of the greatest point of the 25-bit grid at or below v > 0, with *on set when v is
 * that point; t is scratch. Exits if v is not below the largest finite binary32. */
static uint32_t idx25(mpfr_t v, mpfr_t t, int *on) {
  float w = mpfr_get_flt(v, MPFR_RNDD);
  uint32_t u;
  memcpy(&u, &w, 4);
  if (u >= 0x7f7fffffu) { fprintf(stderr, "beyond the grid\n"); exit(1); }
  float w1 = nextafterf(w, INFINITY);
  /* t = (w + w1)/2, exact at 128 bits */
  mpfr_set_flt(t, w, MPFR_RNDN);
  mpfr_add_d(t, t, (double)w1, MPFR_RNDN);
  mpfr_div_2ui(t, t, 1, MPFR_RNDN);
  int c = mpfr_cmp(v, t);
  *on = c == 0 || mpfr_cmp_d(v, (double)w) == 0;
  return 2 * u + (c >= 0);
}

static uint32_t next_chunk = LO;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, b, t;
  mpfr_inits2(128, x, lo, hi, b, t, (mpfr_ptr)0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t c = next_chunk;
    if (c < HI) next_chunk = HI - c > CHUNK ? c + CHUNK : HI;
    pthread_mutex_unlock(&mu);
    if (c >= HI) break;
    uint32_t e = HI - c > CHUNK ? c + CHUNK : HI;
    for (uint32_t u = c; u < e; u++) {
      float xf;
      memcpy(&xf, &u, 4);
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      /* [lo, hi] encloses |f(x)|: f(x) has one sign, which the two directed results share */
      if (fn(lo, x, MPFR_RNDD) == 0) { fprintf(stderr, "exact at 0x%08x\n", u); exit(1); }
      fn(hi, x, MPFR_RNDU);
      if (mpfr_sgn(lo) != mpfr_sgn(hi) || mpfr_sgn(lo) == 0) {
        fprintf(stderr, "sign not decided at 0x%08x\n", u); exit(1);
      }
      if (mpfr_sgn(lo) < 0) {
        mpfr_neg(t, lo, MPFR_RNDN);
        mpfr_neg(lo, hi, MPFR_RNDN);
        mpfr_set(hi, t, MPFR_RNDN);
      }
      mpfr_mul_ui(b, hi, cell_k, MPFR_RNDU);
      mpfr_mul_2si(b, b, -cell_m, MPFR_RNDU);
      int on1, on2, on3, on4;
      uint32_t n = idx25(lo, t, &on1);
      if (idx25(hi, t, &on2) != n || on1 || on2) {
        fprintf(stderr, "cell not decided at 0x%08x\n", u); exit(1);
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
  mpfr_clears(x, lo, hi, b, t, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(int argc, char **argv) {
  if (argc != 4) {
    fprintf(stderr, "usage: tmd_sinf_cell sinf|cosf|tanf K M\n");
    return 2;
  }
  const char *f = argv[1];
  if (strcmp(f, "sinf") == 0) fn = mpfr_sin;
  else if (strcmp(f, "cosf") == 0) fn = mpfr_cos;
  else if (strcmp(f, "tanf") == 0) fn = mpfr_tan;
  else { fprintf(stderr, "unknown function %s\n", f); return 2; }
  cell_k = strtoul(argv[2], 0, 10);
  cell_m = strtol(argv[3], 0, 10);
  const char *env = getenv("TMD_THREADS");
  int nt = env ? atoi(env) : 8;
  if (nt < 1 || nt > 256) nt = 8;
  pthread_t th[256];
  for (int i = 0; i < nt; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < nt; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  char list[32];
  snprintf(list, sizeof list, "%.4sCellNear", f);
  printf("-- BEGIN %s\n", list);
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].n, i + 1 < nfound ? "," : "");
  printf("-- END %s\n", list);
  return 0;
}
