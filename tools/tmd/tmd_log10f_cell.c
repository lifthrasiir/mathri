/*
 * The table-maker's-dilemma facts behind the one-polynomial binary32 logarithms
 * (`mathri_log2f_cr` and `mathri_logf_cr`, docs/cellpoly.md), decided with MPFR for every positive
 * finite binary32 x (f(x) enclosed in [lo, hi] at 128 bits, directed roundings).
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within the margin
 * b(x) of |f(x)|, and |f(x)| lies strictly between the points n and n + 1. The margin is
 * b(x) = 2^-N·|f(x)| when |x - 1| < 1/32 and 2^-F·|f(x)| otherwise. Left out: the inputs with an
 * exact f(x), the powers of two for log2f (an integer) and 1 for logf (zero).
 *
 *   cc -O2 -o tmd_log2f_cell tools/tmd/tmd_log2f_cell.c -lmpfr -lgmp -lpthread
 *   ./tmd_log2f_cell log2f 48 50 | diff - <(sed -n '/^-- BEGIN log2fCellNear/,/^-- END log2fCellNear/p' Mathri/Log2/F32/CR/CellPoly/TMD.lean)
 *   ./tmd_log2f_cell logf 48 50 | diff - <(sed -n '/^-- BEGIN logfCellNear/,/^-- END logfCellNear/p' Mathri/Log/F32/CR/CellPoly/TMD.lean)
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
#define PHI 0x7f800000u /* +inf: the words 1 .. PHI - 1 */
#define CHUNK (1u << 16)
#define NCHUNK ((PHI + CHUNK - 1) / CHUNK)

typedef struct { uint32_t x, y; } entry;

static int base2 = 0, base10 = 0;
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

static int is_pow10(float x) {
  float p = 10.0f;
  for (int k = 1; k <= 10; k++, p *= 10.0f)
    if (x == p) return 1;
  return 0;
}

static uint32_t next_chunk = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, b, t;
  mpfr_inits2(128, x, lo, hi, b, t, (mpfr_ptr)0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= NCHUNK) break;
    uint32_t c = ci * CHUNK, e = c + CHUNK < PHI ? c + CHUNK : PHI;
    for (uint32_t u = c ? c : 1; u < e; u++) {
      float xf; memcpy(&xf, &u, 4);
      if (!base2 && xf == 1.0f) continue;
      if (base10 && is_pow10(xf)) continue; /* exact: log10 10^k = k */
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      int neg = xf < 1.0f;
      /* |f(x)| in [lo, hi] */
      int ex = base2 ? mpfr_log2(lo, x, neg ? MPFR_RNDU : MPFR_RNDD) : base10 ? mpfr_log10(lo, x, neg ? MPFR_RNDU : MPFR_RNDD) : mpfr_log(lo, x, neg ? MPFR_RNDU : MPFR_RNDD);
      if (ex == 0) {
        if (base2) continue; /* a power of two */
        fprintf(stderr, "exact log at 0x%08x\n", u); exit(1);
      }
      if (base2) mpfr_log2(hi, x, neg ? MPFR_RNDD : MPFR_RNDU); else if (base10) mpfr_log10(hi, x, neg ? MPFR_RNDD : MPFR_RNDU); else mpfr_log(hi, x, neg ? MPFR_RNDD : MPFR_RNDU);
      mpfr_abs(lo, lo, MPFR_RNDN);
      mpfr_abs(hi, hi, MPFR_RNDN);
      long m = fabs((double)xf - 1.0) < 1.0 / 32 ? near_m : far_m;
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
  if (argc != 4 || (strcmp(argv[1], "log2f") && strcmp(argv[1], "logf") && strcmp(argv[1], "log10f"))) {
    fprintf(stderr, "usage: tmd_log10f_cell log2f|logf|log10f N F\n"); return 2;
  }
  base2 = strcmp(argv[1], "log2f") == 0;
  base10 = strcmp(argv[1], "log10f") == 0;
  near_m = strtol(argv[2], 0, 10);
  far_m = strtol(argv[3], 0, 10);
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  const char *list = base2 ? "log2fCellNear" : base10 ? "log10fCellNear" : "logfCellNear";
  printf("-- BEGIN %s\n", list);
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END %s\n", list);
  return 0;
}
