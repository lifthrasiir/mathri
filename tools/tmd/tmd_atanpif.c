/*
 * The table-maker's-dilemma facts behind `mathri_atanpif_cr`, `mathri_asinpif_cr` and
 * `mathri_acospif_cr` (docs/atanpif.md), decided with MPFR on the grid of binary32 values and
 * midpoints (the 25-bit grid, whose n-th point is `Mathri.F32.g25 n`):
 *
 *   tmd_atanpif atanpif K M   every binary32 x with 0 < x < 2^25 but x = 1 (atanpi is odd: the
 *                             positive inputs only; atanpi(1) = 1/4), `Mathri.TMD.atanpif_cell`
 *   tmd_atanpif asinpif K M   every binary32 x with 0 < x < 1 (odd), `asinpif_cell`
 *   tmd_atanpif acospif K M   every binary32 x with 2^-25 ≤ |x| < 1, both signs, `acospif_cell`
 *
 * x is listed with n exactly when some point of the grid lies within b = K·2^-M·f(x) of f(x),
 * where f(x) lies strictly between the points n and n + 1. A filter first: CORE-MATH's correctly
 * rounded binary64 `cr_atanpi` (`cr_asinpi`, `cr_acospi`) gives d within 2^-53·|f(x)| of f(x), so
 * an x whose d is farther than b + 2^-48·d from the grid needs no more; the others are decided
 * with MPFR (f(x) enclosed at 128 bits by directed roundings). Progress goes to stderr.
 *
 *   CM=../core-math/src/binary64
 *   cc -O2 -o tmd_atanpif tools/tmd/tmd_atanpif.c $CM/atanpi/atanpi.c $CM/asinpi/asinpi.c \
 *     $CM/acospi/acospi.c -lmpfr -lgmp -lpthread -lm
 *   ./tmd_atanpif atanpif 1 49 | diff - <(sed -n '/^-- BEGIN atanpifCellNear$/,/^-- END atanpifCellNear$/p' Mathri/Atanpi/F32/CR/TMD.lean)
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

double cr_atanpi(double);
double cr_asinpi(double);
double cr_acospi(double);

#ifndef NT
#define NT 8
#endif
#define MAXE 65536
#define CHUNK (1u << 16)

typedef struct { uint32_t x, y; } entry;

static int func = 0; /* 0: atanpif, 1: asinpif, 2: acospif */
static uint32_t wlo[2], whi[2]; /* the words [wlo, whi), one or two ranges */
static int nrange = 1;
static uint32_t skip = 0xffffffffu; /* a word left out (an exact value) */
static unsigned long cell_k = 0;
static long cell_m = 0;
static double rel = 0; /* K·2^-M + 2^-48 */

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

static int fval(mpfr_t r, mpfr_t x, mpfr_rnd_t rnd) {
  switch (func) {
  case 1: return mpfr_asinpi(r, x, rnd);
  case 2: return mpfr_acospi(r, x, rnd);
  default: return mpfr_atanpi(r, x, rnd);
  }
}

static double dval(double x) {
  switch (func) {
  case 1: return cr_asinpi(x);
  case 2: return cr_acospi(x);
  default: return cr_atanpi(x);
  }
}

/* Whether the double d > 0, within 2^-53·d of f(x), shows f(x) ± b inside one cell: the points of
 * the grid around d are exact doubles. */
static int far_from_grid(double d) {
  float w = (float)d; /* nearest; the grid points around d are w's neighbours and midpoints */
  float wd = nextafterf(w, 0), wu = nextafterf(w, INFINITY);
  double g[5] = {(double)wd, ((double)wd + (double)w) / 2, (double)w,
                 ((double)w + (double)wu) / 2, (double)wu};
  double r = d * rel;
  for (int i = 0; i < 5; i++)
    if (fabs(d - g[i]) <= r) return 0;
  return d - r > g[0] && d + r < g[4];
}

static uint32_t next_chunk = 0, nchunk, nchunk0, done_chunk = 0;
static unsigned long nmpfr = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;
static time_t t0, tlast;

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, b, t;
  mpfr_inits2(128, x, lo, hi, b, t, (mpfr_ptr)0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= nchunk) break;
    int r = ci >= nchunk0;
    if (r) ci -= nchunk0;
    uint32_t c = wlo[r] + ci * CHUNK, e = whi[r] - c > CHUNK ? c + CHUNK : whi[r];
    unsigned long nm = 0;
    for (uint32_t u = c; u < e; u++) {
      if (u == skip) continue;
      float xf;
      memcpy(&xf, &u, 4);
      if (far_from_grid(dval((double)xf))) continue;
      nm++;
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      if (fval(lo, x, MPFR_RNDD) == 0) { fprintf(stderr, "exact f(x) at 0x%08x\n", u); exit(1); }
      fval(hi, x, MPFR_RNDU);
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
    pthread_mutex_lock(&mu);
    nmpfr += nm;
    done_chunk++;
    time_t now = time(0);
    if (now - tlast >= 30) {
      tlast = now;
      fprintf(stderr, "%.1f%% done, %lds, %lu by MPFR, %d listed\n", 100.0 * done_chunk / nchunk,
              (long)(now - t0), nmpfr, nfound);
    }
    pthread_mutex_unlock(&mu);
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
  const char *list;
  if (argc == 4 && strcmp(argv[1], "atanpif") == 0) {
    func = 0; wlo[0] = 0x00000001u; whi[0] = 0x4c000000u; skip = 0x3f800000u;
    list = "atanpifCellNear";
  } else if (argc == 4 && strcmp(argv[1], "asinpif") == 0) {
    func = 1; wlo[0] = 0x00000001u; whi[0] = 0x3f800000u; list = "asinpifCellNear";
  } else if (argc == 4 && strcmp(argv[1], "acospif") == 0) {
    func = 2; nrange = 2; list = "acospifCellNear";
    wlo[0] = 0x33000000u; whi[0] = 0x3f800000u; wlo[1] = 0xb3000000u; whi[1] = 0xbf800000u;
  } else {
    fprintf(stderr, "usage: tmd_atanpif atanpif|asinpif|acospif K M\n");
    return 2;
  }
  cell_k = strtoul(argv[2], 0, 10);
  cell_m = strtol(argv[3], 0, 10);
  rel = ldexp((double)cell_k, -(int)cell_m) + ldexp(1, -48);
  nchunk0 = (whi[0] - wlo[0] + CHUNK - 1) / CHUNK;
  nchunk = nchunk0 + (nrange == 2 ? (whi[1] - wlo[1] + CHUNK - 1) / CHUNK : 0);
  t0 = tlast = time(0);
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  fprintf(stderr, "done, %lds, %lu by MPFR, %d listed\n", (long)(time(0) - t0), nmpfr, nfound);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN %s\n", list);
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END %s\n", list);
  return 0;
}
