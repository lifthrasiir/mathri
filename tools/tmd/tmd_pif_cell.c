/*
 * The table-maker's-dilemma facts behind the one-polynomial binary32 sinpi, cospi and tanpi
 * (`Mathri.TMD.sinpif_cell`, `cospif_cell` and `tanpif_cell` in
 * Mathri/Pi/F32/CR/CellPoly/TMD.lean; docs/pif.md, "CellPoly"), decided with MPFR on the grid of
 * binary32 values and midpoints (the 25-bit grid, whose n-th point is `Mathri.F32.g25 n`).
 *
 * For every positive binary32 a of the domain (FN = sinpif: a < 2^22, a not a multiple of 1/2;
 * cospif: 2^-14 <= a < 2^22, a not a multiple of 1/2; tanpif: a < 2^21, a not a multiple of 1/4),
 * a is listed with n exactly when some point of the grid lies within b = K·2^-M·|f(a)| of |f(a)|,
 * and |f(a)| lies strictly between the points n and n + 1. |f(a)| is enclosed at 128 bits with
 * directed roundings, b is rounded up, and a cell that the enclosure does not decide stops the
 * program. The list is printed in the syntax of the axiom's file, so the audit is
 *
 *   cc -O2 -o tmd_pif_cell tools/tmd/tmd_pif_cell.c -lmpfr -lgmp -lpthread -lm
 *   ./tmd_pif_cell FN K M | diff - <(sed -n '/^-- BEGIN FNCellNear/,/^-- END FNCellNear/p' Mathri/Pi/F32/CR/CellPoly/TMD.lean)
 *
 * (FN: K M = sinpif 1 49, cospif 1 49, tanpif 1 47.) The inputs of the other sign have the same
 * |f|; the axiom is stated on |x|.
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NT 16
#define MAXE 65536
#define CHUNK (1u << 16)

typedef struct { uint32_t x, y; } entry;
enum { SIN, COS, TAN };

static int fn;
static unsigned long cell_k;
static long cell_m;
static uint32_t lo_w, hi_w;
static uint32_t next_chunk;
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

/* Whether 2^q·a is an integer. */
static int mult(float a, int q) {
  double t = ldexp((double)a, q);
  return t == floor(t);
}

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, b, t;
  mpfr_inits2(128, x, lo, hi, b, t, (mpfr_ptr)0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t c = next_chunk;
    if (c < hi_w) next_chunk = hi_w - c > CHUNK ? c + CHUNK : hi_w;
    pthread_mutex_unlock(&mu);
    if (c >= hi_w) break;
    uint32_t e = hi_w - c > CHUNK ? c + CHUNK : hi_w;
    for (uint32_t u = c; u < e; u++) {
      float af;
      memcpy(&af, &u, 4);
      if (mult(af, fn == TAN ? 2 : 1)) continue;
      mpfr_set_flt(x, af, MPFR_RNDN); /* exact */
      int s1, s2;
      if (fn == SIN) {
        mpfr_sinpi(lo, x, MPFR_RNDD);
        mpfr_sinpi(hi, x, MPFR_RNDU);
      } else if (fn == COS) {
        mpfr_cospi(lo, x, MPFR_RNDD);
        mpfr_cospi(hi, x, MPFR_RNDU);
      } else {
        mpfr_tanpi(lo, x, MPFR_RNDD);
        mpfr_tanpi(hi, x, MPFR_RNDU);
      }
      s1 = mpfr_sgn(lo);
      s2 = mpfr_sgn(hi);
      if (s1 != s2 || s1 == 0) { fprintf(stderr, "f(a) not enclosed away from 0 at 0x%08x\n", u); exit(1); }
      if (s1 < 0) {
        /* [lo, hi] <- [-hi, -lo], an enclosure of |f(a)| */
        mpfr_neg(t, lo, MPFR_RNDN);
        mpfr_neg(lo, hi, MPFR_RNDN);
        mpfr_set(hi, t, MPFR_RNDN);
      }
      mpfr_mul_ui(b, hi, cell_k, MPFR_RNDU);
      mpfr_mul_2si(b, b, -cell_m, MPFR_RNDU);
      int on1, on2, on3, on4;
      uint32_t n = idx25(lo, t, &on1);
      if (idx25(hi, t, &on2) != n || on1 || on2) { fprintf(stderr, "cell not decided at 0x%08x\n", u); exit(1); }
      mpfr_sub(lo, lo, b, MPFR_RNDD);
      mpfr_add(hi, hi, b, MPFR_RNDU);
      if (mpfr_sgn(lo) <= 0 || idx25(lo, t, &on3) != n || on3 || idx25(hi, t, &on4) != n || on4) {
        pthread_mutex_lock(&mu);
        if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
        found[nfound].x = u;
        found[nfound].y = n;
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
  const char *name = argc > 1 ? argv[1] : "";
  if (!strcmp(name, "sinpif")) { fn = SIN; lo_w = 1; hi_w = 0x4a800000u; }
  else if (!strcmp(name, "cospif")) { fn = COS; lo_w = 0x38800000u; hi_w = 0x4a800000u; }
  else if (!strcmp(name, "tanpif")) { fn = TAN; lo_w = 1; hi_w = 0x4a000000u; }
  else fn = -1;
  if (fn < 0 || argc != 4) { fprintf(stderr, "usage: %s sinpif|cospif|tanpif K M\n", argv[0]); return 2; }
  cell_k = strtoul(argv[2], 0, 10);
  cell_m = strtol(argv[3], 0, 10);
  next_chunk = lo_w;
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN %sCellNear\n", name);
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END %sCellNear\n", name);
  return 0;
}
