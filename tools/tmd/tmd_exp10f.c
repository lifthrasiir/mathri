/*
 * The table-maker's-dilemma fact behind `mathri_exp10f_cr` (`Mathri.TMD.exp10f_cell`), decided for
 * every finite binary32 x with -150·log10 2 < x < 128·log10 2 and 2^-27 <= |x| with MPFR (10^x
 * enclosed in [lo, hi] at 128 bits, directed roundings), on the grid of binary32 values and
 * midpoints (the 25-bit grid, whose n-th point is `Mathri.F32.g25 n`): x is listed in
 * `exp10fCellNear` with n exactly when some point of the grid lies within b = K·2^-M·10^x of 10^x,
 * and 10^x lies strictly between the points n and n + 1. The integers 1 ≤ x ≤ 10, where 10^x is a
 * binary32, are left out (the program returns them exactly); 10^x is on the grid nowhere else
 * (the tool exits if it finds such an x: "cell not decided").
 *
 *   cc -O2 -o tmd_exp10f tools/tmd/tmd_exp10f.c -lmpfr -lgmp -lpthread
 *   ./tmd_exp10f cell 1 49 | diff - <(sed -n '/^-- BEGIN exp10fCellNear/,/^-- END exp10fCellNear/p' Mathri/Exp10/F32/CR/TMD.lean)
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NT 10
#define MAXE 4096
#define PLO 0x32000000u /* 2^-27 */
#define PHI 0x421a209bu /* 0x1.344136p5, the least binary32 above 128·log10 2 */
#define NLO 0xb2000000u /* -2^-27 */
#define NHI 0xc2349e36u /* -0x1.693c6cp5, the greatest binary32 below -150·log10 2 */
#define CHUNK (1u << 16)
#define PCH ((PHI - PLO + CHUNK - 1) / CHUNK)
#define NCHUNK (PCH + (NHI - NLO + CHUNK - 1) / CHUNK)

typedef struct { uint32_t x, y; } entry;

static unsigned long cell_k = 0;
static long cell_m = 0;
static uint32_t next_chunk = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

/* The index n of the greatest point of the 25-bit grid at or below v > 0, with *on set when v is
 * that point; t is scratch. */
static uint32_t idx25(mpfr_t v, mpfr_t t, int *on) {
  float w = mpfr_get_flt(v, MPFR_RNDD);
  uint32_t u = f2u(w);
  if (u >= 0x7f7fffffu) { fprintf(stderr, "beyond the grid\n"); exit(1); }
  float w1 = nextafterf(w, 2 * w + 1);
  mpfr_set_flt(t, w, MPFR_RNDN);
  mpfr_add_d(t, t, (double)w1, MPFR_RNDN);
  mpfr_div_2ui(t, t, 1, MPFR_RNDN);
  int c = mpfr_cmp(v, t);
  *on = c == 0 || mpfr_cmp_d(v, (double)w) == 0;
  return 2 * u + (c >= 0);
}

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, b, t;
  mpfr_inits2(128, x, lo, hi, b, t, (mpfr_ptr)0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= NCHUNK) break;
    uint32_t c, e;
    if (ci < PCH) { c = PLO + ci * CHUNK; e = PHI - c > CHUNK ? c + CHUNK : PHI; }
    else { c = NLO + (ci - PCH) * CHUNK; e = NHI - c > CHUNK ? c + CHUNK : NHI; }
    for (uint32_t u = c; u < e; u++) {
      float xf; memcpy(&xf, &u, 4);
      if (xf >= 1 && xf <= 10 && xf == (float)(int)xf) continue; /* 10^x exact */
      mpfr_set_flt(x, xf, MPFR_RNDN);
      mpfr_exp10(lo, x, MPFR_RNDD); /* exact for the integers up to 38, none on the grid */
      mpfr_exp10(hi, x, MPFR_RNDU);
      mpfr_mul_ui(b, hi, cell_k, MPFR_RNDU);
      mpfr_mul_2si(b, b, -cell_m, MPFR_RNDU);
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
  if (!(argc == 4 && strcmp(argv[1], "cell") == 0)) { fprintf(stderr, "usage: tmd_exp10f cell K M\n"); return 2; }
  cell_k = strtoul(argv[2], 0, 10); cell_m = strtol(argv[3], 0, 10);
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN exp10fCellNear\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END exp10fCellNear\n");
  return 0;
}
