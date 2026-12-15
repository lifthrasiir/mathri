/*
 * The table-maker's-dilemma fact behind the correctly rounded binary32 exp (`Mathri.TMD.expf_tmd`).
 *
 * For every finite binary32 x with -150·log 2 < x < 128·log 2 the axiom `expf_tmd` states one of:
 *   - x is listed in `expfHard` with w, and RN(e^x) is the binary32 word w;
 *   - x is not listed, and RN(e^x - b) = RN(e^x + b) for b = 13·2^-55·e^x (the error bound of the
 *     binary64 evaluation of `mathri_expf_cr`).
 * RN is binary32 rounding to nearest, ties to even, with binary32's subnormals.
 *
 * This program decides both for each such x with MPFR: e^x is enclosed in [lo, hi] (128 bits,
 * directed roundings), b is rounded up, and x is listed exactly when RN(lo - b) != RN(hi + b), which
 * by monotonicity of RN covers the unlisted case. The listed value is MPFR's correctly rounded
 * e^x at 24 bits in binary32's exponent range. It prints the list in the syntax of
 * `Mathri/Exp/F32/CR/TMD.lean`, so the audit is
 *
 *   cc -O2 -o tmd_expf tools/tmd_expf.c -lmpfr -lgmp -lpthread
 *   ./tmd_expf | diff - <(sed -n '/^-- BEGIN expfHard/,/^-- END expfHard/p' Mathri/Exp/F32/CR/TMD.lean)
 *
 * With the argument `in` it decides instead the strict fact behind `mathri_expf_in`
 * (`Mathri.TMD.expf_in_tmd`, tools/tmd_in.h): x is listed in `expfInHard` with the words of
 * RD(e^x) and RU(e^x) exactly when some binary32 lies within b of e^x
 * (e^x itself, where it is one: then RD = RU), for
 * |x| ≥ 2^-24 (below, e^x is within b of 1, and `mathri_expf_in` takes its own path):
 *
 *   ./tmd_expf in | diff - <(sed -n '/^-- BEGIN expfInHard/,/^-- END expfInHard/p' Mathri/Exp/F32/IN/TMD.lean)
 *
 * With the arguments `cell K M` it decides the fact behind the CellPoly `mathri_expf_cr`
 * (`Mathri.TMD.expf_cell`), on the grid of binary32 values and midpoints (the 25-bit grid, whose
 * n-th point is `Mathri.F32.g25 n`), for 2^-26 <= |x|: x is listed in `expfCellNear` with n
 * exactly when some point of the grid lies within b = K·2^-M·e^x of e^x, and e^x lies strictly
 * between the points n and n + 1 (e^x is never on the grid: x != 0 is rational):
 *
 *   ./tmd_expf cell 1 49 | diff - <(sed -n '/^-- BEGIN expfCellNear/,/^-- END expfCellNear/p' Mathri/Exp/F32/CR/CellPoly/TMD.lean)
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "tmd_in.h"

#define NT 16
#define MAXE 4096
/* the words of the domain: +0 up to 0x1.62e42ep6 < 128·log 2, and -0 up to -0x1.9fe368p6 > -150·log 2 */
#define PHI 0x42b17218u /* 0x1.62e43p6, the least binary32 above 128·log 2 */
#define NLO 0x80000000u /* -0 */
#define NHI 0xc2cff1b5u /* -0x1.9fe36ap6, the greatest binary32 below -150·log 2 */
#define CHUNK (1u << 16)
#define NCHUNK ((PHI + CHUNK - 1) / CHUNK + (NHI - NLO + CHUNK - 1) / CHUNK)

typedef struct { uint32_t x, y, z; } entry;

static int in_mode = 0, cell_mode = 0;
static unsigned long cell_k = 0;
static long cell_m = 0;

static uint32_t next_chunk = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

/* The index n of the greatest point of the 25-bit grid at or below v > 0, with *on set when v is
 * that point; t is scratch. Exits if v is not below the largest finite binary32. */
static uint32_t idx25(mpfr_t v, mpfr_t t, int *on) {
  float w = mpfr_get_flt(v, MPFR_RNDD);
  uint32_t u = f2u(w);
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

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, b, t;
  mpfr_inits2(128, x, lo, hi, b, t, (mpfr_ptr)0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= NCHUNK) break;
    uint32_t pch = (PHI + CHUNK - 1) / CHUNK;
    uint32_t c, e;
    if (ci < pch) { c = ci * CHUNK; e = c + CHUNK < PHI ? c + CHUNK : PHI; }
    else { c = NLO + (ci - pch) * CHUNK; e = NHI - c > CHUNK ? c + CHUNK : NHI; }
    for (uint32_t u = c; u < e; u++) {
      float xf; memcpy(&xf, &u, 4);
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      if (cell_mode) {
        if ((u & 0x7fffffffu) < 0x32800000u) continue; /* |x| < 2^-26 */
        if (mpfr_exp(lo, x, MPFR_RNDD) == 0) { fprintf(stderr, "exact e^x at 0x%08x\n", u); exit(1); }
        mpfr_exp(hi, x, MPFR_RNDU);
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
        continue;
      }
      if (in_mode) {
        if ((u & 0x7fffffffu) < 0x33800000u) continue; /* |x| < 2^-24 */
        int ex = mpfr_exp(lo, x, MPFR_RNDD) == 0;
        if (ex) mpfr_set(hi, lo, MPFR_RNDN); else mpfr_exp(hi, x, MPFR_RNDU);
        mpfr_mul_ui(b, hi, 13, MPFR_RNDU);
        mpfr_mul_2si(b, b, -55, MPFR_RNDU);
        uint32_t rd, ru;
        if (in_hard(lo, hi, ex, b, t, u, &rd, &ru)) {
          pthread_mutex_lock(&mu);
          if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
          found[nfound].x = u; found[nfound].y = rd; found[nfound].z = ru; nfound++;
          pthread_mutex_unlock(&mu);
        }
        continue;
      }
      mpfr_exp(lo, x, MPFR_RNDD);
      mpfr_exp(hi, x, MPFR_RNDU);
      /* b = 13·2^-55·hi, rounded up */
      mpfr_mul_ui(b, hi, 13, MPFR_RNDU);
      mpfr_mul_2si(b, b, -55, MPFR_RNDU);
      mpfr_sub(lo, lo, b, MPFR_RNDD);
      mpfr_add(hi, hi, b, MPFR_RNDU);
      /* mpfr_get_flt rounds correctly to binary32, subnormals included */
      float rl = mpfr_get_flt(lo, MPFR_RNDN), rh = mpfr_get_flt(hi, MPFR_RNDN);
      if (f2u(rl) != f2u(rh)) {
        /* RN(e^x): both ends of the 128-bit enclosure round the same way */
        mpfr_exp(lo, x, MPFR_RNDD);
        mpfr_exp(hi, x, MPFR_RNDU);
        float yf = mpfr_get_flt(lo, MPFR_RNDN);
        if (f2u(yf) != f2u(mpfr_get_flt(hi, MPFR_RNDN))) {
          fprintf(stderr, "RN(e^x) not decided at 0x%08x\n", u); exit(1);
        }
        pthread_mutex_lock(&mu);
        if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
        found[nfound].x = u; found[nfound].y = f2u(yf); nfound++;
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
  in_mode = argc > 1 && strcmp(argv[1], "in") == 0;
  cell_mode = argc == 4 && strcmp(argv[1], "cell") == 0;
  if (cell_mode) { cell_k = strtoul(argv[2], 0, 10); cell_m = strtol(argv[3], 0, 10); }
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  const char *list = cell_mode ? "expfCellNear" : in_mode ? "expfInHard" : "expfHard";
  printf("-- BEGIN %s\n", list);
  for (int i = 0; i < nfound; i++) {
    if (in_mode)
      printf("  (0x%08x, 0x%08x, 0x%08x)%s\n", found[i].x, found[i].y, found[i].z, i + 1 < nfound ? "," : "");
    else if (cell_mode)
      printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
    else
      printf("  (0x%08x, 0x%08x)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  }
  printf("-- END %s\n", list);
  return 0;
}
