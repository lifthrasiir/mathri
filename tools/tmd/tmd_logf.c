/*
 * The table-maker's-dilemma fact behind the binary32 natural logarithm's interval version, decided
 * for every finite binary32 x > 0 with MPFR (log x enclosed in [lo, hi] at 128 bits, directed
 * roundings).
 *
 * With the argument `in` it decides the strict fact behind `mathri_logf_in`
 * (`Mathri.TMD.logf_in_tmd`, tools/tmd/tmd_in.h): x is listed in `logfInHard` with the words of RD(log
 * x) and RU(log x) exactly when some binary32 lies within b = c·2^-53·|log x| of log x, where c = 9
 * when |x - 1| < 1/32 and c = 4 otherwise (the error bound of the binary64 kernel,
 * `Mathri.TMD.logfB`; log x itself, where it is one: then RD = RU):
 *
 *   cc -O2 -o tmd_logf tools/tmd/tmd_logf.c -lmpfr -lgmp -lpthread
 *   ./tmd_logf in | diff - <(sed -n '/^-- BEGIN logfInHard/,/^-- END logfInHard/p' Mathri/Log/F32/IN/TMD.lean)
 */
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "tmd_in.h"

#define NT 16
#define MAXE 4096
#define PHI 0x7f800000u /* the positive finite words are 1 .. PHI - 1 */
#define CHUNK (1u << 16)
#define NCHUNK (PHI / CHUNK)

typedef struct { uint32_t x, y, z; } entry;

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
    for (uint32_t u = ci * CHUNK; u < (ci + 1) * CHUNK; u++) {
      if (u == 0) continue;
      float xf; memcpy(&xf, &u, 4);
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      mpfr_log(lo, x, MPFR_RNDD);
      mpfr_log(hi, x, MPFR_RNDU);
      /* b = c·2^-53·max(|lo|, |hi|), rounded up; c = 9 when |x - 1| < 1/32, else 4 */
      mpfr_abs(b, lo, MPFR_RNDU);
      mpfr_abs(t, hi, MPFR_RNDU);
      if (mpfr_cmp(t, b) > 0) mpfr_set(b, t, MPFR_RNDU);
      mpfr_sub_ui(t, x, 1, MPFR_RNDN);
      mpfr_abs(t, t, MPFR_RNDN);
      int near = mpfr_cmp_d(t, 0x1p-5) < 0;
      mpfr_mul_ui(b, b, near ? 9 : 4, MPFR_RNDU);
      mpfr_mul_2si(b, b, -53, MPFR_RNDU);
      uint32_t rd, ru;
      if (in_hard(lo, hi, mpfr_equal_p(lo, hi), b, t, u, &rd, &ru)) {
        pthread_mutex_lock(&mu);
        if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
        found[nfound].x = u; found[nfound].y = rd; found[nfound].z = ru; nfound++;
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
  if (argc != 2 || strcmp(argv[1], "in") != 0) { fprintf(stderr, "usage: tmd_logf in\n"); return 2; }
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN logfInHard\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, 0x%08x, 0x%08x)%s\n", found[i].x, found[i].y, found[i].z, i + 1 < nfound ? "," : "");
  printf("-- END logfInHard\n");
  return 0;
}
