/*
 * The table-maker's-dilemma facts behind the interval versions of the binary32 atan, asin and acos,
 * decided with MPFR (F enclosed in [lo, hi] at 128 bits, directed roundings).
 *
 * With the second argument `in` it decides the strict fact behind `mathri_<f>f_in`
 * (`Mathri.TMD.<f>f_in_tmd`, tools/tmd/tmd_in.h): x is listed in `<f>fInHard` with the words of RD(F)
 * and RU(F) exactly when some binary32 lies within b + 2^-150 of F, b = 12·2^-53·|F| (the error
 * bound of the binary64 kernels, `Mathri.TMD.atanfB`). The enumerated words: atan the finite x ≥ +0
 * (0 .. 0x7f7fffff), asin +0 ≤ x ≤ 1 (0 .. 0x3f800000), acos -1 ≤ x ≤ 1 (0 .. 0x3f800000 and
 * 0x80000000 .. 0xbf800000). Left out are the inputs with a path of their own: atan and asin below
 * 2^-12 (F lies strictly between x and a neighbour), acos at 1 (F = 0). No axiom rests on the fact
 * for atan:
 *
 *   cc -O2 -o tmd_atanf tools/tmd/tmd_atanf.c -lmpfr -lgmp -lpthread
 *   for f in asin acos; do
 *     ./tmd_atanf $f in | diff - <(sed -n "/^-- BEGIN ${f}fInHard/,/^-- END ${f}fInHard/p" \
 *       Mathri/Atan/F32/IN/TMD.lean)
 *   done
 */
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "tmd_in.h"

#define NT 10
#define MAXE 100000
#define CHUNK (1u << 16)

typedef struct { uint32_t x, y, z; } entry;
typedef int (*mfun)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);

static mfun fun;
static int is_acos;
/* the enumerated words: [0, n0) and [0x80000000, 0x80000000 + n1) */
static uint32_t n0, n1, nchunk;
static uint32_t next_chunk = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

static void one(uint32_t u, mpfr_t x, mpfr_t lo, mpfr_t hi, mpfr_t b, mpfr_t t) {
  float xf; memcpy(&xf, &u, 4);
  mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
  fun(lo, x, MPFR_RNDD);
  fun(hi, x, MPFR_RNDU);
  mpfr_abs(b, lo, MPFR_RNDU);
  mpfr_abs(t, hi, MPFR_RNDU);
  if (mpfr_cmp(t, b) > 0) mpfr_set(b, t, MPFR_RNDU);
  mpfr_mul_ui(b, b, 12, MPFR_RNDU);
  mpfr_mul_2si(b, b, -53, MPFR_RNDU);
  uint32_t rd, ru;
  if (is_acos ? u == 0x3f800000u : u < 0x39800000u) return;
  mpfr_set_ui_2exp(t, 1, -150, MPFR_RNDN);
  mpfr_add(b, b, t, MPFR_RNDU);
  if (in_hard(lo, hi, 0, b, t, u, &rd, &ru)) {
    pthread_mutex_lock(&mu);
    if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
    found[nfound].x = u; found[nfound].y = rd; found[nfound].z = ru; nfound++;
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
    for (uint64_t k = (uint64_t)ci * CHUNK; k < (uint64_t)(ci + 1) * CHUNK; k++) {
      if (k < n0) one((uint32_t)k, x, lo, hi, b, t);
      else if (k - n0 < n1) one(0x80000000u + (uint32_t)(k - n0), x, lo, hi, b, t);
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
  if (!strcmp(name, "atan")) { fun = mpfr_atan; n0 = 0x7f800000u; n1 = 0; }
  else if (!strcmp(name, "asin")) { fun = mpfr_asin; n0 = 0x3f800001u; n1 = 0; }
  else if (!strcmp(name, "acos")) { fun = mpfr_acos; n0 = 0x3f800001u; n1 = 0x3f800001u; }
  else name = 0;
  if (!name || argc != 3 || strcmp(argv[2], "in")) {
    fprintf(stderr, "usage: %s atan|asin|acos in\n", argv[0]);
    return 2;
  }
  is_acos = fun == mpfr_acos;
  nchunk = (uint32_t)(((uint64_t)n0 + n1 + CHUNK - 1) / CHUNK);
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN %sfInHard\n", name);
  for (int i = 0; i < nfound; i++) {
    printf("  (0x%08x, 0x%08x, 0x%08x)", found[i].x, found[i].y, found[i].z);
    printf("%s\n", i + 1 < nfound ? "," : "");
  }
  printf("-- END %sfInHard\n", name);
  return 0;
}
