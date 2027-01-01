/*
 * The table-maker's-dilemma facts behind the correctly rounded binary32 sinh, cosh and tanh
 * (`Mathri.TMD.sinhf_tmd`, `coshf_tmd`, `tanhf_tmd` in `Mathri/Sinh/F32/CR/TMD.lean`).
 *
 * For every binary32 x of the enumerated set, with F the function at x, the axiom states one of:
 *   - x is listed with w, and RN(F) is the binary32 word w;
 *   - x is not listed, and RN(F - b) = RN(F + b) for b = c·2^-53·|F|, c the error bound of the
 *     function's binary64 kernel (Mathri/Sinh/F32/Kernel.lean): 28 for sinh, 6 for cosh (the
 *     kernel's 5, rounded up), 36 for tanh.
 * RN is binary32 rounding to nearest, ties to even. The programs work on |x| (sinh and tanh are odd,
 * cosh even), so the enumerated sets are words of x ≥ +0:
 *   sinh, cosh: 0 .. 0x42b2d4fc (above, |F| ≥ 2^128 and the programs return ±∞);
 *   tanh: 0 .. 0x411fffff (from 10 up, RN(tanh x) = 1 and the program returns it).
 *
 * F is enclosed in [lo, hi] by MPFR (128 bits, directed roundings), b is rounded up from the larger
 * of |lo| and |hi|, and x is listed exactly when RN(lo - b) != RN(hi + b), which by monotonicity of
 * RN covers the unlisted case. The listed value is MPFR's F correctly rounded to binary32. It prints
 * the list in the syntax of `Mathri/Sinh/F32/CR/TMD.lean`, so the audit is
 *
 *   cc -O2 -o tmd_sinhf tools/tmd/tmd_sinhf.c -lmpfr -lgmp -lpthread
 *   for f in sinh cosh tanh; do
 *     ./tmd_sinhf $f | diff - <(sed -n "/^-- BEGIN ${f}fHard/,/^-- END ${f}fHard/p" \
 *       Mathri/Sinh/F32/CR/TMD.lean)
 *   done
 *
 * With a second argument `in` it decides instead the strict fact behind `mathri_<f>f_in`
 * (`Mathri.TMD.<f>f_in_tmd`, tools/tmd/tmd_in.h): x is listed in `<f>fInHard` with the words of RD(F)
 * and RU(F) exactly when some binary32 lies within b + 2^-150 of F. The words below 2^-12 are left
 * out (0x39800000 up): there the programs take their own paths, F lying strictly between 1 or x
 * and a neighbour. No axiom rests on the fact for tanh:
 *
 *   for f in sinh cosh; do
 *     ./tmd_sinhf $f in | diff - <(sed -n "/^-- BEGIN ${f}fInHard/,/^-- END ${f}fInHard/p" \
 *       Mathri/Sinh/F32/IN/TMD.lean)
 *   done
 *
 * -DNT=n sets the number of threads (default 10).
 */
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "tmd_in.h"

#ifndef NT
#define NT 10
#endif
#define MAXE 100000
#define CHUNK (1u << 16)

typedef struct { uint32_t x, y, z; } entry;
typedef int (*mfun)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);

static mfun fun;
static unsigned margin; /* b = margin·2^-53·|F| */
static int in_mode;
/* the enumerated words: [s0, n0) */
static uint32_t s0, n0, nchunk;
static uint32_t next_chunk = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

static void one(uint32_t u, mpfr_t x, mpfr_t lo, mpfr_t hi, mpfr_t b, mpfr_t t) {
  float xf; memcpy(&xf, &u, 4);
  mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
  fun(lo, x, MPFR_RNDD);
  fun(hi, x, MPFR_RNDU);
  mpfr_abs(b, lo, MPFR_RNDU);
  mpfr_abs(t, hi, MPFR_RNDU);
  if (mpfr_cmp(t, b) > 0) mpfr_set(b, t, MPFR_RNDU);
  mpfr_mul_ui(b, b, margin, MPFR_RNDU);
  mpfr_mul_2si(b, b, -53, MPFR_RNDU);
  if (in_mode) {
    uint32_t rd, ru;
    mpfr_set_ui_2exp(t, 1, -150, MPFR_RNDN);
    mpfr_add(b, b, t, MPFR_RNDU);
    if (in_hard(lo, hi, 0, b, t, u, &rd, &ru)) {
      pthread_mutex_lock(&mu);
      if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
      found[nfound].x = u; found[nfound].y = rd; found[nfound].z = ru; nfound++;
      pthread_mutex_unlock(&mu);
    }
    return;
  }
  mpfr_sub(t, lo, b, MPFR_RNDD);
  mpfr_add(b, hi, b, MPFR_RNDU);
  /* compare values, not words: the ends may be -0 and +0 (the axiom is about reals) */
  float rl = mpfr_get_flt(t, MPFR_RNDN), rh = mpfr_get_flt(b, MPFR_RNDN);
  if (rl != rh) {
    float yf = mpfr_get_flt(lo, MPFR_RNDN);
    if (f2u(yf) != f2u(mpfr_get_flt(hi, MPFR_RNDN))) {
      fprintf(stderr, "RN(F) not decided at 0x%08x\n", u); exit(1);
    }
    pthread_mutex_lock(&mu);
    if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
    found[nfound].x = u; found[nfound].y = f2u(yf); nfound++;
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
      if (s0 + k < n0) one(s0 + (uint32_t)k, x, lo, hi, b, t);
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
  if (!strcmp(name, "sinh")) { fun = mpfr_sinh; margin = 28; s0 = 0; n0 = 0x42b2d4fdu; }
  else if (!strcmp(name, "cosh")) { fun = mpfr_cosh; margin = 6; s0 = 0; n0 = 0x42b2d4fdu; }
  else if (!strcmp(name, "tanh")) { fun = mpfr_tanh; margin = 36; s0 = 0; n0 = 0x41200000u; }
  else { fprintf(stderr, "usage: %s sinh|cosh|tanh [in]\n", argv[0]); return 2; }
  in_mode = argc > 2 && !strcmp(argv[2], "in");
  if (in_mode) s0 = 0x39800000u;
  nchunk = (uint32_t)(((uint64_t)(n0 - s0) + CHUNK - 1) / CHUNK);
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  const char *tag = in_mode ? "In" : "";
  printf("-- BEGIN %sf%sHard\n", name, tag);
  for (int i = 0; i < nfound; i++) {
    if (in_mode)
      printf("  (0x%08x, 0x%08x, 0x%08x)", found[i].x, found[i].y, found[i].z);
    else
      printf("  (0x%08x, 0x%08x)", found[i].x, found[i].y);
    printf("%s\n", i + 1 < nfound ? "," : "");
  }
  printf("-- END %sf%sHard\n", name, tag);
  return 0;
}
