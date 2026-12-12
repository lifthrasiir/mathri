/*
 * The table-maker's-dilemma facts behind the correctly rounded binary32 asinh, acosh and atanh
 * (`Mathri.TMD.asinhf_tmd`, `acoshf_tmd`, `atanhf_tmd` in `Mathri/Asinh/F32/CR/TMD.lean`).
 *
 * For every binary32 x of the enumerated set, with F the function at x, the axiom states one of:
 *   - x is listed with w, and RN(F) is the binary32 word w;
 *   - x is not listed, and RN(F - b) = RN(F + b) for b = 16·2^-53·|F|, the error bound of the
 *     binary64 kernels (Mathri/Asinh/F32/Core.lean).
 * RN is binary32 rounding to nearest, ties to even. The enumerated sets:
 *   asinh: the finite x ≥ +0 (words 0 .. 0x7f7fffff; the program works on |x|, asinh is odd);
 *   acosh: the finite x ≥ 1 (words 0x3f800000 .. 0x7f7fffff);
 *   atanh: +0 ≤ x < 1 (words 0 .. 0x3f7fffff; atanh is odd).
 *
 * F is enclosed in [lo, hi] by MPFR (128 bits, directed roundings), b is rounded up from the larger
 * of |lo| and |hi|, and x is listed exactly when RN(lo - b) != RN(hi + b), which by monotonicity of
 * RN covers the unlisted case. The listed value is MPFR's F correctly rounded to binary32. It prints
 * the list in the syntax of `Mathri/Asinh/F32/CR/TMD.lean`, so the audit is
 *
 *   cc -O2 -o tmd_asinhf tools/tmd_asinhf.c -lmpfr -lgmp -lpthread
 *   for f in asinh acosh atanh; do
 *     ./tmd_asinhf $f | diff - <(sed -n "/^-- BEGIN ${f}fHard/,/^-- END ${f}fHard/p" \
 *       Mathri/Asinh/F32/CR/TMD.lean)
 *   done
 *
 * With a second argument `in` it decides instead the strict fact behind `mathri_<f>f_in`
 * (`Mathri.TMD.<f>f_in_tmd`, tools/tmd_in.h): x is listed in `<f>fInHard` with the words of RD(F)
 * and RU(F) exactly when some binary32 lies within b + 2^-150 of F. Left out are the inputs with a
 * path of their own: asinh and atanh below 2^-12 (F lies strictly between x and a neighbour), acosh
 * at 1 (F = 0):
 *
 *   for f in asinh acosh atanh; do
 *     ./tmd_asinhf $f in | diff - <(sed -n "/^-- BEGIN ${f}fInHard/,/^-- END ${f}fInHard/p" \
 *       Mathri/Asinh/F32/IN/TMD.lean)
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
  if (!strcmp(name, "asinh")) { fun = mpfr_asinh; margin = 16; s0 = 0; n0 = 0x7f800000u; }
  else if (!strcmp(name, "acosh")) { fun = mpfr_acosh; margin = 16; s0 = 0x3f800000u; n0 = 0x7f800000u; }
  else if (!strcmp(name, "atanh")) { fun = mpfr_atanh; margin = 16; s0 = 0; n0 = 0x3f800000u; }
  else { fprintf(stderr, "usage: %s asinh|acosh|atanh [in]\n", argv[0]); return 2; }
  in_mode = argc > 2 && !strcmp(argv[2], "in");
  /* the interval versions' own paths: below 2^-12, and acosh at 1 */
  if (in_mode) s0 = fun == mpfr_acosh ? 0x3f800001u : 0x39800000u;
  nchunk = (uint32_t)(((uint64_t)(n0 - s0) + CHUNK - 1) / CHUNK);
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  const char *suf = in_mode ? "InHard" : "Hard";
  printf("-- BEGIN %sf%s\n", name, suf);
  for (int i = 0; i < nfound; i++) {
    if (in_mode)
      printf("  (0x%08x, 0x%08x, 0x%08x)%s\n", found[i].x, found[i].y, found[i].z,
             i + 1 < nfound ? "," : "");
    else
      printf("  (0x%08x, 0x%08x)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  }
  printf("-- END %sf%s\n", name, suf);
  return 0;
}
