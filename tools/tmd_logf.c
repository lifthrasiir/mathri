/*
 * The table-maker's-dilemma fact behind the correctly rounded binary32 natural logarithm (`Mathri.TMD.LogfTMD`).
 *
 * For every finite binary32 x > 0 the axiom `logf_tmd` states one of:
 *   - x is listed in `logfHard` with w, and RN(log x) is the binary32 word w;
 *   - x is not listed, and RN(log x - b) = RN(log x + b) for b = c·2^-53·|log x|, where c = 9
 *     when |x - 1| < 1/32 and c = 4 otherwise (the error bound of the binary64 evaluation of
 *     `mathri_logf_cr`, log2 x times the binary64 value of log 2).
 * RN is binary32 rounding to nearest, ties to even.
 *
 * This program decides both for each such x with MPFR: log x is enclosed in [lo, hi] (128 bits,
 * directed roundings), b is rounded up from the larger of |lo| and |hi|, and x is listed exactly when
 * RN(lo - b) != RN(hi + b), which by monotonicity of RN covers the unlisted case. The listed value is
 * MPFR's log x correctly rounded to binary32. It prints the list in the syntax of
 * `Mathri/Log/F32/CR/TMD.lean`, so the audit is
 *
 *   cc -O2 -o tmd_logf tools/tmd_logf.c -lmpfr -lgmp -lpthread
 *   ./tmd_logf | diff - <(sed -n '/^-- BEGIN logfHard/,/^-- END logfHard/p' Mathri/Log/F32/CR/TMD.lean)
 *
 * With the argument `in` it decides instead the strict fact behind `mathri_logf_in`
 * (`Mathri.TMD.logf_in_tmd`, tools/tmd_in.h): x is listed in `logfInHard` with the words of
 * RD(log x) and RU(log x) exactly when some binary32 lies within b of log x
 * (log x itself, where it is one: then RD = RU):
 *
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

static int in_mode = 0;

static uint32_t next_chunk = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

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
      if (in_mode) {
        uint32_t rd, ru;
        if (in_hard(lo, hi, mpfr_equal_p(lo, hi), b, t, u, &rd, &ru)) {
          pthread_mutex_lock(&mu);
          if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
          found[nfound].x = u; found[nfound].y = rd; found[nfound].z = ru; nfound++;
          pthread_mutex_unlock(&mu);
        }
        continue;
      }
      mpfr_sub(t, lo, b, MPFR_RNDD);
      mpfr_add(b, hi, b, MPFR_RNDU);
      /* mpfr_get_flt rounds correctly to binary32; compare values, not words: at x = 1 the ends
         are -0 and +0 (the axiom is about reals) */
      float rl = mpfr_get_flt(t, MPFR_RNDN), rh = mpfr_get_flt(b, MPFR_RNDN);
      if (rl != rh) {
        float yf = mpfr_get_flt(lo, MPFR_RNDN);
        if (f2u(yf) != f2u(mpfr_get_flt(hi, MPFR_RNDN))) {
          fprintf(stderr, "RN(log x) not decided at 0x%08x\n", u); exit(1);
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
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  const char *list = in_mode ? "logfInHard" : "logfHard";
  printf("-- BEGIN %s\n", list);
  for (int i = 0; i < nfound; i++) {
    if (in_mode)
      printf("  (0x%08x, 0x%08x, 0x%08x)%s\n", found[i].x, found[i].y, found[i].z, i + 1 < nfound ? "," : "");
    else
      printf("  (0x%08x, 0x%08x)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  }
  printf("-- END %s\n", list);
  return 0;
}
