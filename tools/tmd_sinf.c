/*
 * The table-maker's-dilemma fact behind the correctly rounded binary32 sin (`Mathri.Sin.F32.CR.TMD`).
 *
 * For every positive finite binary32 x >= 2^-12 the axiom `sinf_tmd` states one of:
 *   - x is listed in `sinfHard` with w, and RN(sin x) is the binary32 word w;
 *   - x is not listed, and RN(sin x - b) = RN(sin x + b) for b = g |sin x| + h(x), with
 *     g = 25 * 2^-54 (12.5 units of 2^-53), h(x) = 2^-80 x below 2^20 and 2^-90 from 2^20 on.
 * RN is binary32 rounding to nearest, ties to even.
 *
 * This program decides both for each such x with MPFR: sin x is enclosed in [lo, hi] (128 bits,
 * directed roundings), b is rounded up, and x is listed exactly when RN(lo - b) != RN(hi + b),
 * which by monotonicity of RN covers the unlisted case. The listed value is MPFR's correctly
 * rounded sin at 24 bits. It prints the list in the syntax of `Mathri/Sin/F32/CR/TMD.lean`, so the
 * audit is
 *
 *   cc -O2 -o tmd_sinf tools/tmd_sinf.c -lmpfr -lgmp -lpthread
 *   ./tmd_sinf | diff - <(sed -n '/^-- BEGIN sinfHard/,/^-- END sinfHard/p' Mathri/Sin/F32/CR/TMD.lean)
 */
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define LO 0x39800000u /* 2^-12 */
#define HI 0x7f800000u /* +inf */
#define CUT 0x49800000u /* 2^20 */
#define NT 10
#define MAXE 4096

typedef struct { uint32_t x, y; } entry;

static uint32_t next_chunk = LO;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, b, t, y;
  mpfr_inits2(128, x, lo, hi, b, t, (mpfr_ptr)0);
  mpfr_init2(y, 24);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t c = next_chunk;
    if (c < HI) next_chunk = (HI - c > (1u << 16)) ? c + (1u << 16) : HI;
    pthread_mutex_unlock(&mu);
    if (c >= HI) break;
    uint32_t e = (HI - c > (1u << 16)) ? c + (1u << 16) : HI;
    for (uint32_t u = c; u < e; u++) {
      float xf; memcpy(&xf, &u, 4);
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      mpfr_sin(lo, x, MPFR_RNDD);
      mpfr_sin(hi, x, MPFR_RNDU);
      /* b = g * max(|lo|, |hi|) + h(x), rounded up */
      mpfr_abs(b, lo, MPFR_RNDU);
      mpfr_abs(t, hi, MPFR_RNDU);
      mpfr_max(b, b, t, MPFR_RNDU);
      mpfr_mul_ui(b, b, 25, MPFR_RNDU);
      mpfr_mul_2si(b, b, -54, MPFR_RNDU);
      if (u < CUT) {
        mpfr_mul_2si(t, x, -80, MPFR_RNDU);
      } else {
        mpfr_set_ui_2exp(t, 1, -90, MPFR_RNDU);
      }
      mpfr_add(b, b, t, MPFR_RNDU);
      mpfr_sub(lo, lo, b, MPFR_RNDD);
      mpfr_add(hi, hi, b, MPFR_RNDU);
      float rl = mpfr_get_flt(lo, MPFR_RNDN), rh = mpfr_get_flt(hi, MPFR_RNDN);
      if (f2u(rl) != f2u(rh)) {
        mpfr_sin(y, x, MPFR_RNDN);
        float yf = mpfr_get_flt(y, MPFR_RNDN); /* exact: y has 24 bits, normal range */
        pthread_mutex_lock(&mu);
        if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
        found[nfound].x = u; found[nfound].y = f2u(yf); nfound++;
        pthread_mutex_unlock(&mu);
      }
    }
  }
  mpfr_clears(x, lo, hi, b, t, y, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(void) {
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN sinfHard\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, 0x%08x)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END sinfHard\n");
  return 0;
}
