/*
 * The table-maker's-dilemma fact behind the correctly rounded binary32 tan (`Mathri.Tan.F32.CR.TMD`).
 *
 * For every positive finite binary32 x >= 2^-12 the axiom `tanf_tmd` states one of:
 *   - x is listed in `tanfHard` with w, and RN(tan x) is the binary32 word w;
 *   - x is not listed, and RN(tan x - b) = RN(tan x + b) for
 *       b = 2^-48 |tan x| + 2 h(x) (1 + |tan x|) / |cos x|,
 *     h(x) = 2^-80 x below 2^20 and 2^-90 from 2^20 on (the error bound of `sinf`'s kernel, run
 *     at the table entries k and k + 64 for sin x and cos x, and divided in binary64).
 * RN is binary32 rounding to nearest, ties to even.
 *
 * This program decides both for each such x with MPFR: tan x is enclosed in [lo, hi] and cos x in
 * [clo, chi] (128 bits, directed roundings), b is rounded up, and x is listed exactly when
 * RN(lo - b) != RN(hi + b), which by monotonicity of RN covers the unlisted case. The listed value
 * is MPFR's correctly rounded tan at 24 bits. It prints the list in the syntax of
 * `Mathri/Tan/F32/CR/TMD.lean`, so the audit is
 *
 *   cc -O2 -o tmd_tanf tools/tmd/tmd_tanf.c -lmpfr -lgmp -lpthread
 *   ./tmd_tanf | diff - <(sed -n '/^-- BEGIN tanfHard/,/^-- END tanfHard/p' Mathri/Tan/F32/CR/TMD.lean)
 *
 * With the argument `in` it decides the punctured axiom `tanf_in_tmd` of `mathri_tanf_in`
 * (`Mathri.Tan.F32.IN.TMD`, `tools/tmd/tmd_in.h`) for the bound b + 2^-150. It lists each
 * hard positive x with the words of RD(tan x) and RU(tan x); negative inputs follow by parity. The
 * audit is
 *
 *   ./tmd_tanf in | diff - <(sed -n '/^-- BEGIN tanfInHard/,/^-- END tanfInHard/p' Mathri/Tan/F32/IN/TMD.lean)
 */
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "tmd_in.h"

#define LO 0x39800000u /* 2^-12 */
#define HI 0x7f800000u /* +inf */
#define CUT 0x49800000u /* 2^20 */
#define NT 16
#define MAXE 4096

typedef struct { uint32_t x, y, z; } entry;

static int in_mode = 0;

static uint32_t next_chunk = LO;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, clo, chi, b, t, m, y;
  mpfr_inits2(128, x, lo, hi, clo, chi, b, t, m, (mpfr_ptr)0);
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
      mpfr_tan(lo, x, MPFR_RNDD);
      mpfr_tan(hi, x, MPFR_RNDU);
      mpfr_cos(clo, x, MPFR_RNDD);
      mpfr_cos(chi, x, MPFR_RNDU);
      if (mpfr_sgn(clo) != mpfr_sgn(chi) || mpfr_zero_p(clo)) {
        fprintf(stderr, "cos x not enclosed away from 0 at 0x%08x\n", u); exit(1);
      }
      /* m = max |tan|, rounded up */
      mpfr_abs(m, lo, MPFR_RNDU);
      mpfr_abs(t, hi, MPFR_RNDU);
      mpfr_max(m, m, t, MPFR_RNDU);
      /* b = 2^-48 m + 2 h (1 + m) / min |cos|, rounded up */
      mpfr_mul_2si(b, m, -48, MPFR_RNDU);
      if (u < CUT) {
        mpfr_mul_2si(t, x, -79, MPFR_RNDU);
      } else {
        mpfr_set_ui_2exp(t, 1, -89, MPFR_RNDU);
      }
      mpfr_add_ui(m, m, 1, MPFR_RNDU);
      mpfr_mul(t, t, m, MPFR_RNDU);
      mpfr_abs(m, mpfr_cmpabs(clo, chi) <= 0 ? clo : chi, MPFR_RNDD); /* min |cos| */
      mpfr_div(t, t, m, MPFR_RNDU);
      mpfr_add(b, b, t, MPFR_RNDU);
      if (in_mode) {
        /* tan x is never a binary32 (x != 0), so no 128-bit enclosure is exact */
        mpfr_set_ui_2exp(t, 1, -150, MPFR_RNDU);
        mpfr_add(b, b, t, MPFR_RNDU);
        uint32_t rd, ru;
        if (in_hard(lo, hi, 0, b, t, u, &rd, &ru)) {
          pthread_mutex_lock(&mu);
          if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
          found[nfound].x = u; found[nfound].y = rd; found[nfound].z = ru; nfound++;
          pthread_mutex_unlock(&mu);
        }
        continue;
      }
      mpfr_sub(lo, lo, b, MPFR_RNDD);
      mpfr_add(hi, hi, b, MPFR_RNDU);
      float rl = mpfr_get_flt(lo, MPFR_RNDN), rh = mpfr_get_flt(hi, MPFR_RNDN);
      if (f2u(rl) != f2u(rh)) {
        mpfr_tan(y, x, MPFR_RNDN);
        float yf = mpfr_get_flt(y, MPFR_RNDN); /* exact: y has 24 bits, normal range */
        pthread_mutex_lock(&mu);
        if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
        found[nfound].x = u; found[nfound].y = f2u(yf); nfound++;
        pthread_mutex_unlock(&mu);
      }
    }
  }
  mpfr_clears(x, lo, hi, clo, chi, b, t, m, y, (mpfr_ptr)0);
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
  const char *list = in_mode ? "tanfInHard" : "tanfHard";
  printf("-- BEGIN %s\n", list);
  for (int i = 0; i < nfound; i++) {
    if (in_mode)
      printf("  (0x%08x, 0x%08x, 0x%08x)%s\n", found[i].x, found[i].y, found[i].z,
             i + 1 < nfound ? "," : "");
    else
      printf("  (0x%08x, 0x%08x)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  }
  printf("-- END %s\n", list);
  return 0;
}
