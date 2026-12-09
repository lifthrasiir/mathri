/*
 * The table-maker's-dilemma facts behind the correctly rounded binary32 atan, asin and acos
 * (`Mathri.TMD.AtanfTMD`, `AsinfTMD`, `AcosfTMD`).
 *
 * For every binary32 x of the enumerated set, with F the function at x, the axiom states one of:
 *   - x is listed with w, and RN(F) is the binary32 word w;
 *   - x is not listed, and RN(F - b) = RN(F + b) for b = 12·2^-53·|F| (the error bound of the
 *     binary64 kernels, `Mathri.Atan.atB`).
 * RN is binary32 rounding to nearest, ties to even. The enumerated sets:
 *   atan: the finite x ≥ +0 (words 0 .. 0x7f7fffff; the program works on |x|, atan is odd);
 *   asin: +0 ≤ x ≤ 1 (words 0 .. 0x3f800000; asin is odd);
 *   acos: -1 ≤ x ≤ 1 (words 0 .. 0x3f800000 and 0x80000000 .. 0xbf800000).
 *
 * F is enclosed in [lo, hi] by MPFR (128 bits, directed roundings), b is rounded up from the larger
 * of |lo| and |hi|, and x is listed exactly when RN(lo - b) != RN(hi + b), which by monotonicity of
 * RN covers the unlisted case. The listed value is MPFR's F correctly rounded to binary32. It prints
 * the list in the syntax of `Mathri/Atan/F32/CR/TMD.lean`, so the audit is
 *
 *   cc -O2 -o tmd_atanf tools/tmd_atanf.c -lmpfr -lgmp -lpthread
 *   for f in atan asin acos; do
 *     ./tmd_atanf $f | diff - <(sed -n "/^-- BEGIN ${f}fHard/,/^-- END ${f}fHard/p" \
 *       Mathri/Atan/F32/CR/TMD.lean)
 *   done
 */
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NT 10
#define MAXE 100000
#define CHUNK (1u << 16)

typedef struct { uint32_t x, y; } entry;
typedef int (*mfun)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);

static mfun fun;
/* the enumerated words: [0, n0) and [0x80000000, 0x80000000 + n1) */
static uint32_t n0, n1, nchunk;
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
  mpfr_mul_ui(b, b, 12, MPFR_RNDU);
  mpfr_mul_2si(b, b, -53, MPFR_RNDU);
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
  else { fprintf(stderr, "usage: %s atan|asin|acos\n", argv[0]); return 2; }
  nchunk = (uint32_t)(((uint64_t)n0 + n1 + CHUNK - 1) / CHUNK);
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN %sfHard\n", name);
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, 0x%08x)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END %sfHard\n", name);
  return 0;
}
