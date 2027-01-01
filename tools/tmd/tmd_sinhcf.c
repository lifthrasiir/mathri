/*
 * The table-maker's-dilemma facts behind the correctly rounded binary32 sinh(x)/x and
 * sin(pi x)/(pi x) (`Mathri.TMD.sinhcf_tmd` in `Mathri/Special/Sinhc/F32/CR/TMD.lean`, `sincpif_tmd` in
 * `Mathri/Special/Sincpi/F32/CR/TMD.lean`).
 *
 * For every binary32 x of the enumerated set, with F the function at x, the axiom states one of:
 *   - x is listed with w, and RN(F) is the binary32 word w;
 *   - x is not listed, and RN(F - b) = RN(F + b) for b = 2^-m*|F|, which bounds the error of the
 *     binary64 programs the binary32 one rounds: m = 52 for sinhc, 49 for sincpi.
 * RN is binary32 rounding to nearest, ties to even. The functions are even, so that the enumerated
 * words are those of x > 0:
 *   sinhc:  0x38800000 .. 0x42bbeaed (2^-14 up to below the overflow threshold);
 *   sincpi: 0x38800000 .. 0x4affffff (2^-14 up to below 2^23, from where x is an integer and F = 0).
 *
 * F is computed by MPFR to 160 bits, each step rounded to nearest: at most five roundings, so within
 * 2^-150*|F|. x is listed exactly when RN differs at the two ends F -+ b', with b' = 2^-m*|F| +
 * 2^-140*|F| rounded up: that covers b, the error of F and those of the ends. The listed word is RN
 * of F, decided when RN(F -+ 2^-140*|F|) agree; the tool stops otherwise. The audit is
 *
 *   cc -O2 -o tmd_sinhcf tools/tmd/tmd_sinhcf.c -lmpfr -lgmp -lpthread
 *   for f in sinhc:Sinhc sincpi:Sincpi; do
 *     ./tmd_sinhcf ${f%:*} | diff - <(sed -n "/^-- BEGIN/,/^-- END/p" Mathri/${f#*:}/F32/CR/TMD.lean)
 *   done
 *
 * The same run decides the strict fact behind the interval versions (`Mathri.TMD.sinhcf_in_tmd`,
 * `sincpif_in_tmd`, in the same files): x is listed in `<f>fInHard` with the words of RD(F) and
 * RU(F) unless no binary32 lies within b' + 2^-150 of F. At the integers of sincpi F = 0 exactly, and
 * they are left out of this second list; the axiom excludes them.
 *
 * -DNT=n sets the number of threads (default 4). A third and fourth argument (hexadecimal words)
 * restrict the search to a part of the words, for a check of the tool.
 */
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef NT
#define NT 4
#endif
#define MAXE 100000
#define CHUNK (1u << 14)
#define PREC 160

typedef struct { uint32_t x, y, z; } entry;

static int sincpi;
static uint32_t s0, n0, nchunk, next_chunk;
static uint64_t ndone;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE], infound[MAXE];
static int nfound, ninfound;

static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

/* F at x, within 2^-150*|F| */
static void eval(mpfr_t y, const mpfr_t x, const mpfr_t pi, mpfr_t t) {
  if (sincpi) {
    mpfr_sinpi(y, x, MPFR_RNDN);
    mpfr_mul(t, pi, x, MPFR_RNDN);
    mpfr_div(y, y, t, MPFR_RNDN);
  } else {
    mpfr_sinh(y, x, MPFR_RNDN);
    mpfr_div(y, y, x, MPFR_RNDN);
  }
}

static int same(const mpfr_t y, const mpfr_t b, mpfr_t t, float *r) {
  mpfr_sub(t, y, b, MPFR_RNDD);
  float lo = mpfr_get_flt(t, MPFR_RNDN);
  mpfr_add(t, y, b, MPFR_RNDU);
  *r = mpfr_get_flt(t, MPFR_RNDN);
  return lo == *r;
}

/* whether no binary32 lies in [y - b, y + b]; the words of RD and RU of the lower end */
static int clear(const mpfr_t y, const mpfr_t b, mpfr_t t, uint32_t *rd, uint32_t *ru) {
  mpfr_sub(t, y, b, MPFR_RNDD);
  float d = mpfr_get_flt(t, MPFR_RNDD), u = mpfr_get_flt(t, MPFR_RNDU);
  *rd = f2u(d); *ru = f2u(u);
  mpfr_add(t, y, b, MPFR_RNDU);
  return u > mpfr_get_flt(t, MPFR_RNDD);
}

static void in_one(uint32_t u, const mpfr_t y, const mpfr_t c, const mpfr_t d, const mpfr_t e,
                   mpfr_t b, mpfr_t t) {
  uint32_t rd, ru;
  if (mpfr_zero_p(y)) return;
  mpfr_mul(b, y, c, MPFR_RNDA);
  mpfr_abs(b, b, MPFR_RNDU);
  mpfr_add(b, b, e, MPFR_RNDU);
  if (clear(y, b, t, &rd, &ru)) return;
  mpfr_mul(b, y, d, MPFR_RNDA);
  mpfr_abs(b, b, MPFR_RNDU);
  if (!clear(y, b, t, &rd, &ru)) { fprintf(stderr, "RD(F) not decided at 0x%08x\n", u); exit(1); }
  pthread_mutex_lock(&mu);
  if (ninfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
  infound[ninfound++] = (entry){u, rd, ru};
  pthread_mutex_unlock(&mu);
}

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, y, b, t, pi, c, d, e;
  mpfr_inits2(PREC, x, y, b, t, pi, c, d, e, (mpfr_ptr)0);
  mpfr_const_pi(pi, MPFR_RNDN);
  mpfr_set_ui_2exp(d, 1, -140, MPFR_RNDN);
  mpfr_set_ui_2exp(c, 1, sincpi ? -49 : -52, MPFR_RNDN);
  mpfr_add(c, c, d, MPFR_RNDU);
  mpfr_set_ui_2exp(e, 1, -150, MPFR_RNDN);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= nchunk) break;
    uint64_t n = 0;
    for (uint64_t k = (uint64_t)ci * CHUNK; k < (uint64_t)(ci + 1) * CHUNK && s0 + k <= n0; k++, n++) {
      uint32_t u = s0 + (uint32_t)k;
      float xf, r;
      memcpy(&xf, &u, 4);
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      eval(y, x, pi, t);
      in_one(u, y, c, d, e, b, t);
      mpfr_mul(b, y, c, MPFR_RNDA);
      mpfr_abs(b, b, MPFR_RNDU);
      if (same(y, b, t, &r)) continue;
      mpfr_mul(b, y, d, MPFR_RNDA);
      mpfr_abs(b, b, MPFR_RNDU);
      if (!same(y, b, t, &r)) { fprintf(stderr, "RN(F) not decided at 0x%08x\n", u); exit(1); }
      pthread_mutex_lock(&mu);
      if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
      found[nfound].x = u; found[nfound].y = f2u(r); nfound++;
      pthread_mutex_unlock(&mu);
    }
    pthread_mutex_lock(&mu);
    ndone += n;
    pthread_mutex_unlock(&mu);
  }
  mpfr_clears(x, y, b, t, pi, c, d, e, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(int argc, char **argv) {
  const char *name = argc > 1 ? argv[1] : "";
  s0 = 0x38800000u;
  if (!strcmp(name, "sinhc")) n0 = 0x42bbeaedu;
  else if (!strcmp(name, "sincpi")) { n0 = 0x4affffffu; sincpi = 1; }
  else { fprintf(stderr, "usage: %s sinhc|sincpi [first last]\n", argv[0]); return 2; }
  if (argc > 3) { s0 = strtoul(argv[2], 0, 16); n0 = strtoul(argv[3], 0, 16); }
  nchunk = (uint32_t)(((uint64_t)(n0 - s0) + CHUNK) / CHUNK);
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  if (ndone != (uint64_t)n0 - s0 + 1) { fprintf(stderr, "missed words\n"); return 1; }
  fprintf(stderr, "%llu words\n", (unsigned long long)ndone);
  printf("-- BEGIN %sfHard\n", name);
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, 0x%08x)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END %sfHard\n", name);
  qsort(infound, ninfound, sizeof infound[0], cmp);
  printf("-- BEGIN %sfInHard\n", name);
  for (int i = 0; i < ninfound; i++)
    printf("  (0x%08x, 0x%08x, 0x%08x)%s\n", infound[i].x, infound[i].y, infound[i].z,
           i + 1 < ninfound ? "," : "");
  printf("-- END %sfInHard\n", name);
  return 0;
}
