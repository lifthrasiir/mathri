/*
 * The table-maker's-dilemma facts behind the correctly rounded binary32 sinpi, cospi and tanpi
 * (`Mathri.TMD.sinpif_tmd`, `cospif_tmd` and `tanpif_tmd` in Mathri/Pi/F32/CR/TMD.lean).
 *
 * For every finite binary32 a with 0 < a < 2^24 where f(a) is finite and nonzero (a not an
 * integer for sinpi, not a half-integer for cospi, neither for tanpi), the axiom states one of:
 *   - a is listed with w, and RN(f(a)) is the binary32 word w;
 *   - a is not listed, and RN(f(a) - b) = RN(f(a) + b), where
 *       sinpi: b = 25·2^-54 |sin(πa)| + 2^-190,
 *       cospi: b = 25·2^-54 |cos(πa)| + 2^-190,
 *       tanpi: b = 2^-48 |tan(πa)| + 2·2^-190 (1 + |tan(πa)|) / |cos(πa)|
 *     (the error bounds of `sinf_cr`'s kernel at the exact reduced argument 128a - K, at the table
 *     entries K and K + 64, and of their binary64 quotient).
 * RN is binary32 rounding to nearest, ties to even, subnormals included.
 *
 * This program decides both for each such a with MPFR: f(a) is enclosed in [lo, hi] (and cos(πa)
 * in [clo, chi] for tanpi; 128 bits, directed roundings), b is rounded up, and a is listed exactly
 * when RN(lo - b) != RN(hi + b), which by monotonicity of RN covers the unlisted case. The listed
 * value is MPFR's correctly rounded f(a) at 24 bits with subnormals. It prints the list in the
 * syntax of the axiom's file, so the audit is (FN = sinpif, cospif or tanpif)
 *
 *   cc -O2 -o tmd_pif tools/tmd/tmd_pif.c -lmpfr -lgmp -lpthread
 *   ./tmd_pif FN | diff - <(sed -n '/^-- BEGIN FNHard/,/^-- END FNHard/p' Mathri/Pi/F32/CR/TMD.lean)
 *
 * With a second argument `in` it decides instead the strict fact behind `mathri_FN_in`
 * (`Mathri.TMD.FN_in_tmd`, tools/tmd/tmd_in.h): a is listed in `FNInHard` with the words of RD(f(a))
 * and RU(f(a)) exactly when some binary32 lies within the same b of f(a). The exact points are left
 * out, where the program's kernel is exact: 2a an integer (sinpi, cospi) or 4a an integer (tanpi);
 * so are a < 2^-14 for cospi, where cos(πa) lies within b of 1 and the program takes its own path:
 *
 *   ./tmd_pif FN in | diff - <(sed -n '/^-- BEGIN FNInHard/,/^-- END FNInHard/p' Mathri/Pi/F32/IN/TMD.lean)
 */
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "tmd_in.h"

#define LO 0x00000001u /* the least positive subnormal */
#define HI 0x4b800000u /* 2^24 */
#define NT 16
#define MAXE 4096

typedef struct { uint32_t x, y, z; } entry;
enum { SIN, COS, TAN };

static int fn, in_mode;
static uint32_t next_chunk = LO;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

/* RN(v) in binary32 with subnormals: mpfr_get_flt for normal results, and below 2^-126 the
   nearest-even multiple of 2^-149 (r is a 200-bit scratch variable). */
static float rn32(mpfr_t r, const mpfr_t v) {
  /* MPFR exponents: |v| = m·2^e with 1/2 <= m < 1, so |v| >= 2^-126 iff e >= -125 */
  if (mpfr_zero_p(v) || mpfr_get_exp(v) >= -125) return mpfr_get_flt(v, MPFR_RNDN);
  mpfr_mul_2si(r, v, 149, MPFR_RNDN); /* exact */
  mpfr_rint(r, r, MPFR_RNDN);         /* ties to even */
  mpfr_mul_2si(r, r, -149, MPFR_RNDN);
  return mpfr_get_flt(r, MPFR_RNDN);  /* exact: a multiple of 2^-149 up to 2^-126 */
}

/* Whether 2a (half-turns) is an integer of the given parity: odd = 1 for cos's zeros (a = n + 1/2),
   odd = 0 for sin's (a = n). */
static int on_grid(float a, int odd) {
  float t = 2.0f * a;
  if (t != (float)(int64_t)t) return 0;
  return ((int64_t)t & 1) == odd;
}

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, clo, chi, b, t, m, y, r;
  mpfr_inits2(128, x, lo, hi, clo, chi, b, t, m, (mpfr_ptr)0);
  mpfr_init2(y, 200);
  mpfr_init2(r, 200);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t c = next_chunk;
    if (c < HI) next_chunk = (HI - c > (1u << 16)) ? c + (1u << 16) : HI;
    pthread_mutex_unlock(&mu);
    if (c >= HI) break;
    uint32_t e = (HI - c > (1u << 16)) ? c + (1u << 16) : HI;
    for (uint32_t u = c; u < e; u++) {
      float af; memcpy(&af, &u, 4);
      if (in_mode) {
        /* the exact points, and cospi's tiny path below 2^-14 */
        if (on_grid(af, 0) || on_grid(af, 1)) continue;
        if (fn == TAN && on_grid(2.0f * af, 1)) continue;
        if (fn == COS && u < 0x38800000u) continue;
      } else if ((fn != COS && on_grid(af, 0)) || (fn != SIN && on_grid(af, 1))) continue;
      mpfr_set_flt(x, af, MPFR_RNDN); /* exact */
      if (fn == SIN) {
        mpfr_sinpi(lo, x, MPFR_RNDD);
        mpfr_sinpi(hi, x, MPFR_RNDU);
      } else if (fn == COS) {
        mpfr_cospi(lo, x, MPFR_RNDD);
        mpfr_cospi(hi, x, MPFR_RNDU);
      } else {
        mpfr_tanpi(lo, x, MPFR_RNDD);
        mpfr_tanpi(hi, x, MPFR_RNDU);
        mpfr_cospi(clo, x, MPFR_RNDD);
        mpfr_cospi(chi, x, MPFR_RNDU);
        if (mpfr_sgn(clo) != mpfr_sgn(chi) || mpfr_zero_p(clo)) {
          fprintf(stderr, "cos(pi a) not enclosed away from 0 at 0x%08x\n", u); exit(1);
        }
      }
      if (mpfr_sgn(lo) != mpfr_sgn(hi) || mpfr_zero_p(lo)) {
        fprintf(stderr, "f(a) not enclosed away from 0 at 0x%08x\n", u); exit(1);
      }
      /* m = max |f|, rounded up */
      mpfr_abs(m, lo, MPFR_RNDU);
      mpfr_abs(t, hi, MPFR_RNDU);
      mpfr_max(m, m, t, MPFR_RNDU);
      if (fn != TAN) {
        /* b = 25·2^-54 m + 2^-190 */
        mpfr_mul_ui(b, m, 25, MPFR_RNDU);
        mpfr_mul_2si(b, b, -54, MPFR_RNDU);
        mpfr_set_ui_2exp(t, 1, -190, MPFR_RNDU);
        mpfr_add(b, b, t, MPFR_RNDU);
      } else {
        /* b = 2^-48 m + 2·2^-190 (1 + m) / min |cos| */
        mpfr_mul_2si(b, m, -48, MPFR_RNDU);
        mpfr_add_ui(m, m, 1, MPFR_RNDU);
        mpfr_mul_2si(t, m, -189, MPFR_RNDU);
        mpfr_abs(m, mpfr_cmpabs(clo, chi) <= 0 ? clo : chi, MPFR_RNDD); /* min |cos| */
        mpfr_div(t, t, m, MPFR_RNDU);
        mpfr_add(b, b, t, MPFR_RNDU);
      }
      if (in_mode) {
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
      float rl = rn32(r, lo), rh = rn32(r, hi);
      if (f2u(rl) != f2u(rh)) {
        if (fn == SIN) mpfr_sinpi(y, x, MPFR_RNDN);
        else if (fn == COS) mpfr_cospi(y, x, MPFR_RNDN);
        else mpfr_tanpi(y, x, MPFR_RNDN);
        /* y is at 200 bits; the hard case is farther than 2^-190 relative from a midpoint */
        float yf = rn32(r, y);
        pthread_mutex_lock(&mu);
        if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
        found[nfound].x = u; found[nfound].y = f2u(yf); nfound++;
        pthread_mutex_unlock(&mu);
      }
    }
  }
  mpfr_clears(x, lo, hi, clo, chi, b, t, m, y, r, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(int argc, char **argv) {
  const char *name = argc > 1 ? argv[1] : "";
  if (!strcmp(name, "sinpif")) fn = SIN;
  else if (!strcmp(name, "cospif")) fn = COS;
  else if (!strcmp(name, "tanpif")) fn = TAN;
  else { fprintf(stderr, "usage: %s sinpif|cospif|tanpif [in]\n", argv[0]); return 2; }
  in_mode = argc > 2 && !strcmp(argv[2], "in");
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  const char *kind = in_mode ? "InHard" : "Hard";
  printf("-- BEGIN %s%s\n", name, kind);
  for (int i = 0; i < nfound; i++) {
    if (in_mode)
      printf("  (0x%08x, 0x%08x, 0x%08x)%s\n", found[i].x, found[i].y, found[i].z,
             i + 1 < nfound ? "," : "");
    else
      printf("  (0x%08x, 0x%08x)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  }
  printf("-- END %s%s\n", name, kind);
  return 0;
}
