/* Make the reference table of a binary32 function (tests/reftab.h) with MPFR.
 *
 *     cc -O2 -ffp-contract=off -Itests tools/gen_reftab.c -lmpfr -lgmp -lpthread -o gen_reftab
 *     gen_reftab FUNC OUT [threads [LO N]]   (LO N in hex: a trial on one segment)
 *
 * tools/reftab.py builds it and makes the missing tables.  For every word of the table: RN(f(x))
 * and the side of f(x) by MPFR (precision 24, exponents of binary32, subnormalized), stored against
 * the approximation of tests/reftab.h.  Stops if more than 2^20 words are exceptions (the
 * approximation is off), if the function's rule of exact values names an inexact one, if f(x) or the
 * approximation is NaN, if RN is -0 (except for tanpi, whose
 * zeros the harness checks apart, and for a negative x of a function marked zsign), if a zero RN of
 * such a function has not the sign reftab_zneg says (x, or Gamma's), or if the bits of 2/pi in tests/reftab.h are wrong.
 */
#include <mpfr.h>
#include <pthread.h>

#include "reftab.h"

typedef int (*mpfr_fn)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);

/* Gamma, with +inf (exact) at the negative integers, where it is NaN: such words are not in the
   table (reftab_get), and the table stores the pole. */
static int ref_tgamma(mpfr_ptr y, mpfr_srcptr x, mpfr_rnd_t r) {
  if (mpfr_sgn(x) < 0 && mpfr_integer_p(x)) { mpfr_set_inf(y, 1); return 0; }
  return mpfr_gamma(y, x, r);
}
/* ln|Gamma|: mpfr_lgamma, not mpfr_lngamma, which is NaN where Gamma < 0 */
static int ref_lgamma(mpfr_ptr y, mpfr_srcptr x, mpfr_rnd_t r) {
  int sign;
  return mpfr_lgamma(y, &sign, x, r);
}
static const struct { const char *func; mpfr_fn ref; } refs[] = {
    {"sinf", mpfr_sin},     {"cosf", mpfr_cos},     {"tanf", mpfr_tan},     {"expf", mpfr_exp},
    {"exp2f", mpfr_exp2},   {"logf", mpfr_log},     {"log2f", mpfr_log2},   {"atanf", mpfr_atan},
    {"asinf", mpfr_asin},   {"acosf", mpfr_acos},   {"sinhf", mpfr_sinh},   {"coshf", mpfr_cosh},
    {"tanhf", mpfr_tanh},   {"asinhf", mpfr_asinh}, {"acoshf", mpfr_acosh}, {"atanhf", mpfr_atanh},
    {"sinpif", mpfr_sinpi}, {"cospif", mpfr_cospi}, {"tanpif", mpfr_tanpi},
    {"exp10f", mpfr_exp10}, {"expm1f", mpfr_expm1}, {"exp2m1f", mpfr_exp2m1}, {"exp10m1f", mpfr_exp10m1},
    {"log10f", mpfr_log10}, {"log1pf", mpfr_log1p}, {"log2p1f", mpfr_log2p1}, {"log10p1f", mpfr_log10p1},
    {"atanpif", mpfr_atanpi}, {"asinpif", mpfr_asinpi}, {"acospif", mpfr_acospi},
    {"erff", mpfr_erf}, {"cbrtf", mpfr_cbrt}, {"erfcf", mpfr_erfc}, {"rsqrtf", mpfr_rec_sqrt},
    {"tgammaf", ref_tgamma}, {"lgammaf", ref_lgamma},
};

#define MAXEXC (1u << 20)

static reftab_spec S;
static mpfr_fn REF;
static uint64_t N;
static int8_t *out; /* s, or 2 for an exception */
static int T;
static volatile int failed;
static reftab_exc *excs;
static uint32_t nexc;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;

static uint32_t word_at(uint64_t i) {
  for (int k = 0;; k++) {
    if (i < S.n[k]) return S.lo[k] + (uint32_t)i;
    i -= S.n[k];
  }
}

static void stop(const char *what, uint32_t w, long long d) {
  pthread_mutex_lock(&lock);
  if (!failed) fprintf(stderr, "\n%s(0x%08x): %s (%lld)\n", S.func, w, what, d);
  failed = 1;
  pthread_mutex_unlock(&lock);
}

static void *run(void *arg) {
  int id = (int)(intptr_t)arg;
  mpfr_set_emin(-148);
  mpfr_set_emax(128);
  mpfr_t x, y;
  mpfr_init2(x, 24);
  mpfr_init2(y, 24);
  for (uint64_t i = id; i < N && !failed; i += T) {
    uint32_t w = word_at(i);
    float xf = reftab_f(w);
    mpfr_set_flt(x, xf, MPFR_RNDN);
    int inex = REF(y, x, MPFR_RNDN);
    inex = mpfr_subnormalize(y, inex, MPFR_RNDN);
    float rn = mpfr_get_flt(y, MPFR_RNDN), A = S.approx(xf);
    if (mpfr_nan_p(y) || isnan(A)) { stop("NaN", w, 0); break; }
    if (rn == 0 && signbit(rn) && strcmp(S.func, "tanpif") && !reftab_zneg(&S, xf)) {
      stop("-0", w, 0);
      break;
    }
    if (rn == 0 && S.zsign && !signbit(rn) != !reftab_zneg(&S, xf)) { stop("the zero has not the sign of x", w, 0); break; }
    int s = inex > 0 ? -1 : inex < 0 ? 1 : 0;
    int64_t d = reftab_ord(rn) - reftab_ord(A);
    if (id == 0 && (i & 0x3ffffff) == 0) {
      fprintf(stderr, "\r%5.1f%%", 100.0 * (double)i / (double)N);
      fflush(stderr);
    }
    int ex = reftab_exact(&S, w);
    if (ex && s != 0) { stop("the rule says exact, but it is not", w, 0); break; }
    if (d == 0 && (s == 0) == ex) {
      out[i] = (int8_t)s;
      continue;
    }
    out[i] = 2;
    if (d < -100000000 || d > 100000000) { stop("the approximation is far off", w, d); break; }
    pthread_mutex_lock(&lock);
    if (nexc < MAXEXC) {
      excs[nexc].w = w;
      excs[nexc].c = (int32_t)(3 * d + s);
    }
    nexc++;
    pthread_mutex_unlock(&lock);
    if (nexc > MAXEXC) { stop("too many exceptions", w, d); break; }
  }
  mpfr_clears(x, y, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

static int by_word(const void *a, const void *b) {
  uint32_t x = ((const reftab_exc *)a)->w, y = ((const reftab_exc *)b)->w;
  return x < y ? -1 : x > y;
}

/* The bits of 2/pi of tests/reftab.h against MPFR. */
static void check_2pi(void) {
  mpfr_t p;
  mpfr_init2(p, 512);
  mpfr_const_pi(p, MPFR_RNDN);
  mpfr_ui_div(p, 2, p, MPFR_RNDN);
  for (int i = 0; i < 384; i++) {
    mpfr_mul_2ui(p, p, 1, MPFR_RNDN);
    int b = mpfr_cmp_ui(p, 1) >= 0;
    if (b) mpfr_sub_ui(p, p, 1, MPFR_RNDN);
    if (b != reftab_bit(i)) {
      fprintf(stderr, "bit %d of 2/pi is wrong in tests/reftab.h\n", i);
      exit(1);
    }
  }
  mpfr_clear(p);
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: %s FUNC OUT [threads [LO N]]\n", argv[0]); return 2; }
  const reftab_spec *sp = reftab_find(argv[1]);
  for (size_t k = 0; k < sizeof refs / sizeof *refs; k++)
    if (!strcmp(refs[k].func, argv[1])) REF = refs[k].ref;
  if (!sp || !REF) { fprintf(stderr, "no table of %s\n", argv[1]); return 2; }
  S = *sp;
  T = argc > 3 ? atoi(argv[3]) : 1;
  if (T < 1) T = 1;
  if (argc > 5) {
    S.nseg = 1;
    S.lo[0] = (uint32_t)strtoul(argv[4], NULL, 16);
    S.n[0] = (uint32_t)strtoul(argv[5], NULL, 16);
    if (S.sym && (S.lo[0] >> 31 || (S.lo[0] + S.n[0] - 1) >> 31)) {
      fprintf(stderr, "%s is odd or even: its table holds the words of |x|\n", S.func);
      return 2;
    }
  }
  for (int k = 0; k < S.nseg; k++) N += S.n[k];
  check_2pi();
  reftab_init();
  out = malloc(N);
  excs = malloc(sizeof *excs * MAXEXC);
  if (!out || !excs) { fprintf(stderr, "out of memory\n"); return 1; }
  pthread_t *th = calloc(T, sizeof *th);
  for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, run, (void *)(intptr_t)i);
  for (int i = 0; i < T; i++) pthread_join(th[i], NULL);
  fprintf(stderr, "\r");
  if (failed) return 1;
  /* the exceptions sorted, the bits packed */
  qsort(excs, nexc, sizeof *excs, by_word);
  uint64_t np = (N + 7) / 8, hist[4] = {0};
  uint8_t *pk = calloc(np, 1);
  if (!pk) { fprintf(stderr, "out of memory\n"); return 1; }
  for (uint64_t i = 0; i < N; i++) {
    hist[out[i] == 2 ? 3 : out[i] + 1]++;
    if (out[i] == 1) pk[i / 8] |= (uint8_t)(1u << (i % 8));
  }
  reftab_hdr h;
  memset(&h, 0, sizeof h);
  memcpy(h.magic, "MATHRIRT", 8);
  h.version = REFTAB_VERSION;
  h.approx_version = REFTAB_APPROX_VERSION;
  snprintf(h.func, sizeof h.func, "%s", S.func);
  h.sym = (uint32_t)S.sym;
  h.nseg = (uint32_t)S.nseg;
  for (int k = 0; k < S.nseg; k++) { h.seg_lo[k] = S.lo[k]; h.seg_n[k] = S.n[k]; }
  h.nexc = nexc;
  h.hash = reftab_fnv(reftab_fnv(REFTAB_FNV0, excs, sizeof *excs * nexc), pk, np);
  snprintf(h.mpfr, sizeof h.mpfr, "%s", mpfr_get_version());
  FILE *f = fopen(argv[2], "wb");
  if (!f || fwrite(&h, sizeof h, 1, f) != 1 || fwrite(excs, sizeof *excs, nexc, f) != nexc ||
      fwrite(pk, 1, np, f) != np || fclose(f)) {
    fprintf(stderr, "cannot write %s\n", argv[2]);
    return 1;
  }
  printf("%s: %llu words, hash %016llx; s = -1: %llu, 0 by the rule: %llu, +1: %llu; %u exceptions\n", S.func,
         (unsigned long long)N, (unsigned long long)h.hash, (unsigned long long)hist[0],
         (unsigned long long)hist[1], (unsigned long long)hist[2], nexc);
  for (uint32_t k = 0; k < nexc && k < 8; k++)
    printf("  0x%08x: c = %d\n", excs[k].w, excs[k].c);
  return 0;
}
