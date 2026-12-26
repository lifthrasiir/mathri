/* Exhaustive check of all the programs of one binary32 function of one argument, on every one of the
 * 2^32 words in one pass.
 *
 * What costs is the reference (tests/reftab.h: RN(f(x)) and the side of f(x), made with MPFR), over ten times
 * a call of an SPMD program.  So the words are taken in blocks: the reference of a block is computed
 * once, then every program runs on it, in each rounding mode it is tested in, and the results are
 * compared with what the reference requires.  A block is LANES strips of STRIP consecutive words,
 * the strips 2^32/LANES apart: an SPMD call takes a word of each strip (`far`: the lanes mostly take
 * different branches) or consecutive words of one (`near`).
 *
 * The programs come from a header that tools/check_c.py writes, given with -include, one line each:
 *
 *     #define PROGRAMS(PN, CR, IN) \
 *       PN(mathri_impl_expf_p3, 3, M, WIDE, SCALAR, FLAGS) ...
 *
 * PN: within 2^p ulp; CR: correctly rounded (p unused); IN: an interval version (p unused).  M is the
 * word of the bound |x| <= M of a program of part of the domain, else 0x7fffffff.  WIDE and SCALAR are
 * the modes that FN_xLANES and FN run in, FLAGS those in which the exception flags of FN are checked
 * (a subset of SCALAR): sets of the bits 1 RN, 2 RD, 4 RU, 8 RZ.
 *
 * What a result must be:
 *
 * CR  RN(f(x)), RD, RU or RZ by the mode, bit for bit; a NaN where f(x) is NaN.  In RN the special
 *     cases (non-finite x, x outside the domain, poles, the sign of a zero) are the ones that C's
 *     Annex F gives, stated below for each function and not taken from the table.  In RD, RU and RZ
 *     they are MPFR's, but for the zeros and poles of sinpi, cospi and tanpi, IEEE 754's words
 *     (tests/pif_ieee.h), and NaN, by the same rule as in RN (MPFR confirms one word of 4096).
 *     Past the table of tgamma (x >= 36, x <= -48) f(x) is an overflow, or a zero or the least subnormal.
 * PN  in every mode the special cases of Annex F, an infinity past the overflow threshold (tgamma and
 *     lgamma: or the largest finite value), and elsewhere a finite value within 2^p ulp of f(x)
 *     (Flocq's ulp: the grid spacing at f(x), 2^-149 below the normal range).  RN and the side tell
 *     the error to within half an ulp; a word whose error they do not place on one side of 2^p counts
 *     as undecided and fails the run.  The largest error is reported as its upper bound.
 * IN  lo = RD(f(x)) and hi = RU(f(x)), bit for bit, in every mode.  An exact f(x) should give
 *     lo = hi = f(x); [f(x)⁻, f(x)] and [f(x), f(x)⁺] keep the promise too and are only counted.  A NaN
 *     f(x) gives NaN at both ends.
 *
 * Every call must leave the rounding mode as it was.  The exception flags are those of C's Annex F
 * (F.10): no flag but inexact on a quiet NaN; invalid exactly where a non-NaN input gives a NaN;
 * divide-by-zero exactly at a pole; overflow exactly where a finite input gives an infinity
 * elsewhere, and in RD, RU and RZ where f(x) rounded in the mode with an unbounded exponent exceeds the
 * largest finite value (MPFR decides at that value); none of the three anywhere else.  Underflow is
 * required where the result is below 2^-126 and inexact, and allowed anywhere else (F.10 leaves an
 * undeserved one unspecified, as inexact, which is not checked).  A signaling NaN is unspecified
 * without FE_SNANS_ALWAYS_SIGNAL.  Where a strip requires no flag, the flags are read once, after
 * all of it: they are sticky.
 *
 * POLE: 0 none, 1 at +-0 (log, tgamma), 2 at +-1 (atanh), 3 at the odd multiples of 1/2 (tanpi),
 * 5 at -1 (log1p), 7 at +-0 and the negative integers (lgamma).
 *
 * Usage: exhaustive32 THREADS
 * Build: -include PROGRAMS_H -DLANES=L -DREFTAB=\"expf\" -DMATHRI_TEST_EXP (the function; sin by
 * default) -DPOLE=k, with MPFR (tools/check_c.py).  Not -frounding-math, with which the compiler would
 * compute the constants of the reference at every word: here only the calls run in another mode.
 * MATHRI_TEST_SAMPLE=N in the environment: on a sample of the words only (tests/sample32.h).
 * The last lines are `passed NAME`, `passed NAME, flags NOT as Annex F` or `FAILED NAME` for each program;
 * the exit status is 1 if one failed.
 */
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "mathri.h"
#include "mpfr_ref.h"
#include "pif_ieee.h"
#include "pool.h"
#include "reftab.h"
#include "sample32.h"

#ifndef REFTAB
#error "build with -DREFTAB=<the table name, quoted>"
#endif
#ifndef POLE
#define POLE 0
#endif
#define STRIP 256
#define BLOCK (LANES * STRIP)
#define NJOBS 1024

#define CAT2(a, b) a##b
#define CAT(a, b) CAT2(a, b)
#define VT CAT(mathri_f32x, LANES)
#define VT_IN CAT(VT, _in)

static float f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t u_of(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
#define NAN_WORD 0x7fc00000u
#define INF_WORD 0x7f800000u
#define SIGN 0x80000000u
/* a word, or NAN_WORD for every NaN */
static inline uint32_t canon(uint32_t u) { return (u & ~SIGN) > INF_WORD ? NAN_WORD : u; }

static const int modes[4] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const char *const mode_name[4] = {"RN", "RD", "RU", "RZ"};
enum { RN, RD, RU, RZ };

/* The flags: on x86 MXCSR's own (MinGW's fenv calls cost 100 ns, and its FE_* values are not
   MXCSR's bits), on AArch64 FPSR's (fenv's calls were half the time of asinf, whose words outside
   the domain are checked one by one), elsewhere fenv's. */
#if defined(__SSE2__) && (defined(__x86_64__) || defined(__i386__))
#include <xmmintrin.h>
enum { F_INV = 0x01, F_DZ = 0x04, F_OF = 0x08, F_UF = 0x10 };
#define FL_CLEAR() _mm_setcsr(_mm_getcsr() & ~0x3fu)
#define FL_TEST() ((int)_mm_getcsr())
#elif defined(__aarch64__) && defined(__GNUC__)
enum { F_INV = 0x01, F_DZ = 0x02, F_OF = 0x04, F_UF = 0x08 };
/* FPSR holds the sticky flags alone (and QC, of saturating integers) */
#define FL_CLEAR() __asm__ volatile("msr fpsr, xzr" ::: "memory")
static inline int FL_TEST(void) {
  uint64_t v;
  __asm__ volatile("mrs %0, fpsr" : "=r"(v) :: "memory");
  return (int)v;
}
#else
enum { F_INV = FE_INVALID, F_DZ = FE_DIVBYZERO, F_OF = FE_OVERFLOW, F_UF = FE_UNDERFLOW };
#define FL_CLEAR() feclearexcept(FE_ALL_EXCEPT)
#define FL_TEST() fetestexcept(FE_ALL_EXCEPT)
#endif

/* ---- the special cases of each function ---- */

/* ZERO_KEPT: f(+-0) = +-0.  OVF: the least x from which exp and its kin give +inf in round-to-nearest,
 * LOW their value at -inf.  HYP_POS, HYP_NEG: the words at +inf and -inf, and from |x| >= HYP_OVF on. */
#if defined MATHRI_TEST_COS
#define ZERO_KEPT 0
#elif defined MATHRI_TEST_TAN
#define ZERO_KEPT 1
#elif defined MATHRI_TEST_EXP2
#define ZERO_KEPT 0
#define OVF 128.0f
#define LOW 0u
#elif defined MATHRI_TEST_EXP
#define ZERO_KEPT 0
#define OVF 0x1.62e43p6f
#define LOW 0u
#elif defined MATHRI_TEST_EXP10
#define ZERO_KEPT 0
#define OVF 0x1.344136p5f
#define LOW 0u
#elif defined MATHRI_TEST_EXPM1
#define ZERO_KEPT 1
#define OVF 0x1.62e43p6f
#define LOW 0xbf800000u
#elif defined MATHRI_TEST_EXP2M1
#define ZERO_KEPT 1
#define OVF 128.0f
#define LOW 0xbf800000u
#elif defined MATHRI_TEST_EXP10M1
#define ZERO_KEPT 1
#define OVF 0x1.344136p5f
#define LOW 0xbf800000u
#elif defined MATHRI_TEST_LOG2 || defined MATHRI_TEST_LOG || defined MATHRI_TEST_LOG10
#define ZERO_KEPT 0
#define LOG_SPECIALS 1
#elif defined MATHRI_TEST_LOG1P || defined MATHRI_TEST_LOG2P1 || defined MATHRI_TEST_LOG10P1
#define ZERO_KEPT 1
#define LOG1P_SPECIALS 1
#elif defined MATHRI_TEST_ATAN
#define ZERO_KEPT 1
#define HYP_POS 0x3fc90fdbu
#define HYP_NEG 0xbfc90fdbu
#elif defined MATHRI_TEST_ATANPI
#define ZERO_KEPT 1
#define HYP_POS 0x3f000000u
#define HYP_NEG 0xbf000000u
#elif defined MATHRI_TEST_ASIN || defined MATHRI_TEST_ASINPI
#define ZERO_KEPT 1
#define ARC_SPECIALS 1
#elif defined MATHRI_TEST_ACOS || defined MATHRI_TEST_ACOSPI
#define ZERO_KEPT 0
#define ARC_SPECIALS 1
#elif defined MATHRI_TEST_SINH
#define ZERO_KEPT 1
#define HYP_POS 0x7f800000u
#define HYP_NEG 0xff800000u
#define HYP_OVF 0x1.65a9fap6f
#elif defined MATHRI_TEST_COSH
#define ZERO_KEPT 0
#define HYP_POS 0x7f800000u
#define HYP_NEG 0x7f800000u
#define HYP_OVF 0x1.65a9fap6f
#elif defined MATHRI_TEST_TANH || defined MATHRI_TEST_ERF
#define ZERO_KEPT 1
#define HYP_POS 0x3f800000u
#define HYP_NEG 0xbf800000u
#elif defined MATHRI_TEST_ERFC
#define ZERO_KEPT 0
#define HYP_POS 0u
#define HYP_NEG 0x40000000u
#elif defined MATHRI_TEST_ASINH || defined MATHRI_TEST_CBRT
#define ZERO_KEPT 1
#define HYP_POS 0x7f800000u
#define HYP_NEG 0xff800000u
#elif defined MATHRI_TEST_ACOSH
#define ZERO_KEPT 0
#define ACOSH_SPECIALS 1
#elif defined MATHRI_TEST_ATANH
#define ZERO_KEPT 1
#define ATANH_SPECIALS 1
#elif defined MATHRI_TEST_TGAMMA
#define ZERO_KEPT 0
#define TGAMMA_SPECIALS 1
#elif defined MATHRI_TEST_LGAMMA
#define ZERO_KEPT 0
#define LGAMMA_SPECIALS 1
#elif defined MATHRI_TEST_RSQRT
#define ZERO_KEPT 0
#define RSQRT_SPECIALS 1
#elif defined PIF_KIND
#define ZERO_KEPT 0 /* pif_special has them */
#else /* sin */
#define ZERO_KEPT 1
#endif
#ifndef HYP_OVF
#define HYP_OVF INFINITY
#endif

/* The result at the word w of x in round-to-nearest where Annex F tells it (NAN_WORD: a NaN), or -1. */
static inline int64_t special(float x, uint32_t w) {
  if (isnan(x)) return NAN_WORD;
#if defined OVF
  if (isinf(x)) return x > 0 ? INF_WORD : LOW;
#elif defined LOG_SPECIALS
  if (x < 0) return NAN_WORD;
  if (x == 0) return INF_WORD | SIGN;
  if (isinf(x)) return INF_WORD;
#elif defined ARC_SPECIALS
  if (!(fabsf(x) <= 1)) return NAN_WORD;
#elif defined HYP_POS
  if (fabsf(x) >= HYP_OVF) return x > 0 ? HYP_POS : HYP_NEG;
#elif defined ACOSH_SPECIALS
  if (!(x >= 1)) return NAN_WORD;
  if (isinf(x)) return INF_WORD;
#elif defined ATANH_SPECIALS
  if (!(fabsf(x) <= 1)) return NAN_WORD;
  if (fabsf(x) == 1) return INF_WORD | (w & SIGN);
#elif defined LOG1P_SPECIALS
  if (!(x >= -1)) return NAN_WORD;
  if (x == -1) return INF_WORD | SIGN;
  if (isinf(x)) return INF_WORD;
#elif defined TGAMMA_SPECIALS
  if (x < 0 && x == floorf(x)) return NAN_WORD;
  if (x == 0 || isinf(x)) return INF_WORD | (w & SIGN);
  /* past the table: from 36 on, +inf; to -48, |Gamma(x)| < 2^-170, 0 of the sign of Gamma(x),
   * (-1)^floor(x) */
  if (x >= 36) return INF_WORD;
  if (x <= -48) return ((int64_t)floorf(x) & 1) ? SIGN : 0;
#elif defined LGAMMA_SPECIALS
  if (isinf(x) || x == 0 || (x < 0 && x == floorf(x))) return INF_WORD;
#elif defined RSQRT_SPECIALS
  if (x < 0) return NAN_WORD;
  if (x == 0) return INF_WORD | (w & SIGN);
  if (isinf(x)) return 0;
#else
  if (isinf(x)) return NAN_WORD;
#endif
#ifdef PIF_KIND
  int64_t s = pif_special(PIF_KIND, x);
  if (s >= 0) return s;
#endif
  if (ZERO_KEPT && x == 0) return w;
  return -1;
}

/* What a PN program must give: P_WORD, the word pw in every mode; P_MAX, pw, an infinity, or the
 * largest finite value of its sign (both faithful); P_TINY, pw, a zero, or the least subnormal of its sign;
 * P_TAB, within 2^p ulp of f(x), which the table tells; P_NONE, unknown: fails. */
enum { P_NONE, P_WORD, P_TAB, P_MAX, P_TINY };
static inline int pn_rule(float x, uint32_t w, int64_t sp, int has, uint32_t *pw) {
#if defined TGAMMA_SPECIALS
  if (!isnan(x) && !isinf(x) && x != 0 && sp != NAN_WORD) {
    if (x >= 0x1.18522p5f || fabsf(x) <= 0x1p-128f) { *pw = INF_WORD | (w & SIGN); return P_MAX; }
    if (x <= -48) { *pw = (uint32_t)sp; return P_TINY; }
  }
#elif defined LGAMMA_SPECIALS
  if (isfinite(x) && x >= 0x1.895f1cp121f) { *pw = INF_WORD; return P_MAX; }
#elif defined OVF
  if (x >= OVF) { *pw = INF_WORD; return P_WORD; }
#endif
  (void)x;
  (void)w;
  if (sp >= 0) { *pw = (uint32_t)sp; return P_WORD; }
  *pw = 0;
  return has ? P_TAB : P_NONE;
}

/* ---- the programs ---- */

enum { K_PN, K_CR, K_IN };
typedef struct {
  const char *name;
  int kind, p;
  uint32_t m; /* the word of the bound on |x| */
  unsigned wide, scalar, flags;
  float (*fn)(float);
  mathri_f32_in (*fn_in)(float);
  void (*run)(const float *x, float *lo, float *hi); /* the SPMD version on a block */
} program;

#define RUN_F(NAME, p, m, wide, scalar, flags)                          \
  static void run_##NAME(const float *x, float *lo, float *hi) {        \
    (void)hi;                                                           \
    for (int i = 0; i < BLOCK; i += LANES) {                            \
      VT a;                                                             \
      memcpy(&a, x + i, sizeof a);                                      \
      VT r = CAT(NAME, CAT(_x, LANES))(a);                              \
      memcpy(lo + i, &r, sizeof r);                                     \
    }                                                                   \
  }
#define RUN_I(NAME, p, m, wide, scalar, flags)                          \
  static void run_##NAME(const float *x, float *lo, float *hi) {        \
    for (int i = 0; i < BLOCK; i += LANES) {                            \
      VT a;                                                             \
      memcpy(&a, x + i, sizeof a);                                      \
      VT_IN r = CAT(NAME, CAT(_x, LANES))(a);                           \
      memcpy(lo + i, &r.lo, sizeof r.lo);                               \
      memcpy(hi + i, &r.hi, sizeof r.hi);                               \
    }                                                                   \
  }
PROGRAMS(RUN_F, RUN_F, RUN_I)

#define ROW_P(NAME, p, m, wide, scalar, flags) {#NAME, K_PN, p, m, wide, scalar, flags, NAME, NULL, run_##NAME},
#define ROW_C(NAME, p, m, wide, scalar, flags) {#NAME, K_CR, p, m, wide, scalar, flags, NAME, NULL, run_##NAME},
#define ROW_I(NAME, p, m, wide, scalar, flags) {#NAME, K_IN, p, m, wide, scalar, flags, NULL, NAME, run_##NAME},
static const program programs[] = {PROGRAMS(ROW_P, ROW_C, ROW_I)};
#define NPROG ((int)(sizeof programs / sizeof *programs))

/* ---- the reference of a block, by strips ---- */

static reftab tab;
static uint64_t total; /* the words to test, a multiple of BLOCK (the last of a sample repeated) */

static uint32_t word_at(uint64_t i) {
  return (uint32_t)(!sample32_ks ? i : sample32_ks[i < sample32_n ? i : sample32_n - 1]);
}

typedef struct {
  uint32_t w[BLOCK];
  float x[BLOCK], far[BLOCK];
  float rn[BLOCK];
  int32_t side[BLOCK];
  uint8_t has[BLOCK], exact[BLOCK];
  uint32_t want[4][BLOCK]; /* of a CR program by mode; RD and RU are the ends of an IN program */
  uint8_t rule[BLOCK];     /* pn_rule */
  uint32_t pw[BLOCK], is_word[BLOCK], is_tab[BLOCK]; /* the last two: all ones or 0 */
  int32_t ord[BLOCK];      /* of rn */
  mpfr_t mx, my;
} ref;

typedef struct {
  uint64_t n, special, wrong, undecided, nonfinite, loose, lost;
  double worst;
  uint32_t worst_x, first;
} stat;

/* The kinds of fault of the flags, and the flag each concerns. */
enum { MISS_INV, MISS_DZ, MISS_OF, MISS_UF, SPUR_INV, SPUR_DZ, SPUR_OF, NAN_FLAG, NKIND };
static const char *const kind_name[NKIND] = {
  "missing invalid", "missing divbyzero", "missing overflow", "missing underflow",
  "spurious invalid", "spurious divbyzero", "spurious overflow", "a flag on a quiet NaN"};
typedef struct { uint64_t n[NKIND]; uint32_t first[NKIND]; int mode[NKIND]; } fstat;

typedef struct {
  uint64_t lo, hi, mpfr, bad_nan; /* blocks lo <= b < hi; words through MPFR; NaN rules it refutes */
  stat (*st)[2][4];               /* by program, wide or scalar, and mode */
  fstat *fl;
} job;

static inline int32_t ord32(uint32_t u) { return u & SIGN ? -(int32_t)(u & ~SIGN) : (int32_t)u; }

/* RD and RU of f(x) by MPFR, and whether f(x) is exact; NaN gives NaN. */
static void by_mpfr(ref *r, float x, float *rd, float *ru, int *exact) {
  mpfr_set_flt(r->mx, x, MPFR_RNDN); /* exact */
  int i1 = MPFR_REF(r->my, r->mx, MPFR_RNDD);
  i1 = mpfr_subnormalize(r->my, i1, MPFR_RNDD);
  *rd = mpfr_get_flt(r->my, MPFR_RNDN); /* exact */
  int i2 = MPFR_REF(r->my, r->mx, MPFR_RNDU);
  i2 = mpfr_subnormalize(r->my, i2, MPFR_RNDU);
  *ru = mpfr_get_flt(r->my, MPFR_RNDN);
  *exact = i1 == 0 && i2 == 0;
}

static void make_ref(job *j, ref *r, uint64_t b) {
  for (int l = 0; l < LANES; l++) {
    int s = l * STRIP, twin = !sample32_ks && tab.h.sym && l >= LANES / 2;
    uint32_t cur = 0;
    for (int i = s; i < s + STRIP; i++) {
      uint32_t w = r->w[i] = word_at((uint64_t)l * (total / LANES) + b * STRIP + (uint64_t)(i - s));
      float x = r->x[i] = f_of(w);
      r->far[(i - s) * LANES + l] = x;
      if (twin) { /* the strip of -x, and f is odd or even */
        int k = i - BLOCK / 2, odd = tab.h.sym == REFTAB_ODD;
        r->has[i] = r->has[k];
        r->rn[i] = odd ? -r->rn[k] : r->rn[k];
        r->side[i] = odd ? -r->side[k] : r->side[k];
      } else {
        int side = 0;
        r->rn[i] = 0;
        r->has[i] = (uint8_t)reftab_next(&tab, x, &r->rn[i], &side, &cur);
        r->side[i] = side;
      }
    }
  }
  for (int i = 0; i < BLOCK; i++) {
    uint32_t w = r->w[i];
    float x = r->x[i], rd, ru;
    int64_t sp = special(x, w);
    int exact = 0;
    if (sp == NAN_WORD) {
      rd = ru = NAN;
      if (w % 4096 == 1234) {
        by_mpfr(r, x, &rd, &ru, &exact);
        j->mpfr++;
        if (!isnan(rd) || !isnan(ru)) j->bad_nan++;
      }
    } else if (r->has[i]) {
      reftab_dir(r->rn[i], r->side[i], &rd, &ru);
      exact = r->side[i] == 0;
#ifdef TGAMMA_SPECIALS
    } else if (x >= 36 && isfinite(x)) { /* past the table */
      rd = FLT_MAX;
      ru = INFINITY;
    } else if (x <= -48 && isfinite(x)) {
      int neg = (int64_t)floorf(x) & 1;
      rd = neg ? -0x1p-149f : 0.0f;
      ru = neg ? -0.0f : 0x1p-149f;
#endif
    } else {
      j->mpfr++;
      by_mpfr(r, x, &rd, &ru, &exact);
    }
#ifdef PIF_KIND
    if (sp >= 0 && sp != NAN_WORD) { rd = ru = f_of((uint32_t)sp); exact = 1; }
#endif
    r->exact[i] = (uint8_t)exact;
    /* 0x7f800001 is no canon(): it fails where neither Annex F nor the table tells RN */
    r->want[RN][i] = sp >= 0 ? (uint32_t)sp : r->has[i] ? canon(u_of(r->rn[i])) : 0x7f800001u;
    r->want[RD][i] = canon(u_of(rd));
    r->want[RU][i] = canon(u_of(ru));
    /* toward zero: down above zero, up below (the zeros of reftab_dir carry the side) */
    r->want[RZ][i] = canon(u_of(signbit(rd) ? ru : rd));
    int rule = r->rule[i] = (uint8_t)pn_rule(x, w, sp, r->has[i], &r->pw[i]);
    r->is_word[i] = rule == P_WORD ? ~0u : 0;
    r->is_tab[i] = rule == P_TAB && isfinite(r->rn[i]) ? ~0u : 0;
    r->ord[i] = ord32(u_of(r->rn[i]));
  }
}

/* ---- the results ---- */

static void wrong(stat *s, uint64_t *count, uint32_t w) {
  if (!s->special && !s->wrong && !s->undecided && !s->nonfinite) s->first = w;
  ++*count;
}

static inline int inside(const program *p, uint32_t w) { return (w & ~SIGN) <= p->m; }

static void check_cr(const ref *r, const program *p, stat *s, const float *y, int m) {
  uint32_t u[BLOCK], bad = 0;
  memcpy(u, y, sizeof u);
  for (int i = 0; i < BLOCK; i++) bad |= canon(u[i]) ^ r->want[m][i];
  s->n += BLOCK;
  if (!bad) return;
  for (int i = 0; i < BLOCK; i++)
    if (inside(p, r->w[i]) && canon(u[i]) != r->want[m][i]) wrong(s, &s->wrong, r->w[i]);
}

static void check_in(const ref *r, stat *s, const float *lo, const float *hi) {
  uint32_t a[BLOCK], b[BLOCK], bad = 0;
  memcpy(a, lo, sizeof a);
  memcpy(b, hi, sizeof b);
  for (int i = 0; i < BLOCK; i++) bad |= (canon(a[i]) ^ r->want[RD][i]) | (canon(b[i]) ^ r->want[RU][i]);
  s->n += BLOCK;
  if (!bad) return;
  for (int i = 0; i < BLOCK; i++) {
    if (canon(a[i]) == r->want[RD][i] && canon(b[i]) == r->want[RU][i]) continue;
    float f = f_of(r->want[RD][i]); /* exact: f(x), and [f-, f] or [f, f+] by value */
    if (r->exact[i] && ((lo[i] == f && hi[i] == nextafterf(f, INFINITY)) ||
                        (hi[i] == f && lo[i] == nextafterf(f, -INFINITY)))) s->loose++;
    else wrong(s, &s->wrong, r->w[i]);
  }
}

/* One result of a PN program that the loop of check_pn does not settle. */
static void check_pn1(const ref *r, const program *p, stat *s, int i, float y) {
  uint32_t w = r->w[i], u = u_of(y), pw = r->pw[i];
  int ok;
  switch (r->rule[i]) {
  case P_WORD: ok = canon(u) == pw; break;
  case P_MAX: ok = u == pw || u == pw - 1; break;
  case P_TINY: ok = (u & ~1u) == pw; break;
  case P_NONE: wrong(s, &s->undecided, w); return;
  default: {
    if (!isfinite(y)) { wrong(s, &s->nonfinite, w); return; }
    double e;
    int v = reftab_within(r->rn[i], r->side[i], y, p->p, &e);
    if (v == 0) wrong(s, &s->undecided, w);
    if (v < 0) {
      wrong(s, &s->wrong, w);
      if (e <= ldexp(1.0, p->p)) e = nextafter(ldexp(1.0, p->p), INFINITY); /* surely over */
    }
    if (e > s->worst) { s->worst = e; s->worst_x = w; }
    return;
  }
  }
  if (!ok) wrong(s, &s->special, w);
}

static void check_pn(const ref *r, const program *p, stat *s, const float *y) {
  uint32_t u[BLOCK], ok[BLOCK], bad = 0;
  memcpy(u, y, sizeof u);
  /* Settled at once: the word required; and of a table word, RN, or its neighbour on the side of
   * f(x), whose errors are at most 1/2 and 1 ulp, and, in the binade of RN away from its lower end,
   * a value k steps away, whose error is at most k + 1/2, when an error of k + 1 has been met. */
  int32_t near = s->worst >= 1 ? 1 : 0, half = s->worst >= 0.5;
  int32_t far = s->worst >= 2 && s->worst <= ldexp(1.0, p->p) ? (int32_t)fmin(s->worst, 0x1p24) - 1 : 0;
  uint32_t m = p->m;
  for (int i = 0; i < BLOCK; i++) {
    uint32_t a = u[i] & ~SIGN, q = (uint32_t)r->ord[i];
    int32_t d = (int32_t)((uint32_t)ord32(u[i]) - q), ad = d < 0 ? -d : d;
    uint32_t v = (uint32_t)(r->ord[i] < 0 ? -r->ord[i] : r->ord[i]);
    uint32_t same = ((d == 0) & (half | (r->side[i] == 0))) | ((d == r->side[i]) & near);
    uint32_t bin = ((a ^ v) < 0x800000u) & (((a ^ v) & 0x7f800000u) == 0) & ((v & 0x7fffffu) != 0) &
                   ((ord32(u[i]) ^ r->ord[i]) >= 0) & (ad <= far) & (ad >= 0);
    uint32_t t = r->is_tab[i] & (0u - ((same | bin) & (a < INF_WORD)));
    uint32_t e = r->is_word[i] & (0u - (uint32_t)(canon(u[i]) == r->pw[i]));
    ok[i] = t | e | (0u - (uint32_t)((r->w[i] & ~SIGN) > m));
    bad |= ~ok[i];
  }
  s->n += BLOCK;
  if (!bad) return;
  for (int i = 0; i < BLOCK; i++)
    if (!ok[i]) check_pn1(r, p, s, i, y[i]);
}

/* ---- the exception flags ---- */

static int pole(float x) {
  switch (POLE) {
  case 1: return x == 0;
  case 2: return fabsf(x) == 1;
  case 3: return fabsf(x) < 0x1p23f && fmodf(fabsf(x), 1) == 0.5f;
  case 5: return x == -1;
  case 7: return x == 0 || (x < 0 && x == floorf(x));
  default: return 0;
  }
}

/* APPROX64: |f(x)| within a few 2^-53 relative (tests/reftab.h), for the families that overflow,
   so that overflows() calls MPFR only near 2^128 (1 to 4 us a call, on 2^30 words in two modes). */
#if defined MATHRI_TEST_EXP || defined MATHRI_TEST_EXPM1
#define APPROX64(x) rt_exp(x)
#elif defined MATHRI_TEST_EXP2 || defined MATHRI_TEST_EXP2M1
#define APPROX64(x) rt_exp2(x)
#elif defined MATHRI_TEST_EXP10 || defined MATHRI_TEST_EXP10M1
#define APPROX64(x) rt_exp10(x)
#elif defined MATHRI_TEST_SINH || defined MATHRI_TEST_COSH
#define APPROX64(x) (0.5 * rt_exp(fabsf(x))) /* e^-2|x| is far below 2^-53 near overflow */
#elif defined MATHRI_TEST_TGAMMA
/* not an approximation: 2^200 where |Gamma(x)| surely exceeds 2^128 (x >= 36, |x| <= 2^-129), 1
   where it is surely below FLT_MAX (2^-127 <= |x|, x < 35), and 2^128 (MPFR decides) between */
#define APPROX64(x)                                                                         \
  ((x) >= 36 || fabsf(x) <= 0x1p-129f ? 0x1p200                                             \
   : fabsf(x) >= 0x1p-127f && (x) < 35 ? 1.0 : 0x1p128)
#endif

/* Whether f(x), rounded in mode m to 24 bits with an unbounded exponent, exceeds the largest
   finite binary32 in magnitude. */
static int overflows(float x, int m) {
#ifdef APPROX64
  /* 2^-20 apart from the threshold, the approximation decides in every mode: past 2^128 every
     rounding is at least 2^128, below FLT_MAX none exceeds it */
  double ap = fabs(APPROX64(x));
  if (ap >= 0x1.00001p128) return 1;
  if (ap <= 0x1.fffffp127) return 0;
#endif
  static const mpfr_rnd_t rnds[4] = {MPFR_RNDN, MPFR_RNDD, MPFR_RNDU, MPFR_RNDZ};
  /* by_mpfr works in binary32's exponent range */
  mpfr_exp_t e0 = mpfr_get_emin(), e1 = mpfr_get_emax();
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  mpfr_t a, b;
  mpfr_init2(a, 24);
  mpfr_init2(b, 24);
  mpfr_set_flt(a, x, MPFR_RNDN);
  MPFR_REF(b, a, rnds[m]);
  int r = mpfr_cmpabs_ui(b, 0) > 0 && mpfr_number_p(b) &&
          mpfr_cmp_d(b, FLT_MAX) * (mpfr_sgn(b) > 0 ? 1 : -1) > 0;
  mpfr_clears(a, b, (mpfr_ptr)0);
  mpfr_set_emin(e0);
  mpfr_set_emax(e1);
  return r;
}

/* A fault of kind k at the word w in mode m. */
static void note(fstat *f, int k, uint32_t w, int m) {
  if (f->n[k]++ == 0) { f->first[k] = w; f->mode[k] = m; }
}

/* The flags fl that the call at word i of the block, with result y in mode m, raised. */
static void check_flags(const ref *r, fstat *f, int i, float y, int fl, int m) {
  uint32_t w = r->w[i];
  float x = r->x[i];
  if (isnan(x)) {
    if ((w & 0x400000u) && (fl & (F_INV | F_DZ | F_OF | F_UF))) note(f, NAN_FLAG, w, m);
    return;
  }
  int inv = isnan(y);
  int dz = !inv && isinf(y) && !isinf(x) && pole(x);
  int of = !inv && !isinf(x) && !pole(x) &&
           (isinf(y) || (m != RN && fabsf(y) == FLT_MAX && overflows(x, m)));
  if (inv && !(fl & F_INV)) note(f, MISS_INV, w, m);
  if (dz && !(fl & F_DZ)) note(f, MISS_DZ, w, m);
  if (of && !(fl & F_OF)) note(f, MISS_OF, w, m);
  if (!inv && (fl & F_INV)) note(f, SPUR_INV, w, m);
  if (!dz && (fl & F_DZ)) note(f, SPUR_DZ, w, m);
  if (!of && (fl & F_OF)) note(f, SPUR_OF, w, m);
  if (!(fl & F_UF) && !inv && fabsf(y) < 0x1p-126f && r->has[i] && r->side[i] != 0)
    note(f, MISS_UF, w, m);
}

/* Whether no word of the strip at s requires a flag for its result y (or, y NULL, for the correctly
 * rounded result in mode m), and none forbids one that another may raise. *no: the flags that no
 * word may raise.  A largest finite value may be an overflow. */
static int quiet(const ref *r, int s, const float *y, int m, int *no) {
  int nans = 0, plain = 0;
  for (int i = s; i < s + STRIP; i++) {
    uint32_t a = (y ? u_of(y[i]) : r->want[m][i]) & ~SIGN, w = r->w[i] & ~SIGN;
    nans += w > INF_WORD && (w & 0x400000u);
    plain += w <= INF_WORD && a < 0x7f7fffffu && (a >= 0x800000u || !r->has[i] || r->side[i] == 0);
  }
  *no = F_INV | F_DZ | F_OF | (nans ? F_UF : 0);
  return nans == STRIP || plain == STRIP;
}

/* The scalar function on the block, in mode m, and its flags if asked. */
static void run_scalar(const ref *r, const program *p, stat *s, fstat *f, int m, float *lo, float *hi) {
  int flags = p->flags >> m & 1, fl[BLOCK], one[LANES], all[LANES], no;
  float x[BLOCK];
  for (int i = 0; i < BLOCK; i++) x[i] = inside(p, r->w[i]) ? r->x[i] : 0;
  for (int l = 0; l < LANES; l++) one[l] = flags && !quiet(r, l * STRIP, NULL, m, &no);
  fesetround(modes[m]);
  for (int l = 0; l < LANES; l++) {
    int a = l * STRIP, b = a + STRIP;
    if (p->kind == K_IN) {
      for (int i = a; i < b; i++) {
        mathri_f32_in v = p->fn_in(x[i]);
        lo[i] = v.lo;
        hi[i] = v.hi;
      }
    } else if (one[l]) {
      for (int i = a; i < b; i++) {
        FL_CLEAR();
        lo[i] = p->fn(x[i]);
        fl[i] = FL_TEST();
      }
    } else {
      if (flags) FL_CLEAR();
      for (int i = a; i < b; i++) lo[i] = p->fn(x[i]);
      all[l] = flags ? FL_TEST() : 0;
    }
    if (fegetround() != modes[m]) { s->lost++; fesetround(modes[m]); }
  }
  fesetround(FE_TONEAREST);
  if (!flags) return;
  for (int l = 0; l < LANES; l++) {
    int a = l * STRIP, b = a + STRIP;
    if (!one[l]) {
      if (quiet(r, a, lo, m, &no) && !(all[l] & no)) continue;
      /* some word requires a flag, or raised one that it may not */
      fesetround(modes[m]);
      for (int i = a; i < b; i++) {
        FL_CLEAR();
        lo[i] = p->fn(x[i]);
        fl[i] = FL_TEST();
      }
      fesetround(FE_TONEAREST);
    }
    for (int i = a; i < b; i++)
      if (inside(p, r->w[i])) check_flags(r, f, i, lo[i], fl[i], m);
  }
}

/* ---- the pass ---- */

static pthread_mutex_t progress = PTHREAD_MUTEX_INITIALIZER;
static int done;
static time_t start, told;

static void check(const ref *r, const program *p, stat *s, const float *lo, const float *hi, int m) {
  if (p->kind == K_CR) check_cr(r, p, s, lo, m);
  else if (p->kind == K_IN) check_in(r, s, lo, hi);
  else check_pn(r, p, s, lo);
}

static void *run(void *arg) {
  job *j = arg;
  ref *r = malloc(sizeof *r);
  if (!r) { fprintf(stderr, "exhaustive32: out of memory\n"); exit(2); }
  /* binary32's exponent range: mpfr_subnormalize then rounds exactly as binary32 does */
  mpfr_set_emin(-148);
  mpfr_set_emax(128);
  mpfr_init2(r->mx, 24);
  mpfr_init2(r->my, 24);
  float lo[BLOCK], hi[BLOCK], t[BLOCK], x[BLOCK];
  for (uint64_t b = j->lo; b < j->hi; b++) {
    make_ref(j, r, b);
    for (int k = 0; k < NPROG; k++) {
      const program *p = &programs[k];
      for (int m = 0; m < 4; m++) {
        if (p->wide >> m & 1) {
          stat *s = &j->st[k][0][m];
          int far = p->kind == K_PN || (p->kind == K_CR && m == RN);
          const float *in = far ? r->far : r->x;
          if (p->m != 0x7fffffffu) {
            for (int i = 0; i < BLOCK; i++) x[i] = inside(p, u_of(in[i])) ? in[i] : 0;
            in = x;
          }
          fesetround(modes[m]);
          p->run(in, far ? t : lo, hi);
          if (fegetround() != modes[m]) s->lost++;
          fesetround(FE_TONEAREST);
          if (far)
            for (int l = 0; l < LANES; l++)
              for (int i = 0; i < STRIP; i++) lo[l * STRIP + i] = t[i * LANES + l];
          check(r, p, s, lo, hi, m);
        }
        if (p->scalar >> m & 1) {
          stat *s = &j->st[k][1][m];
          run_scalar(r, p, s, &j->fl[k], m, lo, hi);
          check(r, p, s, lo, hi, m);
        }
      }
    }
  }
  mpfr_clears(r->mx, r->my, (mpfr_ptr)0);
  mpfr_free_cache();
  free(r);
  pthread_mutex_lock(&progress);
  done++;
  time_t now = time(NULL);
  if (now - told >= 30) {
    told = now;
    fprintf(stderr, "  %s: %d%% after %ld s\n", REFTAB, done * 100 / NJOBS, (long)(now - start));
  }
  pthread_mutex_unlock(&progress);
  return NULL;
}

/* The totals of one program and mode; whether it passed. */
static int report(const job *jobs, int k, int scalar, int m) {
  const program *p = &programs[k];
  stat a = {0};
  for (int i = 0; i < NJOBS; i++) {
    const stat *s = &jobs[i].st[k][scalar][m];
    if ((s->special || s->wrong || s->undecided || s->nonfinite) && !a.special && !a.wrong &&
        !a.undecided && !a.nonfinite) a.first = s->first;
    a.n += s->n; a.special += s->special; a.wrong += s->wrong; a.undecided += s->undecided;
    a.nonfinite += s->nonfinite; a.loose += s->loose; a.lost += s->lost;
    if (s->worst > a.worst) { a.worst = s->worst; a.worst_x = s->worst_x; }
  }
  printf("%s (x%d, %s): %llu words, %llu wrong", p->name, scalar ? 1 : LANES, mode_name[m],
         (unsigned long long)a.n, (unsigned long long)(a.wrong + a.special + a.nonfinite));
  if (a.special || a.nonfinite)
    printf(" (%llu special cases, %llu not finite)", (unsigned long long)a.special,
           (unsigned long long)a.nonfinite);
  if (a.undecided) printf(", %llu undecided by the table", (unsigned long long)a.undecided);
  if (a.loose) printf(", %llu exact results not tight", (unsigned long long)a.loose);
  if (a.lost) printf(", the rounding mode changed in %llu blocks", (unsigned long long)a.lost);
  int ok = !a.wrong && !a.special && !a.nonfinite && !a.undecided && !a.lost;
  if (!ok && !(a.lost && !a.wrong && !a.special && !a.nonfinite && !a.undecided))
    printf(" (first at 0x%08x, %a)", a.first, (double)f_of(a.first));
  if (p->kind == K_PN)
    printf("; max error %.4f ulp at %a (0x%08x), bound 2^%d", a.worst, (double)f_of(a.worst_x), a.worst_x, p->p);
  printf("\n");
  return ok;
}

static int report_flags(const job *jobs, int k) {
  int bad = 0;
  printf("%s flags:", programs[k].name);
  for (int q = 0; q < NKIND; q++) {
    uint64_t n = 0;
    uint32_t first = 0;
    int fm = 0;
    for (int i = 0; i < NJOBS; i++) {
      const fstat *f = &jobs[i].fl[k];
      if (f->n[q] && !n) { first = f->first[q]; fm = f->mode[q]; }
      n += f->n[q];
    }
    if (!n) continue;
    printf(" %llu %s (first %08x, %a, in %s);", (unsigned long long)n, kind_name[q], first,
           (double)f_of(first), mode_name[fm]);
    bad = 1;
  }
  printf(bad ? "\n" : " ok\n");
  return !bad;
}

int main(int argc, char **argv) {
  int T = argc > 1 ? atoi(argv[1]) : 8;
  start = told = time(NULL);
  reftab_load(&tab, REFTAB);
  sample32_init((uint64_t)1 << 32, sample32_word);
  total = ((sample32_ks ? sample32_n : (uint64_t)1 << 32) + BLOCK - 1) / BLOCK * BLOCK;
  static job jobs[NJOBS];
  for (int i = 0; i < NJOBS; i++) {
    jobs[i].lo = total / BLOCK * (uint64_t)i / NJOBS;
    jobs[i].hi = total / BLOCK * (uint64_t)(i + 1) / NJOBS;
    jobs[i].st = calloc((size_t)NPROG, sizeof *jobs[i].st);
    jobs[i].fl = calloc((size_t)NPROG, sizeof *jobs[i].fl);
    if (!jobs[i].st || !jobs[i].fl) { fprintf(stderr, "exhaustive32: out of memory\n"); return 2; }
  }
  pool_run(jobs, sizeof jobs[0], NJOBS, T, run);
  uint64_t mp = 0, bad_nan = 0;
  for (int i = 0; i < NJOBS; i++) { mp += jobs[i].mpfr; bad_nan += jobs[i].bad_nan; }
  printf("%s: %llu words against the table %s (MPFR %s), %llu of them through MPFR, in %ld s\n", REFTAB,
         (unsigned long long)total, REFTAB, tab.h.mpfr, (unsigned long long)mp, (long)(time(NULL) - start));
  if (bad_nan) printf("%llu words where MPFR gives a number and this test expects NaN\n", (unsigned long long)bad_nan);
  int verdict[NPROG], failed = 0;
  for (int k = 0; k < NPROG; k++) {
    int ok = !bad_nan, fl = 1;
    for (int m = 0; m < 4; m++)
      for (int sc = 0; sc < 2; sc++)
        if ((sc ? programs[k].scalar : programs[k].wide) >> m & 1) ok &= report(jobs, k, sc, m);
    if (programs[k].flags) fl = report_flags(jobs, k);
    /* only a correctly rounded function promises Annex F's flags */
    verdict[k] = !ok || (!fl && programs[k].kind == K_CR) ? 0 : fl ? 1 : 2;
    failed |= !verdict[k];
  }
  for (int k = 0; k < NPROG; k++)
    printf("%s %s%s\n", verdict[k] ? "passed" : "FAILED", programs[k].name,
           verdict[k] == 2 ? ", flags NOT as Annex F" : "");
  return failed;
}
