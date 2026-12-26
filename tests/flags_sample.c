/* The floating-point exception flags of a function FN of binary64 (with -DF64) or of two arguments
 * (with -DARGS2), against C's Annex F (F.10), as tests/exhaustive32.c checks a binary32 function on
 * every word, here on sampled inputs: the special values and the thresholds of every function,
 * all their pairs for two arguments, then N random ones (random words, random magnitudes around 1,
 * random subnormals, and those again among the special values).
 *
 * No flag but inexact on a quiet NaN; invalid exactly where non-NaN arguments give a NaN;
 * divide-by-zero exactly at a pole (POLE), overflow exactly where finite arguments give an
 * infinity elsewhere; underflow where the result is below the least normal and inexact. A tiny
 * nonzero result is inexact but for hypot (-DHYPOT), where it is checked exactly, and exp2 (-DEXP2),
 * exact at the integers; a zero result
 * from finite arguments whose first is not zero is an underflow with -DZERO_UF (exp, exp2 and exp10,
 * whose zero is below the least subnormal; log10p1 of the least subnormals; atan2(y, x), whose y/x
 * is). Inexact is not checked, and
 * neither are signaling NaNs.
 *
 * POLE: 0 none, 1 at +-0 (log), 2 at +-1 (atanh), 3 at the odd multiples of 1/2 (tanpi), 4 at
 * (+-0, y) for finite y < 0 (pow, powr; two arguments), 5 at -1 (log1p), 6 at (-1, n) for n < 0
 * (compoundn), 7 at +-0 and the negative integers (lgamma). A tiny nonzero result of pow and powr
 * (-DPOW) is exact where x^y computed in binary64 (binary32) or binary80 (binary64) is; one of rootn
 * (-DROOTN) where n = 1, or n = -1 and x·y = 1; one of compoundn (-DCOMPOUND) where (1 + x)^n
 * computed in binary80 is. A zero result of compoundn from a finite x other than 0 and -1 is an
 * underflow.
 *
 * With -DINTARG (and -DARGS2) the second argument is an int64_t (pown): the sampled values are
 * rounded to integers below 2^62 in magnitude, infinities and NaN dropped.
 *
 * With -DMATHRI_TEST_DIR (a function correctly rounded in every mode; -frounding-math), every input
 * is also checked in round-down, round-up and round-toward-zero, where an overflow may give the
 * largest finite value: overflow is required where the result is infinite, and not reported as
 * spurious where it is the largest finite value.
 *
 * Usage: flags_sample N   Build: -DFN=name [-DF64] [-DARGS2 [-DINTARG]] [-DPOLE=k] [-DZERO_UF]
 * [-DHYPOT] [-DEXP2] [-DPOW] [-DROOTN] [-DCOMPOUND] [-DMATHRI_TEST_DIR]
 * (tools/check_c64.py, tools/checklib.py).
 */
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mathri.h"

#ifndef FN
#error "build with -DFN=<function name>"
#endif
#ifndef POLE
#define POLE 0
#endif
#ifdef ARGS2
#define NARG 2
#else
#define NARG 1
#endif
#if defined(__SSE2__) && (defined(__x86_64__) || defined(__i386__))
#include <xmmintrin.h>
enum { F_INV = 0x01, F_DZ = 0x04, F_OF = 0x08, F_UF = 0x10 };
#define FL_CLEAR() _mm_setcsr(_mm_getcsr() & ~0x3fu)
#define FL_TEST() ((int)_mm_getcsr())
#else
enum { F_INV = FE_INVALID, F_DZ = FE_DIVBYZERO, F_OF = FE_OVERFLOW, F_UF = FE_UNDERFLOW };
#define FL_CLEAR() feclearexcept(FE_ALL_EXCEPT)
#define FL_TEST() fetestexcept(FE_ALL_EXCEPT)
#endif
#define STR2(x) #x
#define STR(x) STR2(x)

#ifdef F64
typedef double T;
typedef uint64_t U;
#define MINN DBL_MIN
#define MAXF DBL_MAX
#define SUBS 1074 /* the least subnormal is 2^-SUBS */
#define QBIT (UINT64_C(1) << 51)
#define MANT ((UINT64_C(1) << 52) - 1)
#else
typedef float T;
typedef uint32_t U;
#define MINN FLT_MIN
#define MAXF FLT_MAX
#define SUBS 149
#define QBIT (UINT32_C(1) << 22)
#define MANT ((UINT32_C(1) << 23) - 1)
#endif

#ifdef INTARG
T FN(T, int64_t);
#elif defined ARGS2
T FN(T, T);
#else
T FN(T);
#endif

static T of_u(U u) { T x; memcpy(&x, &u, sizeof x); return x; }
static U u_of(T x) { U u; memcpy(&u, &x, sizeof u); return u; }

static uint64_t seed = 0x9e3779b97f4a7c15u;
static uint64_t rnd(void) {
  seed ^= seed << 13;
  seed ^= seed >> 7;
  seed ^= seed << 17;
  return seed;
}

/* The special values: both signs of each. */
static T sp[128];
static int nsp;
static void add(double x) {
  sp[nsp++] = (T)x;
  sp[nsp++] = -(T)x;
}

static int pole(const T *args) {
  double a = fabs((double)args[0]);
  switch (POLE) {
  case 4: return NARG == 2 && a == 0 && isfinite(args[NARG - 1]) && args[NARG - 1] < 0;
  case 1: return a == 0;
  case 2: return a == 1;
  case 3: return a < 0x1p60 && a - floor(a) == 0.5;
  case 5: return NARG == 1 && args[0] == -1;
  case 6: return NARG == 2 && args[0] == -1 && args[NARG - 1] < 0;
  case 7: return NARG == 1 && (a == 0 || (args[0] < 0 && args[0] == floor(args[0])));
  default: return 0;
  }
}

/* A tiny nonzero result: inexact, but for hypot, which is exact when k^2 = m^2 + n^2 in units of
   the least subnormal (both arguments are then subnormal or zero, as the result is), and for exp2,
   which is exact at the integers. */
static int tiny_inexact(const T *a, T y) {
#ifdef HYPOT
  unsigned __int128 m = (uint64_t)ldexp(fabs((double)a[0]), SUBS);
  unsigned __int128 n = (uint64_t)ldexp(fabs((double)a[1]), SUBS);
  unsigned __int128 k = (uint64_t)ldexp(fabs((double)y), SUBS);
  return k * k != m * m + n * n;
#elif defined EXP2
  (void)y;
  return a[0] != floor(a[0]);
#elif defined POW && NARG == 2
  long double r = powl((long double)a[0], (long double)a[1]);
  return r != (long double)y;
#elif defined ROOTN && NARG == 2
  /* rootn: a result below the least normal needs |n| = 1; x itself for n = 1, 1/x for n = -1 */
  return a[1] == 1 ? 0 : a[1] == -1 ? (long double)a[0] * (long double)y != 1.0L : 1;
#elif defined COMPOUND && NARG == 2
  long double r = powl(1.0L + (long double)a[0], (long double)a[1]);
  return r != (long double)y;
#else
  (void)a;
  (void)y;
  return 1;
#endif
}

enum { MISS_INV, MISS_DZ, MISS_OF, MISS_UF, SPUR_INV, SPUR_DZ, SPUR_OF, NAN_FLAG, NKIND };
static const char *kind_name[NKIND] = {
  "missing invalid", "missing divbyzero", "missing overflow", "missing underflow",
  "spurious invalid", "spurious divbyzero", "spurious overflow", "a flag on a quiet NaN"};
static unsigned long long count[NKIND];
static T first[NKIND][NARG];

static void note(int k, const T *a) {
  if (count[k]++ == 0) memcpy(first[k], a, sizeof first[k]);
}

#ifdef MATHRI_TEST_DIR
static const int modes[4] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
#define NMODES 4
#else
#define NMODES 1
#endif

static void check1(const T *a0, int m);

static void check(const T *a0) {
  for (int m = 0; m < NMODES; m++) check1(a0, m);
}

static void check1(const T *a0, int m) {
  T a[NARG];
  memcpy(a, a0, sizeof a);
#ifdef INTARG
  /* the integer: a T of an integer value, so that the tests below read it as they read y */
  if (!isfinite(a[1])) return;
  a[1] = (T)fmax(-0x1p62, fmin(0x1p62, rint((double)a[1])));
#endif
  int nan = 0, snan = 0, fin = 1;
  for (int i = 0; i < NARG; i++) {
    nan |= isnan(a[i]) != 0;
    snan |= isnan(a[i]) && !(u_of(a[i]) & QBIT);
    fin &= isfinite(a[i]) != 0;
  }
  if (snan) return;
#ifdef MATHRI_TEST_DIR
  fesetround(modes[m]);
#endif
  FL_CLEAR();
#ifdef INTARG
  T y = FN(a[0], (int64_t)a[1]);
#elif defined ARGS2
  T y = FN(a[0], a[1]);
#else
  T y = FN(a[0]);
#endif
  int fl = FL_TEST();
#ifdef MATHRI_TEST_DIR
  fesetround(FE_TONEAREST);
#endif
  int maxf = m != 0 && fabs((double)y) == (double)MAXF; /* an overflow in a directed mode, or not */
  /* hypot(inf, NaN) is inf, but a NaN argument raises nothing either way */
  if (nan) {
    if (fl & (F_INV | F_DZ | F_OF | F_UF)) note(NAN_FLAG, a);
    return;
  }
  int inv = isnan(y) != 0;
  int dz = !inv && isinf(y) && fin && (NARG == 1 || POLE == 4 || POLE == 6) && pole(a);
  int of = !inv && isinf(y) && fin && !dz;
  if (inv && !(fl & F_INV)) note(MISS_INV, a);
  if (dz && !(fl & F_DZ)) note(MISS_DZ, a);
  if (of && !(fl & F_OF)) note(MISS_OF, a);
  if (!inv && (fl & F_INV)) note(SPUR_INV, a);
  if (!dz && (fl & F_DZ)) note(SPUR_DZ, a);
  if (!of && !maxf && (fl & F_OF)) note(SPUR_OF, a);
  int uf = !inv && y != 0 && fabs((double)y) < MINN && tiny_inexact(a, y);
#ifdef ZERO_UF
  uf |= y == 0 && fin && a[0] != 0;
#endif
#ifdef COMPOUND
  uf |= y == 0 && fin && a[0] != 0 && a[0] != -1; /* compoundn(-1, n > 0) is an exact +0 */
#endif
  if (uf && !(fl & F_UF)) note(MISS_UF, a);
}

static T pick(void) {
  uint64_t r = rnd();
  switch (r & 7) {
  case 0: case 1: return sp[(r >> 8) % (uint64_t)nsp];
  case 2: return of_u((U)rnd());
  case 3: return of_u((U)(rnd() & MANT) | (U)((U)(r >> 63) << (sizeof(U) * 8 - 1)));
  default: { /* a magnitude 2^-16 .. 2^16, times 64 at times */
    double m = (double)(rnd() >> 11) * 0x1p-53;
    return (T)((r & 8 ? -1 : 1) * ldexp(m, (int)((r >> 8) % 33) - 16) * (r & 16 ? 64 : 1));
  }
  }
}

int main(int argc, char **argv) {
  long n = argc > 1 ? atol(argv[1]) : 1000000;
  /* zeros, subnormals, the least normal, around 1, halves, infinities, NaN */
  add(0);
  add(MINN);
  add(MINN / 2);
  add((double)MINN * (1 - 0x1p-20));
  add((double)of_u(1));
  add((double)of_u(2));
  add(1);
  add(nextafter(1, 2));
  add(nextafter(1, 0));
  add(0.5);
  add(1.5);
  add(2);
  add(2.5);
  add(INFINITY);
  add(NAN);
  add(MAXF);
  /* thresholds: exp, exp2, exp10, sinh, cosh overflow and underflow; tiny inputs */
#ifdef F64
  add(308.25);
  add(323.6);
  add(709.78);
  add(710.5);
  add(745.2);
  add(1024);
  add(1075);
  add(1e300);
  add(0x1p-600);
  add(0x1p-1000);
  add(0x1p-1020);
#else
  add(38.53);
  add(45.2);
  add(88.8);
  add(89.5);
  add(104);
  add(128);
  add(150);
  add(1e30);
  add(0x1p-70);
  add(0x1p-120);
  add(0x1p-125);
#endif
  for (int i = 0; i < nsp; i++) {
#ifdef ARGS2
    for (int j = 0; j < nsp; j++) {
      T a[2] = {sp[i], sp[j]};
      check(a);
    }
#else
    check(&sp[i]);
#endif
  }
  for (long k = 0; k < n; k++) {
    T a[NARG];
    for (int i = 0; i < NARG; i++) a[i] = pick();
    check(a);
  }
  int bad = 0;
  printf("%s:", STR(FN));
  for (int k = 0; k < NKIND; k++) {
    if (!count[k]) continue;
    printf(" %llu %s (", count[k], kind_name[k]);
    for (int i = 0; i < NARG; i++) printf(i ? ", %a" : "%a", (double)first[k][i]);
    printf(");");
    bad = 1;
  }
  printf(bad ? "\n" : " ok\n");
  return bad;
}
