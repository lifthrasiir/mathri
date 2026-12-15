/* C side of tests/DiffEval2.lean: the same pairs through one generated function of two binary32
 * arguments (FN), or binary64 with -DMATHRI_TEST_F64, the same lines. Build once per function with
 * -DFN=name; -DMATHRI_TEST_IN for an interval version, whose line ends with lo and hi;
 * -DMATHRI_TEST_INT for a function of a float or double and a long long (pown). */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mathri.h"

#define STR2(x) #x
#define STR(x) STR2(x)

#ifdef MATHRI_TEST_F64
typedef double T;
typedef uint64_t W;
#define FMT "%016" PRIx64
#define EXP 0x7FF0000000000000u
static const W fixed[] = {0x0000000000000000u, 0x8000000000000000u, 0x7FF0000000000000u,
  0xFFF0000000000000u, 0x7FF8000000000000u, 0x0000000000000001u, 0x000FFFFFFFFFFFFFu,
  0x3FF0000000000000u, 0x7FEFFFFFFFFFFFFFu};
#else
typedef float T;
typedef uint32_t W;
#define FMT "%08" PRIx32
#define EXP 0x7F800000u
static const W fixed[] = {0x00000000, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000,
  0x00000001, 0x007FFFFF, 0x3F800000, 0x7F7FFFFF};
#endif
enum { NF = sizeof fixed / sizeof fixed[0] };

#ifdef MATHRI_TEST_INT
static const uint64_t fixedn[] = {0, 1, (uint64_t)-1, 2, (uint64_t)-2, 3, (uint64_t)-3, 0x1000001,
  0x20000000000001u, 0x7FFFFFFFFFFFFFFFu, 0x8000000000000000u};
enum { NN = sizeof fixedn / sizeof fixedn[0] };

static void linen(W w, uint64_t v) {
  T x;
  W u;
  memcpy(&x, &w, sizeof x);
#ifdef MATHRI_TEST_IN
#ifdef MATHRI_TEST_F64
  mathri_f64_in z = FN(x, (long long)v);
#else
  mathri_f32_in z = FN(x, (long long)v);
#endif
  W u2;
  memcpy(&u, &z.lo, sizeof u);
  memcpy(&u2, &z.hi, sizeof u2);
  printf("%s " FMT " %016" PRIx64 " " FMT " " FMT "\n", STR(FN), w, v, u, u2);
#else
  T z = FN(x, (long long)v);
  memcpy(&u, &z, sizeof u);
  printf("%s " FMT " %016" PRIx64 " " FMT "\n", STR(FN), w, v, u);
#endif
}
#endif

static void line(W w, W v) {
  T x, y;
  W u;
  memcpy(&x, &w, sizeof x);
  memcpy(&y, &v, sizeof y);
#ifdef MATHRI_TEST_IN
#ifdef MATHRI_TEST_F64
  mathri_f64_in z = FN(x, y);
#else
  mathri_f32_in z = FN(x, y);
#endif
  W u2;
  memcpy(&u, &z.lo, sizeof u);
  memcpy(&u2, &z.hi, sizeof u2);
  printf("%s " FMT " " FMT " " FMT " " FMT "\n", STR(FN), w, v, u, u2);
#else
  T z = FN(x, y);
  memcpy(&u, &z, sizeof u);
  printf("%s " FMT " " FMT " " FMT "\n", STR(FN), w, v, u);
#endif
}

static uint64_t s = 12345;
/* the next word: one step of the LCG for binary32, two (high, then low half) for binary64 */
static W next(void) {
  W w = 0;
  for (unsigned k = 0; k < sizeof(W) / 4; k++) {
    s = (s * 1103515245 + 12345) % 4294967296u;
    w = (W)(((uint64_t)w << 16) << 16) | (W)s;
  }
  return w;
}

#ifdef MATHRI_TEST_INT
static uint32_t step(void) {
  s = (s * 1103515245 + 12345) % 4294967296u;
  return (uint32_t)s;
}
#endif

int main(int argc, char **argv) {
  unsigned long n = argc > 1 ? strtoul(argv[1], NULL, 10) : 1000;
#ifdef MATHRI_TEST_INT
  /* every special word with every special integer, then x from the LCG and an integer of 64 random
     bits, of 32, or in [-300, 300] */
  for (int i = 0; i < NF; i++)
    for (int j = 0; j < NN; j++) linen(fixed[i], fixedn[j]);
  for (unsigned long i = 0; i < n; i++) {
    W w = next();
    uint64_t hi = step(), lo = step(), v = hi << 32 | lo;
    switch (step() % 4) {
    case 0: break;
    case 1: v = (uint64_t)(int64_t)(int32_t)(uint32_t)lo; break;
    default: v = (uint64_t)((int64_t)(v % 601) - 300); break;
    }
    linen(w, v);
  }
  return 0;
#endif
  for (int i = 0; i < NF; i++)
    for (int j = 0; j < NF; j++) line(fixed[i], fixed[j]);
  for (unsigned long i = 0; i < n; i++) {
    W w = next(), v = next();
    s = (s * 1103515245 + 12345) % 4294967296u;
    /* half of the pairs with the same exponent */
    line(w, s % 2 == 0 ? v : ((w & EXP) | (v & ~EXP)));
  }
  return 0;
}
