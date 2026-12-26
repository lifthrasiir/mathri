/* The public names against the programs they run (mathri_exports, mathri_impls): every name and
 * SPMD version gives the bits of its program on special and random words (pairs of them for the
 * functions of two arguments, and of a float or double and an int64_t). Also: every program a
 * name runs is enumerated, and every program that is not a work version is run by some name, in
 * scalar code or in an SPMD version.
 * Build with -DMATHRI_IMPLS=1. Usage: exports [WORDS] */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#if MATHRI_TEST_SPECIAL /* the special functions (tools/check_ext.py) */
#include "mathri_special.h"
#define mathri_impls mathri_special_impls
#define mathri_nimpls mathri_special_nimpls
#define mathri_exports mathri_special_exports
#define mathri_nexports mathri_special_nexports
#else
#include "mathri.h"
#endif

static uint64_t s = 0x9e3779b97f4a7c15u;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }

static const uint32_t special32[] = {0, 0x80000000u, 0x7f800000u, 0xff800000u, 0x7fc00000u,
                                     0x00000001u, 0x3f800000u, 0x3f000000u, 0x40490fdbu, 0x4b400000u};
static const uint64_t special64[] = {0, 0x8000000000000000u, 0x7ff0000000000000u,
                                     0xfff0000000000000u, 0x7ff8000000000000u, 1, 0x3ff0000000000000u,
                                     0x3fe0000000000000u, 0x400921fb54442d18u, 0x4330000000000000u};

static uint32_t w32(long k) { return k < 10 ? special32[k] : (uint32_t)rnd(); }
static uint64_t w64(long k) { return k < 10 ? special64[k] : rnd(); }

/* R is the result type: T, or the pair of an interval version (acc -2). */
#define RUN(T, W, L, wf) RUNR(T, T, W, L, wf)
#define RUNR(T, R, W, L, wf)                                                                 \
  do {                                                                                       \
    R (*f)(T) = (R (*)(T))e->fn, (*g)(T) = (R (*)(T))p->fn;                                  \
    for (long k = 0; k < n; k++) {                                                           \
      W w[L];                                                                                \
      T x;                                                                                   \
      R y, z;                                                                                \
      for (int i = 0; i < L; i++) w[i] = wf(k * L + i < 10 ? k * L + i : 10);               \
      memcpy(&x, w, sizeof x);                                                               \
      y = f(x);                                                                              \
      z = g(x);                                                                              \
      if (memcmp(&y, &z, sizeof y) != 0) {                                                   \
        fprintf(stderr, "%s (x%d) differs from %s\n", e->name, e->lanes, p->name);           \
        return 1;                                                                            \
      }                                                                                      \
    }                                                                                        \
  } while (0)

/* The same for two arguments: the second word of each lane follows the first. R is the result
   type: T, or the pair of an interval version (acc -2). */
#define RUN2(T, W, L, wf) RUN2R(T, T, W, L, wf)
#define RUN2R(T, R, W, L, wf)                                                                \
  do {                                                                                       \
    R (*f)(T, T) = (R (*)(T, T))e->fn, (*g)(T, T) = (R (*)(T, T))p->fn;                      \
    for (long k = 0; k < n; k++) {                                                           \
      W w[L], v[L];                                                                          \
      T x, x2;                                                                               \
      R y, z;                                                                                \
      for (int i = 0; i < L; i++) {                                                          \
        long j = k * L + i;                                                                  \
        w[i] = wf(j < 100 ? j / 10 : 10);                                                    \
        v[i] = wf(j < 100 ? j % 10 : 10);                                                    \
      }                                                                                      \
      memcpy(&x, w, sizeof x);                                                               \
      memcpy(&x2, v, sizeof x2);                                                             \
      y = f(x, x2);                                                                          \
      z = g(x, x2);                                                                          \
      if (memcmp(&y, &z, sizeof y) != 0) {                                                   \
        fprintf(stderr, "%s (x%d) differs from %s\n", e->name, e->lanes, p->name);          \
        return 1;                                                                            \
      }                                                                                      \
    }                                                                                        \
  } while (0)

/* A float or double and an int64_t (pown): the exponents are small and special integers, then
   random words. I is int64_t or the vector of L int64_t. */
static const int64_t specialn[] = {0, 1, -1, 2, -2, 3, -3, 1LL << 53, INT64_MAX, INT64_MIN};
static int64_t wn(long k) { return k < 10 ? specialn[k] : (int64_t)rnd(); }
#define RUNN(T, I, W, L, wf) RUNNR(T, T, I, W, L, wf)
#define RUNNR(T, R, I, W, L, wf)                                                             \
  do {                                                                                       \
    R (*f)(T, I) = (R (*)(T, I))e->fn, (*g)(T, I) = (R (*)(T, I))p->fn;                      \
    for (long k = 0; k < n; k++) {                                                           \
      W w[L];                                                                                \
      int64_t v[L];                                                                          \
      T x;                                                                                   \
      R y, z;                                                                                \
      I m;                                                                                   \
      for (int i = 0; i < L; i++) {                                                          \
        long j = k * L + i;                                                                  \
        w[i] = wf(j < 100 ? j / 10 : 10);                                                    \
        v[i] = wn(j < 100 ? j % 10 : 10);                                                    \
      }                                                                                      \
      memcpy(&x, w, sizeof x);                                                               \
      memcpy(&m, v, sizeof m);                                                               \
      y = f(x, m);                                                                           \
      z = g(x, m);                                                                           \
      if (memcmp(&y, &z, sizeof y) != 0) {                                                   \
        fprintf(stderr, "%s (x%d) differs from %s\n", e->name, e->lanes, p->name);          \
        return 1;                                                                            \
      }                                                                                      \
    }                                                                                        \
  } while (0)

static int checkn(const mathri_export *e, const mathri_impl *p, long n) {
  if (p->acc == -2) {
    if (p->bits == 64) {
      switch (e->lanes) {
      case 1: RUNNR(double, mathri_f64_in, int64_t, uint64_t, 1, w64); break;
      case 2: RUNNR(mathri_f64x2, mathri_f64x2_in, mathri_i64x2, uint64_t, 2, w64); break;
#ifdef MATHRI_VEC256
      case 4: RUNNR(mathri_f64x4, mathri_f64x4_in, mathri_i64x4, uint64_t, 4, w64); break;
#endif
#ifdef MATHRI_VEC512
      case 8: RUNNR(mathri_f64x8, mathri_f64x8_in, mathri_i64x8, uint64_t, 8, w64); break;
#endif
      default: fprintf(stderr, "%s: %d lanes?\n", e->name, e->lanes); return 1;
      }
      return 0;
    }
    switch (e->lanes) {
    case 1: RUNNR(float, mathri_f32_in, int64_t, uint32_t, 1, w32); break;
    case 4: RUNNR(mathri_f32x4, mathri_f32x4_in, mathri_i64x4, uint32_t, 4, w32); break;
#ifdef MATHRI_VEC256
    case 8: RUNNR(mathri_f32x8, mathri_f32x8_in, mathri_i64x8, uint32_t, 8, w32); break;
#endif
#ifdef MATHRI_VEC512
    case 16: RUNNR(mathri_f32x16, mathri_f32x16_in, mathri_i64x16, uint32_t, 16, w32); break;
#endif
    default: fprintf(stderr, "%s: %d lanes?\n", e->name, e->lanes); return 1;
    }
    return 0;
  }
  if (p->bits == 32) {
    switch (e->lanes) {
    case 1: RUNN(float, int64_t, uint32_t, 1, w32); break;
    case 4: RUNN(mathri_f32x4, mathri_i64x4, uint32_t, 4, w32); break;
#ifdef MATHRI_VEC256
    case 8: RUNN(mathri_f32x8, mathri_i64x8, uint32_t, 8, w32); break;
#endif
#ifdef MATHRI_VEC512
    case 16: RUNN(mathri_f32x16, mathri_i64x16, uint32_t, 16, w32); break;
#endif
    default: fprintf(stderr, "%s: %d lanes?\n", e->name, e->lanes); return 1;
    }
  } else {
    switch (e->lanes) {
    case 1: RUNN(double, int64_t, uint64_t, 1, w64); break;
    case 2: RUNN(mathri_f64x2, mathri_i64x2, uint64_t, 2, w64); break;
#ifdef MATHRI_VEC256
    case 4: RUNN(mathri_f64x4, mathri_i64x4, uint64_t, 4, w64); break;
#endif
#ifdef MATHRI_VEC512
    case 8: RUNN(mathri_f64x8, mathri_i64x8, uint64_t, 8, w64); break;
#endif
    default: fprintf(stderr, "%s: %d lanes?\n", e->name, e->lanes); return 1;
    }
  }
  return 0;
}

static int check2(const mathri_export *e, const mathri_impl *p, long n) {
  if (p->acc == -2) {
    if (p->bits == 64) {
      switch (e->lanes) {
      case 1: RUN2R(double, mathri_f64_in, uint64_t, 1, w64); break;
      case 2: RUN2R(mathri_f64x2, mathri_f64x2_in, uint64_t, 2, w64); break;
#ifdef MATHRI_VEC256
      case 4: RUN2R(mathri_f64x4, mathri_f64x4_in, uint64_t, 4, w64); break;
#endif
#ifdef MATHRI_VEC512
      case 8: RUN2R(mathri_f64x8, mathri_f64x8_in, uint64_t, 8, w64); break;
#endif
      default: fprintf(stderr, "%s: %d lanes?\n", e->name, e->lanes); return 1;
      }
      return 0;
    }
    switch (e->lanes) {
    case 1: RUN2R(float, mathri_f32_in, uint32_t, 1, w32); break;
    case 4: RUN2R(mathri_f32x4, mathri_f32x4_in, uint32_t, 4, w32); break;
#ifdef MATHRI_VEC256
    case 8: RUN2R(mathri_f32x8, mathri_f32x8_in, uint32_t, 8, w32); break;
#endif
#ifdef MATHRI_VEC512
    case 16: RUN2R(mathri_f32x16, mathri_f32x16_in, uint32_t, 16, w32); break;
#endif
    default: fprintf(stderr, "%s: %d lanes?\n", e->name, e->lanes); return 1;
    }
    return 0;
  }
  if (p->bits == 32) {
    switch (e->lanes) {
    case 1: RUN2(float, uint32_t, 1, w32); break;
    case 4: RUN2(mathri_f32x4, uint32_t, 4, w32); break;
#ifdef MATHRI_VEC256
    case 8: RUN2(mathri_f32x8, uint32_t, 8, w32); break;
#endif
#ifdef MATHRI_VEC512
    case 16: RUN2(mathri_f32x16, uint32_t, 16, w32); break;
#endif
    default: fprintf(stderr, "%s: %d lanes?\n", e->name, e->lanes); return 1;
    }
  } else {
    switch (e->lanes) {
    case 1: RUN2(double, uint64_t, 1, w64); break;
    case 2: RUN2(mathri_f64x2, uint64_t, 2, w64); break;
#ifdef MATHRI_VEC256
    case 4: RUN2(mathri_f64x4, uint64_t, 4, w64); break;
#endif
#ifdef MATHRI_VEC512
    case 8: RUN2(mathri_f64x8, uint64_t, 8, w64); break;
#endif
    default: fprintf(stderr, "%s: %d lanes?\n", e->name, e->lanes); return 1;
    }
  }
  return 0;
}

static int check(const mathri_export *e, const mathri_impl *p, long n) {
  if (p->args == 2) return check2(e, p, n);
  if (p->args == 3) return checkn(e, p, n);
  if (p->acc == -2) {
    if (p->bits == 64) {
      switch (e->lanes) {
      case 1: RUNR(double, mathri_f64_in, uint64_t, 1, w64); break;
      case 2: RUNR(mathri_f64x2, mathri_f64x2_in, uint64_t, 2, w64); break;
#ifdef MATHRI_VEC256
      case 4: RUNR(mathri_f64x4, mathri_f64x4_in, uint64_t, 4, w64); break;
#endif
#ifdef MATHRI_VEC512
      case 8: RUNR(mathri_f64x8, mathri_f64x8_in, uint64_t, 8, w64); break;
#endif
      default: fprintf(stderr, "%s: %d lanes?\n", e->name, e->lanes); return 1;
      }
      return 0;
    }
    switch (e->lanes) {
    case 1: RUNR(float, mathri_f32_in, uint32_t, 1, w32); break;
    case 4: RUNR(mathri_f32x4, mathri_f32x4_in, uint32_t, 4, w32); break;
#ifdef MATHRI_VEC256
    case 8: RUNR(mathri_f32x8, mathri_f32x8_in, uint32_t, 8, w32); break;
#endif
#ifdef MATHRI_VEC512
    case 16: RUNR(mathri_f32x16, mathri_f32x16_in, uint32_t, 16, w32); break;
#endif
    default: fprintf(stderr, "%s: %d lanes?\n", e->name, e->lanes); return 1;
    }
    return 0;
  }
  if (p->bits == 32) {
    switch (e->lanes) {
    case 1: RUN(float, uint32_t, 1, w32); break;
    case 4: RUN(mathri_f32x4, uint32_t, 4, w32); break;
#ifdef MATHRI_VEC256
    case 8: RUN(mathri_f32x8, uint32_t, 8, w32); break;
#endif
#ifdef MATHRI_VEC512
    case 16: RUN(mathri_f32x16, uint32_t, 16, w32); break;
#endif
    default: fprintf(stderr, "%s: %d lanes?\n", e->name, e->lanes); return 1;
    }
  } else {
    switch (e->lanes) {
    case 1: RUN(double, uint64_t, 1, w64); break;
    case 2: RUN(mathri_f64x2, uint64_t, 2, w64); break;
#ifdef MATHRI_VEC256
    case 4: RUN(mathri_f64x4, uint64_t, 4, w64); break;
#endif
#ifdef MATHRI_VEC512
    case 8: RUN(mathri_f64x8, uint64_t, 8, w64); break;
#endif
    default: fprintf(stderr, "%s: %d lanes?\n", e->name, e->lanes); return 1;
    }
  }
  return 0;
}

int main(int argc, char **argv) {
  long n = argc > 1 ? atol(argv[1]) : 1000;
  unsigned char *used = calloc(mathri_nimpls, 1);
  for (unsigned i = 0; i < mathri_nexports; i++) {
    const mathri_export *e = &mathri_exports[i];
    const mathri_impl *p = 0;
    for (unsigned j = 0; j < mathri_nimpls; j++)
      if (!strcmp(mathri_impls[j].name, e->impl) && mathri_impls[j].lanes == e->lanes) {
        p = &mathri_impls[j];
        used[j] = 1;
      }
    if (!p) {
      fprintf(stderr, "%s (x%d): runs %s, which is not enumerated\n", e->name, e->lanes, e->impl);
      return 1;
    }
    if (p->flags & MATHRI_IMPL_WORK) {
      fprintf(stderr, "%s (x%d): runs the work version %s\n", e->name, e->lanes, e->impl);
      return 1;
    }
    if (check(e, p, n)) return 1;
  }
  /* A program counts as run when a name runs it in scalar code or in some SPMD version: a rung may
     run one program in scalar code and another in the SPMD versions (Registry.rungAt), and each
     is tested as itself, its SPMD versions against its own scalar code. */
  for (unsigned j = 0; j < mathri_nimpls; j++) {
    if (mathri_impls[j].flags & (MATHRI_IMPL_WORK | MATHRI_IMPL_OFF)) continue;
    int run = 0;
    for (unsigned k = 0; k < mathri_nimpls && !run; k++)
      run = used[k] && !strcmp(mathri_impls[k].name, mathri_impls[j].name);
    if (!run) {
      fprintf(stderr, "%s: no public name runs it\n", mathri_impls[j].name);
      return 1;
    }
  }
  printf("%u public names (%u programs): each as its program on %ld words\n", mathri_nexports,
         mathri_nimpls, n);
  return 0;
}
