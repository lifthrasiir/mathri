/* Hand-written, not generated: mathri-emit leaves this file alone.

   What the generated C stands on: the build contract the proofs need (checked where C can see it),
   the rounding-mode guard and its cold paths, the exception flags, the bit casts and the square
   root. The printer (Mathri/Emit/C.lean) calls these names and assumes the meaning its module
   documentation states; a change here is a change to that trusted base. internal.h includes it
   after mathri.h and tables.h; the vector layer (generated) follows. */
#ifndef MATHRI_PRELUDE_H
#define MATHRI_PRELUDE_H

#include "mathri.h"
#include "tables.h"
#include <stdint.h>
#include <float.h>
#include <limits.h>

#if !defined(FLT_EVAL_METHOD) || FLT_EVAL_METHOD != 0
#error "mathri: the proofs assume FLT_EVAL_METHOD == 0"
#endif
/* MATHRI_FMA and MATHRI_IMPLS: mathri.h (Mathri.Emit.fmaMacro, implsMacro). */
/* The programs: static, called only by the public names, unless the tests ask for them. A program
   that another runs outside round-to-nearest (MATHRI_RM_ALT) is hidden instead: MATHRI_IMPL_ALT. */
#if MATHRI_IMPLS
#define MATHRI_IMPL __attribute__((noinline))
#define MATHRI_IMPL_ALT __attribute__((noinline))
#else
#define MATHRI_IMPL static __attribute__((noinline, unused))
#define MATHRI_IMPL_ALT MATHRI_HIDDEN __attribute__((noinline))
#endif
/* A scalar program raises the exception flags of the operations on its path only (C's Annex F).
   clang's default, -ffp-exception-behavior=ignore, lets it run the operations of a branch not
   taken (a division whose divisor is zero there raises divide-by-zero); MATHRI_FP_EXCEPT, first in
   every scalar function, forbids it. GCC's default, -ftrapping-math, does already. The SPMD
   versions leave their flags unspecified. */
#if defined(__clang__)
#define MATHRI_FP_EXCEPT _Pragma("clang fp exceptions(maytrap)")
#else
#define MATHRI_FP_EXCEPT
#endif
#if defined(__FAST_MATH__)
#error "mathri: -ffast-math invalidates the proofs"
#endif
#if INT_MAX != 0x7fffffff
#error "mathri: int must be 32 bits"
#endif
/* GCC ignores the pragma (and warns): there the documented flag -ffp-contract=off does it. */
#if !defined(__GNUC__) || defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#endif

/* The rounding-mode guard: the proofs hold in round-to-nearest, so with MATHRI_RM_GUARD (the
   default) every function checks the mode on entry and, in any other, sets round-to-nearest, calls
   itself again and restores the mode (on x86 the rounding bits only, keeping the flags raised
   meanwhile). -DMATHRI_RM_GUARD=0 drops it for callers that never leave round-to-nearest. */
#ifndef MATHRI_RM_GUARD
#define MATHRI_RM_GUARD 1
#endif
#if MATHRI_RM_GUARD
#if defined(__aarch64__)
typedef uint64_t mathri_rm_t;
static inline __attribute__((always_inline)) mathri_rm_t mathri_rm_get(void) {
  uint64_t c;
  __asm__ volatile("mrs %0, fpcr" : "=r"(c));
  return c;
}
#define MATHRI_RM_NOT_RN() ((mathri_rm_get() & (UINT64_C(3) << 22)) != 0)
static inline mathri_rm_t mathri_rm_set_rn(void) {
  uint64_t c = mathri_rm_get();
  __asm__ volatile("msr fpcr, %0" : : "r"(c & ~(UINT64_C(3) << 22)) : "memory");
  return c;
}
static inline void mathri_rm_restore(mathri_rm_t c) {
  __asm__ volatile("msr fpcr, %0" : : "r"(c) : "memory");
}
/* The exception flags (FPSR). */
typedef uint64_t mathri_fl_t;
static inline mathri_fl_t mathri_fl_get(void) {
  uint64_t s;
  __asm__ volatile("mrs %0, fpsr" : "=r"(s));
  return s;
}
static inline void mathri_fl_set(mathri_fl_t s) {
  __asm__ volatile("msr fpsr, %0" : : "r"(s) : "memory");
}
/* The directed mode of a saved FPCR: 1 down, 2 up, 3 toward zero (RMode 2, 1, 3). */
static inline int mathri_rm_dir(mathri_rm_t c) {
  int r = (int)(c >> 22) & 3;
  return r == 1 ? 2 : r == 2 ? 1 : r;
}
#elif defined(__x86_64__) || defined(__i386__)
/* Reading MXCSR costs about 4.7 ns per call in throughput on Zen 5; one addition tells the mode
   instead: {1, -1} + {1.5*2^-24, -1.5*2^-24} is {1+u, -(1+u)} (u = 2^-23) in round-to-nearest
   only (RU {1+u, -1}, RD {1, -(1+u)}, RZ {1, -1}). It raises the inexact flag. With AVX it is the
   VEX encoding: a legacy SSE instruction among AVX ones, with the upper halves of the registers
   dirty, pays a state transition (older Intel cores) or a merge with the old upper bits, a false
   dependency (Skylake and later). */
typedef float mathri_rm_v4f __attribute__((vector_size(16)));
static inline __attribute__((always_inline)) int mathri_rm_not_rn(void) {
  mathri_rm_v4f a = {1.0f, -1.0f, 0.0f, 0.0f}, b = {0x1.8p-24f, -0x1.8p-24f, 0.0f, 0.0f};
  uint64_t u;
#if defined(__AVX__)
  __asm__ volatile("vaddps %1, %0, %0" : "+x"(a) : "x"(b));
#else
  __asm__ volatile("addps %1, %0" : "+x"(a) : "x"(b));
#endif
  __builtin_memcpy(&u, &a, 8);
  return u != UINT64_C(0xbf8000013f800001);
}
#define MATHRI_RM_NOT_RN() mathri_rm_not_rn()
typedef uint32_t mathri_rm_t;
static inline __attribute__((always_inline)) mathri_rm_t mathri_rm_get(void) {
  uint32_t c;
  __asm__ volatile("stmxcsr %0" : "=m"(c));
  return c;
}
static inline mathri_rm_t mathri_rm_set_rn(void) {
  uint32_t c = mathri_rm_get(), n = c & ~0x6000u;
  __asm__ volatile("ldmxcsr %0" : : "m"(n) : "memory");
  return c;
}
static inline void mathri_rm_restore(mathri_rm_t c) {
  uint32_t n = (mathri_rm_get() & ~0x6000u) | (c & 0x6000u);
  __asm__ volatile("ldmxcsr %0" : : "m"(n) : "memory");
}
/* The exception flags, with the rest of MXCSR: set back in the same rounding mode. */
typedef uint32_t mathri_fl_t;
#define mathri_fl_get mathri_rm_get
static inline void mathri_fl_set(mathri_fl_t s) {
  __asm__ volatile("ldmxcsr %0" : : "m"(s) : "memory");
}
/* The directed mode of a saved MXCSR: 1 down, 2 up, 3 toward zero (its RC field). */
static inline int mathri_rm_dir(mathri_rm_t c) { return (int)(c >> 13) & 3; }
#else
#error "mathri: no rounding-mode guard for this target; define MATHRI_RM_GUARD=0 and call in round-to-nearest only"
#endif
#endif
/* MATHRI_RM_RETRY(S, T, f) declares the program `S T f(T x)` and defines the cold f__rn, which runs
   it in round-to-nearest and restores the mode; the empty asm statements keep the computation
   between the two. MATHRI_RM_RETRY2 is for `f(T x, T y)`, MATHRI_RM_RETRYI2(S, T, I, f) for
   `f(T x, I n)` (I a long long or a vector of them); MATHRI_RM_RETRYN, MATHRI_RM_RETRYN2 and
   MATHRI_RM_RETRYNI2 for a program that can fail, which takes the public name first;
   MATHRI_RM_RETRYR and MATHRI_RM_RETRYR2 for a result of another type R (the interval versions).
   MATHRI_RM_ENTRY(f, args) begins the program: in any mode but round-to-nearest it returns
   f__rn(args). MATHRI_RM_ALT(g, args) begins a program in binary32 arithmetic instead: in any mode
   but round-to-nearest it returns g(args), a program of the same function that keeps a promise at
   least as strong in every mode (Mathri.AltMode32), with no change of mode.
   MATHRI_RM_DIR(S, T, f, g, R, O) declares `S T f(T x)` too, but its cold f__rn returns the result
   rounded in the caller's mode: in round-to-nearest it runs g, a strict interval version of the
   same function (result R), whose ends are the directed roundings (its flags, which no promise
   states, are dropped: mathri_fl_get, mathri_fl_set), and returns the end the mode selects
   (Mathri.F32.sel, Mathri.F64.sel): lo down, hi up, toward zero lo when its sign bit is clear and hi
   otherwise. Its flags come from the ends and the arguments (mathri_rm_dir_flags_float,
   mathri_rm_dir_flags_double), with no call of the round-to-nearest program f. O, an expression of
   the arguments that runs in round-to-nearest when one end only is infinite, tells whether the
   exact result then reaches 2^128 (binary64: 2^1024) in magnitude, where the end of the largest finite
   magnitude overflows too (0 for a function whose result never passes the largest finite value).
   MATHRI_RM_DIRV does the same on vectors, I the signed integer vectors of the lanes' width, with
   unspecified flags (no O). MATHRI_RM_DIR2 and MATHRI_RM_DIRV2 are for `f(T x, T y)`,
   MATHRI_RM_DIRI2 and MATHRI_RM_DIRVI2 for `f(T x, I n)` (M the signed integer vectors of the float
   lanes' width). MATHRI_RM_DIRN2 and MATHRI_RM_DIRVN2 are MATHRI_RM_DIR2 and MATHRI_RM_DIRV2 for a
   program that can fail, which takes the public name first and ignores it there: the interval
   version does not fail. MATHRI_RM_DIRNI2 and MATHRI_RM_DIRVNI2 are MATHRI_RM_DIRI2 and
   MATHRI_RM_DIRVI2 for a program that can fail whose interval version can fail too (`pown` for
   |n| > 2^53): a run of the interval version that cannot decide stops in mathri_fail under the
   interval version's name, and one that returns gives the directed rounding. */
#if MATHRI_RM_GUARD
#define MATHRI_RM_RUN(T, call, ...) \
  mathri_rm_t c = mathri_rm_set_rn(); \
  __VA_ARGS__ \
  T r = call; \
  __asm__ volatile("" : "+m"(r)); \
  mathri_rm_restore(c); \
  return r;
#define MATHRI_RM_RETRY(S, T, f) S T f(T x); \
  static __attribute__((noinline, cold)) T f##__rn(T x) { \
    MATHRI_RM_RUN(T, f(x), __asm__ volatile("" : "+m"(x));) \
  }
#define MATHRI_RM_RETRY2(S, T, f) S T f(T x, T y); \
  static __attribute__((noinline, cold)) T f##__rn(T x, T y) { \
    MATHRI_RM_RUN(T, f(x, y), __asm__ volatile("" : "+m"(x)); __asm__ volatile("" : "+m"(y));) \
  }
#define MATHRI_RM_RETRYN(S, T, f) S T f(const char *mathri_fn, T x); \
  static __attribute__((noinline, cold)) T f##__rn(const char *mathri_fn, T x) { \
    MATHRI_RM_RUN(T, f(mathri_fn, x), __asm__ volatile("" : "+m"(x));) \
  }
#define MATHRI_RM_RETRYN2(S, T, f) S T f(const char *mathri_fn, T x, T y); \
  static __attribute__((noinline, cold)) T f##__rn(const char *mathri_fn, T x, T y) { \
    MATHRI_RM_RUN(T, f(mathri_fn, x, y), __asm__ volatile("" : "+m"(x)); __asm__ volatile("" : "+m"(y));) \
  }
#define MATHRI_RM_RETRYI2(S, T, I, f) S T f(T x, I n); \
  static __attribute__((noinline, cold)) T f##__rn(T x, I n) { \
    MATHRI_RM_RUN(T, f(x, n), __asm__ volatile("" : "+m"(x)); __asm__ volatile("" : "+m"(n));) \
  }
#define MATHRI_RM_RETRYNI2(S, T, I, f) S T f(const char *mathri_fn, T x, I n); \
  static __attribute__((noinline, cold)) T f##__rn(const char *mathri_fn, T x, I n) { \
    MATHRI_RM_RUN(T, f(mathri_fn, x, n), __asm__ volatile("" : "+m"(x)); __asm__ volatile("" : "+m"(n));) \
  }
#define MATHRI_RM_RETRYR(S, R, T, f) S R f(T x); \
  static __attribute__((noinline, cold)) R f##__rn(T x) { \
    MATHRI_RM_RUN(R, f(x), __asm__ volatile("" : "+m"(x));) \
  }
#define MATHRI_RM_RETRYR2(S, R, T, f) S R f(T x, T y); \
  static __attribute__((noinline, cold)) R f##__rn(T x, T y) { \
    MATHRI_RM_RUN(R, f(x, y), __asm__ volatile("" : "+m"(x)); __asm__ volatile("" : "+m"(y));) \
  }
#define MATHRI_RM_RETRYRI2(S, R, T, I, f) S R f(T x, I n); \
  static __attribute__((noinline, cold)) R f##__rn(T x, I n) { \
    MATHRI_RM_RUN(R, f(x, n), __asm__ volatile("" : "+m"(x)); __asm__ volatile("" : "+m"(n));) \
  }
#define MATHRI_RM_RETRYRNI2(S, R, T, I, f) S R f(const char *mathri_fn, T x, I n); \
  static __attribute__((noinline, cold)) R f##__rn(const char *mathri_fn, T x, I n) { \
    MATHRI_RM_RUN(R, f(mathri_fn, x, n), __asm__ volatile("" : "+m"(x)); __asm__ volatile("" : "+m"(n));) \
  }
#define MATHRI_RM_DIR_RUN(g, R, args, O, ...) \
  mathri_rm_t c = mathri_rm_set_rn(); \
  __VA_ARGS__ \
  mathri_fl_t k = mathri_fl_get(); \
  R e = g args; \
  __asm__ volatile("" : "+m"(e)); \
  int o = __builtin_isinf(e.lo) != __builtin_isinf(e.hi) && (O); \
  mathri_fl_set(k); \
  mathri_rm_restore(c); \
  int d = mathri_rm_dir(c);
#define MATHRI_RM_DIR_RUNV(g, R, args, ...) \
  mathri_rm_t c = mathri_rm_set_rn(); \
  __VA_ARGS__ \
  R e = g args; \
  __asm__ volatile("" : "+m"(e)); \
  mathri_rm_restore(c); \
  int d = mathri_rm_dir(c);
#define MATHRI_RM_DIR_SEL(T, nan, fin) \
    T z = d == 2 || (d == 3 && __builtin_signbit(e.lo)) ? e.hi : e.lo; \
    mathri_rm_dir_flags_##T(z, e.lo, e.hi, nan, fin, o); \
    return z;
/* Whether an argument is a NaN, whether it is finite: tests of its bits, which raise no flag (a
   signaling NaN argument raises nothing in the directed modes; Annex F leaves it unspecified). */
#define MATHRI_RM_DIR_NAN(T, x) mathri_rm_dir_nan_##T(x)
#define MATHRI_RM_DIR_FIN(T, x) mathri_rm_dir_fin_##T(x)
#define MATHRI_RM_DIR_SELV(T, I) \
    if (d == 1) return e.lo; \
    if (d == 2) return e.hi; \
    I m = (I)e.lo < 0; \
    return (T)(((I)e.hi & m) | ((I)e.lo & ~m));
#define MATHRI_RM_DIR(S, T, f, g, R, O) S T f(T x); \
  static __attribute__((noinline, cold)) T f##__rn(T x) { \
    MATHRI_RM_DIR_RUN(g, R, (x), O, __asm__ volatile("" : "+m"(x));) \
    MATHRI_RM_DIR_SEL(T, MATHRI_RM_DIR_NAN(T, x), MATHRI_RM_DIR_FIN(T, x)) \
  }
#define MATHRI_RM_DIRV(S, T, I, f, g, R) S T f(T x); \
  static __attribute__((noinline, cold)) T f##__rn(T x) { \
    MATHRI_RM_DIR_RUNV(g, R, (x), __asm__ volatile("" : "+m"(x));) \
    MATHRI_RM_DIR_SELV(T, I) \
  }
#define MATHRI_RM_DIR2(S, T, f, g, R, O) S T f(T x, T y); \
  static __attribute__((noinline, cold)) T f##__rn(T x, T y) { \
    MATHRI_RM_DIR_RUN(g, R, (x, y), O, \
                      __asm__ volatile("" : "+m"(x)); __asm__ volatile("" : "+m"(y));) \
    MATHRI_RM_DIR_SEL(T, MATHRI_RM_DIR_NAN(T, x) || MATHRI_RM_DIR_NAN(T, y), \
                      MATHRI_RM_DIR_FIN(T, x) && MATHRI_RM_DIR_FIN(T, y)) \
  }
#define MATHRI_RM_DIRV2(S, T, I, f, g, R) S T f(T x, T y); \
  static __attribute__((noinline, cold)) T f##__rn(T x, T y) { \
    MATHRI_RM_DIR_RUNV(g, R, (x, y), \
                       __asm__ volatile("" : "+m"(x)); __asm__ volatile("" : "+m"(y));) \
    MATHRI_RM_DIR_SELV(T, I) \
  }
#define MATHRI_RM_DIRN2(S, T, f, g, R, O) S T f(const char *mathri_fn, T x, T y); \
  static __attribute__((noinline, cold)) T f##__rn(const char *mathri_fn, T x, T y) { \
    (void)mathri_fn; \
    MATHRI_RM_DIR_RUN(g, R, (x, y), O, \
                      __asm__ volatile("" : "+m"(x)); __asm__ volatile("" : "+m"(y));) \
    MATHRI_RM_DIR_SEL(T, MATHRI_RM_DIR_NAN(T, x) || MATHRI_RM_DIR_NAN(T, y), \
                      MATHRI_RM_DIR_FIN(T, x) && MATHRI_RM_DIR_FIN(T, y)) \
  }
#define MATHRI_RM_DIRVN2(S, T, I, f, g, R) S T f(const char *mathri_fn, T x, T y); \
  static __attribute__((noinline, cold)) T f##__rn(const char *mathri_fn, T x, T y) { \
    (void)mathri_fn; \
    MATHRI_RM_DIR_RUNV(g, R, (x, y), \
                       __asm__ volatile("" : "+m"(x)); __asm__ volatile("" : "+m"(y));) \
    MATHRI_RM_DIR_SELV(T, I) \
  }
#define MATHRI_RM_DIRI2(S, T, I, f, g, R, O) S T f(T x, I n); \
  static __attribute__((noinline, cold)) T f##__rn(T x, I n) { \
    MATHRI_RM_DIR_RUN(g, R, (x, n), O, \
                      __asm__ volatile("" : "+m"(x)); __asm__ volatile("" : "+m"(n));) \
    MATHRI_RM_DIR_SEL(T, MATHRI_RM_DIR_NAN(T, x), MATHRI_RM_DIR_FIN(T, x)) \
  }
#define MATHRI_RM_DIRVI2(S, T, I, M, f, g, R) S T f(T x, I n); \
  static __attribute__((noinline, cold)) T f##__rn(T x, I n) { \
    MATHRI_RM_DIR_RUNV(g, R, (x, n), \
                       __asm__ volatile("" : "+m"(x)); __asm__ volatile("" : "+m"(n));) \
    MATHRI_RM_DIR_SELV(T, M) \
  }
#define MATHRI_RM_DIRNI2(S, T, I, f, g, R, O) S T f(const char *mathri_fn, T x, I n); \
  static __attribute__((noinline, cold)) T f##__rn(const char *mathri_fn, T x, I n) { \
    (void)mathri_fn; \
    MATHRI_RM_DIR_RUN(g, R, (x, n), O, \
                      __asm__ volatile("" : "+m"(x)); __asm__ volatile("" : "+m"(n));) \
    MATHRI_RM_DIR_SEL(T, MATHRI_RM_DIR_NAN(T, x), MATHRI_RM_DIR_FIN(T, x)) \
  }
#define MATHRI_RM_DIRVNI2(S, T, I, M, f, g, R) S T f(const char *mathri_fn, T x, I n); \
  static __attribute__((noinline, cold)) T f##__rn(const char *mathri_fn, T x, I n) { \
    (void)mathri_fn; \
    MATHRI_RM_DIR_RUNV(g, R, (x, n), \
                       __asm__ volatile("" : "+m"(x)); __asm__ volatile("" : "+m"(n));) \
    MATHRI_RM_DIR_SELV(T, M) \
  }
#define MATHRI_RM_ENTRY(f, ...) if (__builtin_expect(MATHRI_RM_NOT_RN(), 0)) return f##__rn(__VA_ARGS__)
#define MATHRI_RM_ALT(g, ...) if (__builtin_expect(MATHRI_RM_NOT_RN(), 0)) return g(__VA_ARGS__)
#else
#define MATHRI_RM_RETRY(S, T, f)
#define MATHRI_RM_RETRY2(S, T, f)
#define MATHRI_RM_RETRYN(S, T, f)
#define MATHRI_RM_RETRYN2(S, T, f)
#define MATHRI_RM_RETRYI2(S, T, I, f)
#define MATHRI_RM_RETRYNI2(S, T, I, f)
#define MATHRI_RM_RETRYR(S, R, T, f)
#define MATHRI_RM_RETRYR2(S, R, T, f)
#define MATHRI_RM_RETRYRI2(S, R, T, I, f)
#define MATHRI_RM_RETRYRNI2(S, R, T, I, f)
#define MATHRI_RM_DIR(S, T, f, g, R, O)
#define MATHRI_RM_DIRV(S, T, I, f, g, R)
#define MATHRI_RM_DIR2(S, T, f, g, R, O)
#define MATHRI_RM_DIRV2(S, T, I, f, g, R)
#define MATHRI_RM_DIRN2(S, T, f, g, R, O)
#define MATHRI_RM_DIRVN2(S, T, I, f, g, R)
#define MATHRI_RM_DIRI2(S, T, I, f, g, R, O)
#define MATHRI_RM_DIRVI2(S, T, I, M, f, g, R)
#define MATHRI_RM_DIRNI2(S, T, I, f, g, R, O)
#define MATHRI_RM_DIRVNI2(S, T, I, M, f, g, R)
#define MATHRI_RM_ENTRY(f, ...) (void)0
#define MATHRI_RM_ALT(g, ...) (void)0
#endif

/* Failure (IR `fail`): a program that cannot decide its result reports the public function that
   was called (fn) and its n arguments on stderr, and aborts. Only programs that can fail call it;
   it is defined once, in shared/fail.c. */
MATHRI_HIDDEN __attribute__((noreturn, noinline, cold)) void mathri_fail(const char *fn, int n, ...);

static inline uint32_t mathri_bits(float f) {
  union { float f; uint32_t u; } v;
  v.f = f;
  return v.u;
}

static inline float mathri_float(uint32_t u) {
  union { float f; uint32_t u; } v;
  v.u = u;
  return v.f;
}

static inline int64_t mathri_i64(uint64_t u) {
  union { uint64_t u; int64_t i; } v;
  v.u = u;
  return v.i;
}

static inline uint64_t mathri_bits64(double f) {
  union { double f; uint64_t u; } v;
  v.f = f;
  return v.u;
}

static inline double mathri_double(uint64_t u) {
  union { double f; uint64_t u; } v;
  v.u = u;
  return v.f;
}

/* The identity, opaque to the optimizer (IR `opq64`): keeps the compiler from packing independent
   scalar lines into vectors (SLP), whose lane moves cost latency. */
static inline __attribute__((always_inline)) double mathri_opq64(double a) {
#if defined(__aarch64__)
  __asm__("" : "+w"(a));
#elif defined(__x86_64__)
  __asm__("" : "+x"(a));
#endif
  return a;
}

/* Exception flags (IR `flag`): the operation on a runs for the flag it raises and its result is
   dropped. (a - a) * inf raises invalid on any a but a NaN, 1 / a divide-by-zero on a zero, a * a
   overflow on a large a, a * (1 - 2^-24) (binary64: 1 - 2^-53) underflow on a nonzero subnormal a
   and on the least normal (an undeserved underflow, which Annex F allows), and on no other: the
   product of a subnormal is inexact and stays subnormal, that of the least normal is exact only in
   a wider exponent range, and that of a larger normal is normal. (1 + 2^-23 would miss the
   largest subnormal, whose product rounds to the least normal.) An
   empty asm makes a opaque, so that the compiler does not fold the operation on a constant, and
   another takes its result, so that it is not removed: one instruction, with no memory access
   (elsewhere, volatile accesses). */
#if defined(__x86_64__) || (defined(__i386__) && defined(__SSE2__))
#define MATHRI_FLAG_REG "x"
#elif defined(__aarch64__)
#define MATHRI_FLAG_REG "w"
#endif
#ifdef MATHRI_FLAG_REG
#define MATHRI_FLAG(name, T, op) \
  static inline __attribute__((always_inline, unused)) void name(T b) { \
    __asm__("" : "+" MATHRI_FLAG_REG(b)); \
    const T v = op; \
    __asm__ volatile("" : : MATHRI_FLAG_REG(v)); \
  }
#else
#define MATHRI_FLAG(name, T, op) \
  static inline __attribute__((always_inline, unused)) void name(T a) { \
    volatile T v = a; \
    const T b = v; \
    v = op; \
  }
#endif
MATHRI_FLAG(mathri_flag_invalid_f, float, (b - b) * __builtin_inff())
MATHRI_FLAG(mathri_flag_divbyzero_f, float, 1.0f / b)
MATHRI_FLAG(mathri_flag_overflow_f, float, b * b)
MATHRI_FLAG(mathri_flag_underflow_f, float, b * 0x1.fffffep-1f)
MATHRI_FLAG(mathri_flag_invalid_d, double, (b - b) * __builtin_inf())
MATHRI_FLAG(mathri_flag_divbyzero_d, double, 1.0 / b)
MATHRI_FLAG(mathri_flag_overflow_d, double, b * b)
MATHRI_FLAG(mathri_flag_underflow_d, double, b * 0x1.fffffffffffffp-1)
MATHRI_FLAG(mathri_flag_inexact_f, float, b + 0x1p-100f)
MATHRI_FLAG(mathri_flag_inexact_d, double, b + 0x1p-1000)
static inline __attribute__((unused)) int mathri_rm_dir_nan_float(float a) {
  uint32_t u;
  __builtin_memcpy(&u, &a, 4);
  return (u & 0x7fffffffu) > 0x7f800000u;
}
static inline __attribute__((unused)) int mathri_rm_dir_fin_float(float a) {
  uint32_t u;
  __builtin_memcpy(&u, &a, 4);
  return (u & 0x7fffffffu) < 0x7f800000u;
}
static inline __attribute__((unused)) int mathri_rm_dir_nan_double(double a) {
  uint64_t u;
  __builtin_memcpy(&u, &a, 8);
  return (u & UINT64_C(0x7fffffffffffffff)) > UINT64_C(0x7ff0000000000000);
}
static inline __attribute__((unused)) int mathri_rm_dir_fin_double(double a) {
  uint64_t u;
  __builtin_memcpy(&u, &a, 8);
  return (u & UINT64_C(0x7fffffffffffffff)) < UINT64_C(0x7ff0000000000000);
}
/* The flags of a result y rounded in a directed mode from the ends [lo, hi] of the strict interval
   version (MATHRI_RM_DIR), with no call of the round-to-nearest program: nan whether an argument
   is a NaN, fin whether every argument is finite, o whether the exact result, beyond the largest
   finite value, reaches 2^128 (binary64: 2^1024) in magnitude. Invalid on a NaN from arguments none
   of which is a NaN; divide-by-zero on an exact infinity from finite arguments (a pole); and on an
   inexact result (lo != hi): overflow on an infinite y or on o, underflow on an exact result below
   the least normal value (an end below it: tininess before rounding, which raises it also where y
   is the least normal value and the result rounded to the format's precision with an unbounded
   exponent is not tiny, an undeserved underflow Annex F allows, and never misses one tiny after
   rounding), inexact otherwise (the overflow and the underflow raise it too). None on an exact
   result. */
static inline __attribute__((unused)) void mathri_rm_dir_flags_float(float y, float lo, float hi,
                                                                      int nan, int fin, int o) {
  if (lo == hi) {
    if (fin && __builtin_isinf(lo)) mathri_flag_divbyzero_f(0.0f);
  } else if (__builtin_isnan(lo)) {
    if (!nan) mathri_flag_invalid_f(0.0f);
  } else if (o || __builtin_isinf(y)) mathri_flag_overflow_f(0x1.fffffep127f);
  else if (__builtin_isless(__builtin_fabsf(lo), 0x1p-126f) ||
           __builtin_isless(__builtin_fabsf(hi), 0x1p-126f)) mathri_flag_underflow_f(0x1p-149f);
  else mathri_flag_inexact_f(1.0f);
}
static inline __attribute__((unused)) void mathri_rm_dir_flags_double(double y, double lo, double hi,
                                                                       int nan, int fin, int o) {
  if (lo == hi) {
    if (fin && __builtin_isinf(lo)) mathri_flag_divbyzero_d(0.0);
  } else if (__builtin_isnan(lo)) {
    if (!nan) mathri_flag_invalid_d(0.0);
  } else if (o || __builtin_isinf(y)) mathri_flag_overflow_d(0x1.fffffffffffffp1023);
  else if (__builtin_isless(__builtin_fabs(lo), 0x1p-1022) ||
           __builtin_isless(__builtin_fabs(hi), 0x1p-1022)) mathri_flag_underflow_d(0x1p-1074);
  else mathri_flag_inexact_d(1.0);
}

/* The square root, IEEE 754 squareRoot: one instruction, never a call of the library's sqrt, which
   __builtin_sqrt keeps for negative inputs unless errno is off. */
#if defined(__NO_MATH_ERRNO__)
#define mathri_sqrtf(a) __builtin_sqrtf(a)
#define mathri_sqrt(a) __builtin_sqrt(a)
#elif defined(__SSE2__) || defined(__x86_64__)
#include <emmintrin.h>
static inline __attribute__((always_inline)) float mathri_sqrtf(float a) {
  return _mm_cvtss_f32(_mm_sqrt_ss(_mm_set_ss(a)));
}
static inline __attribute__((always_inline)) double mathri_sqrt(double a) {
  const __m128d v = _mm_set_sd(a);
  return _mm_cvtsd_f64(_mm_sqrt_sd(v, v));
}
#elif defined(__aarch64__)
static inline __attribute__((always_inline)) float mathri_sqrtf(float a) {
  float r;
  __asm__("fsqrt %s0, %s1" : "=w"(r) : "w"(a));
  return r;
}
static inline __attribute__((always_inline)) double mathri_sqrt(double a) {
  double r;
  __asm__("fsqrt %d0, %d1" : "=w"(r) : "w"(a));
  return r;
}
#else
/* Elsewhere the builtin, which may call the library's sqrt unless errno is off. */
#define mathri_sqrtf(a) __builtin_sqrtf(a)
#define mathri_sqrt(a) __builtin_sqrt(a)
#endif

#endif
