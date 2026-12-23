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
#define MATHRI_IMPL MATHRI_NOINLINE
#define MATHRI_IMPL_ALT MATHRI_NOINLINE
#else
#define MATHRI_IMPL static MATHRI_NOINLINE MATHRI_UNUSED
#define MATHRI_IMPL_ALT MATHRI_HIDDEN MATHRI_NOINLINE
#endif
#if defined(__FAST_MATH__)
#error "mathri: -ffast-math invalidates the proofs"
#endif
#if INT_MAX != 0x7fffffff
#error "mathri: int must be 32 bits"
#endif

/* The compiler and the target. Every __asm__ statement, __builtin_ function, __attribute__ and
   compiler-specific pragma of the C, here and in the generated files, is behind a macro of this
   section: a port to another compiler or target replaces this section and nothing else (and
   MATHRI_HIDDEN in tables.h; mathri.h, which stands alone, guards its own vector types). As
   written: GCC or Clang, and inline asm on AArch64 and x86. */
#ifndef __has_builtin
#define __has_builtin(x) 0
#endif

/* The attributes, one macro each, written before the declarator (static MATHRI_NOINLINE MATHRI_COLD
   T f(...)): MATHRI_ALWAYS_INLINE inlines a function wherever it is called, MATHRI_NOINLINE never,
   MATHRI_COLD marks it rarely called (laid out apart, its calls predicted not taken),
   MATHRI_UNUSED silences the warning on a static function no code of the file calls,
   MATHRI_NORETURN marks a function that does not return, MATHRI_VECTOR_SIZE(n) makes a typedef
   of a scalar type a vector of n bytes (GNU C vector extensions), and MATHRI_POOL_ALIGN(n), written
   after the declarator, aligns a function's pool of constants of n bytes (n <= 4096) to the power of
   two at least n: no load of the pool, the compiler's pairs of entries included, then straddles a
   page (16 KiB on Apple, 4 KiB elsewhere). Such a load costs about 30 cycles on the Apple M4 and
   serializes the calls: a pool laid out across a page made a program's throughput its latency. */
#define MATHRI_ALWAYS_INLINE __attribute__((always_inline))
#define MATHRI_NOINLINE __attribute__((noinline))
#define MATHRI_COLD __attribute__((cold))
#define MATHRI_UNUSED __attribute__((unused))
#define MATHRI_NORETURN __attribute__((noreturn))
#define MATHRI_VECTOR_SIZE(n) __attribute__((vector_size(n)))
#define MATHRI_POOL_ALIGN(n) __attribute__((aligned((n) <= 16 ? 16 : (n) <= 32 ? 32 : (n) <= 64 ? 64 : \
  (n) <= 128 ? 128 : (n) <= 256 ? 256 : (n) <= 512 ? 512 : (n) <= 1024 ? 1024 : (n) <= 2048 ? 2048 : 4096)))

/* The pragmas. */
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
/* GCC ignores the pragma (and warns): there the documented flag -ffp-contract=off does it. */
#if !defined(__GNUC__) || defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#endif
/* GCC warns (-Wpsabi) when a vector wider than the target's registers is passed by value. Only
   static functions take such vectors (the public ones of a width exist only where the target has
   its registers), so the calling convention is the compiler's own business. The pragma does not
   silence the note that the ABI of such a vector changed in GCC 4.6 (an x86 SysV target): only
   -Wno-psabi on the command line does. */
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC diagnostic ignored "-Wpsabi"
#endif
/* Before each loop over the lanes around a scalar call (the vector layer): unrolled, the loop keeps
   its lanes in registers, so the function has no local array and no stack protector (which would
   need __stack_chk_guard from outside; clang left a 16-lane loop rolled). */
#if defined(__clang__)
#define MV_UNROLL _Pragma("clang loop unroll(full)")
#elif defined(__GNUC__) && __GNUC__ >= 8
#define MV_UNROLL _Pragma("GCC unroll 16")
#else
#define MV_UNROLL
#endif

/* The builtins, by the name of the builtin (mathri_X for __builtin_X). */
#define mathri_fma(a, b, c) __builtin_fma(a, b, c)
#define mathri_fmaf(a, b, c) __builtin_fmaf(a, b, c)
#define mathri_fabs(a) __builtin_fabs(a)
#define mathri_fabsf(a) __builtin_fabsf(a)
#define mathri_isinf(a) __builtin_isinf(a)
#define mathri_isnan(a) __builtin_isnan(a)
#define mathri_isless(a, b) __builtin_isless(a, b)
#define mathri_signbit(a) __builtin_signbit(a)
#define mathri_inf() __builtin_inf()
#define mathri_inff() __builtin_inff()
#define mathri_memcpy(d, s, n) __builtin_memcpy(d, s, n)
#define mathri_memset(d, c, n) __builtin_memset(d, c, n)
#define mathri_expect(e, v) __builtin_expect(e, v)
/* Those of the vector layer (generated); MATHRI_HAS_X tells whether the compiler has one that not
   every supported compiler has, and the layer falls back on per-lane code without it. */
#define mathri_convertvector(a, T) __builtin_convertvector(a, T)
#define mathri_shufflevector(...) __builtin_shufflevector(__VA_ARGS__)
#define mathri_elementwise_fma(a, b, c) __builtin_elementwise_fma(a, b, c)
#define mathri_elementwise_sqrt(a) __builtin_elementwise_sqrt(a)
#define mathri_reduce_or(a) __builtin_reduce_or(a)
#if __has_builtin(__builtin_shufflevector)
#define MATHRI_HAS_SHUFFLEVECTOR 1
#else
#define MATHRI_HAS_SHUFFLEVECTOR 0
#endif
#if __has_builtin(__builtin_elementwise_fma)
#define MATHRI_HAS_ELEMENTWISE_FMA 1
#else
#define MATHRI_HAS_ELEMENTWISE_FMA 0
#endif
#if __has_builtin(__builtin_elementwise_sqrt)
#define MATHRI_HAS_ELEMENTWISE_SQRT 1
#else
#define MATHRI_HAS_ELEMENTWISE_SQRT 0
#endif
#if __has_builtin(__builtin_reduce_or)
#define MATHRI_HAS_REDUCE_OR 1
#else
#define MATHRI_HAS_REDUCE_OR 0
#endif

/* Optimization barriers, no instruction. MATHRI_OPAQUE(v): v (a pointer or an integer) in a
   general register, of a value the compiler no longer knows (the constant pools' pointers).
   MATHRI_SPILL(v): v in memory, read and written there, so that no computation of v moves across
   (the cold paths of the rounding-mode guard). Where the target has a register class for floating
   point (MATHRI_FP_REG), MATHRI_OPAQUE_FP(v) does the same as MATHRI_OPAQUE in it, and
   MATHRI_KEEP_FP(v) uses v, so that its computation is not removed. */
#define MATHRI_OPAQUE(v) __asm__("" : "+r"(v))
#define MATHRI_SPILL(v) __asm__ volatile("" : "+m"(v))
#if defined(__x86_64__) || (defined(__i386__) && defined(__SSE2__))
#define MATHRI_FP_REG "x"
#elif defined(__aarch64__)
#define MATHRI_FP_REG "w"
#endif
#ifdef MATHRI_FP_REG
#define MATHRI_OPAQUE_FP(v) __asm__("" : "+" MATHRI_FP_REG(v))
#define MATHRI_KEEP_FP(v) __asm__ volatile("" : : MATHRI_FP_REG(v))
#endif

/* The floating-point control and status registers, and single instructions. AArch64: FPCR and FPSR
   (64-bit lvalues and values). x86: MXCSR (a 32-bit lvalue: the instructions go through memory),
   and MATHRI_ADDPS(a, b), a += b on 4 floats by one instruction the compiler cannot fold or move
   (VEX-encoded with AVX: a legacy SSE instruction among AVX ones, with the upper halves of the
   registers dirty, pays a state transition on older Intel cores and a false dependency on the old
   upper bits on Skylake and later). */
#if defined(__aarch64__)
#define MATHRI_FPCR_GET(c) __asm__ volatile("mrs %0, fpcr" : "=r"(c))
#define MATHRI_FPCR_SET(c) __asm__ volatile("msr fpcr, %0" : : "r"(c) : "memory")
#define MATHRI_FPSR_GET(s) __asm__ volatile("mrs %0, fpsr" : "=r"(s))
#define MATHRI_FPSR_SET(s) __asm__ volatile("msr fpsr, %0" : : "r"(s) : "memory")
#elif defined(__x86_64__) || defined(__i386__)
#define MATHRI_MXCSR_GET(c) __asm__ volatile("stmxcsr %0" : "=m"(c))
#define MATHRI_MXCSR_SET(c) __asm__ volatile("ldmxcsr %0" : : "m"(c) : "memory")
#if defined(__AVX__)
#define MATHRI_ADDPS(a, b) __asm__ volatile("vaddps %1, %0, %0" : "+x"(a) : "x"(b))
#else
#define MATHRI_ADDPS(a, b) __asm__ volatile("addps %1, %0" : "+x"(a) : "x"(b))
#endif
#endif

/* The square root, IEEE 754 squareRoot: one instruction, never a call of the library's sqrt, which
   __builtin_sqrt keeps for negative inputs unless errno is off. */
#if defined(__NO_MATH_ERRNO__)
#define mathri_sqrtf(a) __builtin_sqrtf(a)
#define mathri_sqrt(a) __builtin_sqrt(a)
#elif defined(__SSE2__) || defined(__x86_64__)
#include <emmintrin.h>
static inline MATHRI_ALWAYS_INLINE float mathri_sqrtf(float a) {
  return _mm_cvtss_f32(_mm_sqrt_ss(_mm_set_ss(a)));
}
static inline MATHRI_ALWAYS_INLINE double mathri_sqrt(double a) {
  const __m128d v = _mm_set_sd(a);
  return _mm_cvtsd_f64(_mm_sqrt_sd(v, v));
}
#elif defined(__aarch64__)
static inline MATHRI_ALWAYS_INLINE float mathri_sqrtf(float a) {
  float r;
  __asm__("fsqrt %s0, %s1" : "=w"(r) : "w"(a));
  return r;
}
static inline MATHRI_ALWAYS_INLINE double mathri_sqrt(double a) {
  double r;
  __asm__("fsqrt %d0, %d1" : "=w"(r) : "w"(a));
  return r;
}
#else
/* Elsewhere the builtin, which may call the library's sqrt unless errno is off. */
#define mathri_sqrtf(a) __builtin_sqrtf(a)
#define mathri_sqrt(a) __builtin_sqrt(a)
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
static inline MATHRI_ALWAYS_INLINE mathri_rm_t mathri_rm_get(void) {
  uint64_t c;
  MATHRI_FPCR_GET(c);
  return c;
}
#define MATHRI_RM_NOT_RN() ((mathri_rm_get() & (UINT64_C(3) << 22)) != 0)
static inline mathri_rm_t mathri_rm_set_rn(void) {
  uint64_t c = mathri_rm_get();
  MATHRI_FPCR_SET(c & ~(UINT64_C(3) << 22));
  return c;
}
static inline void mathri_rm_restore(mathri_rm_t c) {
  MATHRI_FPCR_SET(c);
}
/* The exception flags (FPSR). */
typedef uint64_t mathri_fl_t;
static inline mathri_fl_t mathri_fl_get(void) {
  uint64_t s;
  MATHRI_FPSR_GET(s);
  return s;
}
static inline void mathri_fl_set(mathri_fl_t s) {
  MATHRI_FPSR_SET(s);
}
/* The directed mode of a saved FPCR: 1 down, 2 up, 3 toward zero (RMode 2, 1, 3). */
static inline int mathri_rm_dir(mathri_rm_t c) {
  int r = (int)(c >> 22) & 3;
  return r == 1 ? 2 : r == 2 ? 1 : r;
}
#elif defined(__x86_64__) || defined(__i386__)
/* Reading MXCSR costs about 4.7 ns per call in throughput on Zen 5; one addition tells the mode
   instead: {1, -1} + {1.5*2^-24, -1.5*2^-24} is {1+u, -(1+u)} (u = 2^-23) in round-to-nearest
   only (RU {1+u, -1}, RD {1, -(1+u)}, RZ {1, -1}). It raises the inexact flag. */
typedef float mathri_rm_v4f MATHRI_VECTOR_SIZE(16);
static inline MATHRI_ALWAYS_INLINE int mathri_rm_not_rn(void) {
  mathri_rm_v4f a = {1.0f, -1.0f, 0.0f, 0.0f}, b = {0x1.8p-24f, -0x1.8p-24f, 0.0f, 0.0f};
  uint64_t u;
  MATHRI_ADDPS(a, b);
  mathri_memcpy(&u, &a, 8);
  return u != UINT64_C(0xbf8000013f800001);
}
#define MATHRI_RM_NOT_RN() mathri_rm_not_rn()
typedef uint32_t mathri_rm_t;
static inline MATHRI_ALWAYS_INLINE mathri_rm_t mathri_rm_get(void) {
  uint32_t c;
  MATHRI_MXCSR_GET(c);
  return c;
}
static inline mathri_rm_t mathri_rm_set_rn(void) {
  uint32_t c = mathri_rm_get(), n = c & ~0x6000u;
  MATHRI_MXCSR_SET(n);
  return c;
}
static inline void mathri_rm_restore(mathri_rm_t c) {
  uint32_t n = (mathri_rm_get() & ~0x6000u) | (c & 0x6000u);
  MATHRI_MXCSR_SET(n);
}
/* The exception flags, with the rest of MXCSR: set back in the same rounding mode. */
typedef uint32_t mathri_fl_t;
#define mathri_fl_get mathri_rm_get
static inline void mathri_fl_set(mathri_fl_t s) {
  MATHRI_MXCSR_SET(s);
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
   `f(T x, I n)` (I an int64_t or a vector of them); MATHRI_RM_RETRYN, MATHRI_RM_RETRYN2 and
   MATHRI_RM_RETRYNI2 for a program that can fail, which takes the public name first;
   MATHRI_RM_RETRYR and MATHRI_RM_RETRYR2 for a result of another type R (the interval versions),
   MATHRI_RM_RETRYRN2 and MATHRI_RM_RETRYRNI2 for one that can fail.
   MATHRI_RM_ENTRY(f, args) begins the program: in any mode but round-to-nearest it returns
   f__rn(args). MATHRI_RM_ALT(g, args) begins a program in binary32 arithmetic instead: in any mode
   but round-to-nearest it returns g(args), a program of the same function that keeps a promise at
   least as strong in every mode (Mathri.AltMode32), with no change of mode.
   MATHRI_RM_ALT64(f, g, b, x) begins a binary64 program instead: in any mode but round-to-nearest
   it returns g(x), a program proved in the caller's mode where the word of |x| is below b
   (Mathri.AltMode64), and f__rn(x) elsewhere. MATHRI_RM_ALT64V(f, g, b, L, x) does the same on L
   lanes: g(x) when every lane is below b, f_xL__rn(x) when none is (the same program as f__rn on
   every lane), and otherwise the scalar function f lane by lane: the scalar results in each case.
   MATHRI_RM_ALTDIR64(f, g, lo, b, x) begins a correctly rounded binary64 program that takes the
   directed modes from an interval version (MATHRI_RM_DIR below): in any mode but round-to-nearest,
   where the word of |x| is in [lo, b), it first runs g(x), a fast path proved in the caller's mode
   (Mathri.AltDir64) that returns f(x) rounded in that mode or NaN when it cannot decide, and returns
   f__rn(x) on NaN and elsewhere. On [lo, b), g raises no flag but inexact (lo keeps out the
   inputs where an intermediate could underflow), so the flags are those of f__rn on the same input
   but for inexact, which g may raise on an exact result (exp2 at the integers), as the
   round-to-nearest program does (C Annex F leaves inexact unspecified).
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
   lanes' width). MATHRI_RM_DIRN2, MATHRI_RM_DIRVN2, MATHRI_RM_DIRNI2 and MATHRI_RM_DIRVNI2 are
   MATHRI_RM_DIR2, MATHRI_RM_DIRV2, MATHRI_RM_DIRI2 and MATHRI_RM_DIRVI2 for a program that can
   fail, which takes the public name first and ignores it there: g is the public interval version,
   which either cannot fail (`atan2`) or, where it cannot decide (`pow`, `powr` and `pown` outside
   the exponents the searches cover), stops in mathri_fail under its own name; a run that returns
   gives the directed rounding. MATHRI_RM_DIRA,
   MATHRI_RM_DIRVA, MATHRI_RM_DIRA2, ... (A after DIR or DIRV) do the same for an interval version
   proved in every rounding mode (Mathri.Registry.anyModesIn), printed without its own guard: g, and
   O with it, run in the caller's mode, with no write of the mode (the two FPCR writes serialize the
   pipeline); the flags are saved and set back around g as above. */
#if MATHRI_RM_GUARD
#define MATHRI_RM_RUN(T, call, ...) \
  mathri_rm_t c = mathri_rm_set_rn(); \
  __VA_ARGS__ \
  T r = call; \
  MATHRI_SPILL(r); \
  mathri_rm_restore(c); \
  return r;
#define MATHRI_RM_RETRY(S, T, f) S T f(T x); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(T x) { \
    MATHRI_RM_RUN(T, f(x), MATHRI_SPILL(x);) \
  }
#define MATHRI_RM_RETRY2(S, T, f) S T f(T x, T y); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(T x, T y) { \
    MATHRI_RM_RUN(T, f(x, y), MATHRI_SPILL(x); MATHRI_SPILL(y);) \
  }
#define MATHRI_RM_RETRYN(S, T, f) S T f(const char *mathri_fn, T x); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(const char *mathri_fn, T x) { \
    MATHRI_RM_RUN(T, f(mathri_fn, x), MATHRI_SPILL(x);) \
  }
#define MATHRI_RM_RETRYN2(S, T, f) S T f(const char *mathri_fn, T x, T y); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(const char *mathri_fn, T x, T y) { \
    MATHRI_RM_RUN(T, f(mathri_fn, x, y), MATHRI_SPILL(x); MATHRI_SPILL(y);) \
  }
#define MATHRI_RM_RETRYI2(S, T, I, f) S T f(T x, I n); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(T x, I n) { \
    MATHRI_RM_RUN(T, f(x, n), MATHRI_SPILL(x); MATHRI_SPILL(n);) \
  }
#define MATHRI_RM_RETRYNI2(S, T, I, f) S T f(const char *mathri_fn, T x, I n); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(const char *mathri_fn, T x, I n) { \
    MATHRI_RM_RUN(T, f(mathri_fn, x, n), MATHRI_SPILL(x); MATHRI_SPILL(n);) \
  }
#define MATHRI_RM_RETRYR(S, R, T, f) S R f(T x); \
  static MATHRI_NOINLINE MATHRI_COLD R f##__rn(T x) { \
    MATHRI_RM_RUN(R, f(x), MATHRI_SPILL(x);) \
  }
#define MATHRI_RM_RETRYR2(S, R, T, f) S R f(T x, T y); \
  static MATHRI_NOINLINE MATHRI_COLD R f##__rn(T x, T y) { \
    MATHRI_RM_RUN(R, f(x, y), MATHRI_SPILL(x); MATHRI_SPILL(y);) \
  }
#define MATHRI_RM_RETRYRN2(S, R, T, f) S R f(const char *mathri_fn, T x, T y); \
  static MATHRI_NOINLINE MATHRI_COLD R f##__rn(const char *mathri_fn, T x, T y) { \
    MATHRI_RM_RUN(R, f(mathri_fn, x, y), MATHRI_SPILL(x); MATHRI_SPILL(y);) \
  }
#define MATHRI_RM_RETRYRI2(S, R, T, I, f) S R f(T x, I n); \
  static MATHRI_NOINLINE MATHRI_COLD R f##__rn(T x, I n) { \
    MATHRI_RM_RUN(R, f(x, n), MATHRI_SPILL(x); MATHRI_SPILL(n);) \
  }
#define MATHRI_RM_RETRYRNI2(S, R, T, I, f) S R f(const char *mathri_fn, T x, I n); \
  static MATHRI_NOINLINE MATHRI_COLD R f##__rn(const char *mathri_fn, T x, I n) { \
    MATHRI_RM_RUN(R, f(mathri_fn, x, n), MATHRI_SPILL(x); MATHRI_SPILL(n);) \
  }
#define MATHRI_RM_DIR_RUN(g, R, args, O, ...) \
  mathri_rm_t c = mathri_rm_set_rn(); \
  __VA_ARGS__ \
  mathri_fl_t k = mathri_fl_get(); \
  R e = g args; \
  MATHRI_SPILL(e); \
  int o = mathri_isinf(e.lo) != mathri_isinf(e.hi) && (O); \
  mathri_fl_set(k); \
  mathri_rm_restore(c); \
  int d = mathri_rm_dir(c);
#define MATHRI_RM_DIR_RUNV(g, R, args, ...) \
  mathri_rm_t c = mathri_rm_set_rn(); \
  __VA_ARGS__ \
  R e = g args; \
  MATHRI_SPILL(e); \
  mathri_rm_restore(c); \
  int d = mathri_rm_dir(c);
#define MATHRI_RM_DIR_RUNA(g, R, args, O, ...) \
  mathri_rm_t c = mathri_rm_get(); \
  __VA_ARGS__ \
  mathri_fl_t k = mathri_fl_get(); \
  R e = g args; \
  MATHRI_SPILL(e); \
  int o = mathri_isinf(e.lo) != mathri_isinf(e.hi) && (O); \
  mathri_fl_set(k); \
  int d = mathri_rm_dir(c);
#define MATHRI_RM_DIR_RUNVA(g, R, args, ...) \
  mathri_rm_t c = mathri_rm_get(); \
  __VA_ARGS__ \
  R e = g args; \
  MATHRI_SPILL(e); \
  int d = mathri_rm_dir(c);
#define MATHRI_RM_DIR_SEL(T, nan, fin) \
    T z = d == 2 || (d == 3 && mathri_signbit(e.lo)) ? e.hi : e.lo; \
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
#define MATHRI_RM_DIR_(RUN, S, T, f, g, R, O) S T f(T x); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(T x) { \
    RUN(g, R, (x), O, MATHRI_SPILL(x);) \
    MATHRI_RM_DIR_SEL(T, MATHRI_RM_DIR_NAN(T, x), MATHRI_RM_DIR_FIN(T, x)) \
  }
#define MATHRI_RM_DIRV_(RUN, S, T, I, f, g, R) S T f(T x); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(T x) { \
    RUN(g, R, (x), MATHRI_SPILL(x);) \
    MATHRI_RM_DIR_SELV(T, I) \
  }
#define MATHRI_RM_DIR2_(RUN, S, T, f, g, R, O) S T f(T x, T y); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(T x, T y) { \
    RUN(g, R, (x, y), O, \
                      MATHRI_SPILL(x); MATHRI_SPILL(y);) \
    MATHRI_RM_DIR_SEL(T, MATHRI_RM_DIR_NAN(T, x) || MATHRI_RM_DIR_NAN(T, y), \
                      MATHRI_RM_DIR_FIN(T, x) && MATHRI_RM_DIR_FIN(T, y)) \
  }
#define MATHRI_RM_DIRV2_(RUN, S, T, I, f, g, R) S T f(T x, T y); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(T x, T y) { \
    RUN(g, R, (x, y), \
                       MATHRI_SPILL(x); MATHRI_SPILL(y);) \
    MATHRI_RM_DIR_SELV(T, I) \
  }
#define MATHRI_RM_DIRN2_(RUN, S, T, f, g, R, O) S T f(const char *mathri_fn, T x, T y); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(const char *mathri_fn, T x, T y) { \
    (void)mathri_fn; \
    RUN(g, R, (x, y), O, \
                      MATHRI_SPILL(x); MATHRI_SPILL(y);) \
    MATHRI_RM_DIR_SEL(T, MATHRI_RM_DIR_NAN(T, x) || MATHRI_RM_DIR_NAN(T, y), \
                      MATHRI_RM_DIR_FIN(T, x) && MATHRI_RM_DIR_FIN(T, y)) \
  }
#define MATHRI_RM_DIRVN2_(RUN, S, T, I, f, g, R) S T f(const char *mathri_fn, T x, T y); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(const char *mathri_fn, T x, T y) { \
    (void)mathri_fn; \
    RUN(g, R, (x, y), \
                       MATHRI_SPILL(x); MATHRI_SPILL(y);) \
    MATHRI_RM_DIR_SELV(T, I) \
  }
#define MATHRI_RM_DIRI2_(RUN, S, T, I, f, g, R, O) S T f(T x, I n); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(T x, I n) { \
    RUN(g, R, (x, n), O, \
                      MATHRI_SPILL(x); MATHRI_SPILL(n);) \
    MATHRI_RM_DIR_SEL(T, MATHRI_RM_DIR_NAN(T, x), MATHRI_RM_DIR_FIN(T, x)) \
  }
#define MATHRI_RM_DIRVI2_(RUN, S, T, I, M, f, g, R) S T f(T x, I n); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(T x, I n) { \
    RUN(g, R, (x, n), \
                       MATHRI_SPILL(x); MATHRI_SPILL(n);) \
    MATHRI_RM_DIR_SELV(T, M) \
  }
#define MATHRI_RM_DIRNI2_(RUN, S, T, I, f, g, R, O) S T f(const char *mathri_fn, T x, I n); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(const char *mathri_fn, T x, I n) { \
    (void)mathri_fn; \
    RUN(g, R, (x, n), O, \
                      MATHRI_SPILL(x); MATHRI_SPILL(n);) \
    MATHRI_RM_DIR_SEL(T, MATHRI_RM_DIR_NAN(T, x), MATHRI_RM_DIR_FIN(T, x)) \
  }
#define MATHRI_RM_DIRVNI2_(RUN, S, T, I, M, f, g, R) S T f(const char *mathri_fn, T x, I n); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(const char *mathri_fn, T x, I n) { \
    (void)mathri_fn; \
    RUN(g, R, (x, n), \
                       MATHRI_SPILL(x); MATHRI_SPILL(n);) \
    MATHRI_RM_DIR_SELV(T, M) \
  }
#define MATHRI_RM_DIR(S, T, f, g, R, O) MATHRI_RM_DIR_(MATHRI_RM_DIR_RUN, S, T, f, g, R, O)
#define MATHRI_RM_DIRA(S, T, f, g, R, O) MATHRI_RM_DIR_(MATHRI_RM_DIR_RUNA, S, T, f, g, R, O)
#define MATHRI_RM_DIRV(S, T, I, f, g, R) MATHRI_RM_DIRV_(MATHRI_RM_DIR_RUNV, S, T, I, f, g, R)
#define MATHRI_RM_DIRVA(S, T, I, f, g, R) MATHRI_RM_DIRV_(MATHRI_RM_DIR_RUNVA, S, T, I, f, g, R)
#define MATHRI_RM_DIR2(S, T, f, g, R, O) MATHRI_RM_DIR2_(MATHRI_RM_DIR_RUN, S, T, f, g, R, O)
#define MATHRI_RM_DIRA2(S, T, f, g, R, O) MATHRI_RM_DIR2_(MATHRI_RM_DIR_RUNA, S, T, f, g, R, O)
#define MATHRI_RM_DIRV2(S, T, I, f, g, R) MATHRI_RM_DIRV2_(MATHRI_RM_DIR_RUNV, S, T, I, f, g, R)
#define MATHRI_RM_DIRVA2(S, T, I, f, g, R) MATHRI_RM_DIRV2_(MATHRI_RM_DIR_RUNVA, S, T, I, f, g, R)
#define MATHRI_RM_DIRN2(S, T, f, g, R, O) MATHRI_RM_DIRN2_(MATHRI_RM_DIR_RUN, S, T, f, g, R, O)
#define MATHRI_RM_DIRAN2(S, T, f, g, R, O) MATHRI_RM_DIRN2_(MATHRI_RM_DIR_RUNA, S, T, f, g, R, O)
#define MATHRI_RM_DIRVN2(S, T, I, f, g, R) MATHRI_RM_DIRVN2_(MATHRI_RM_DIR_RUNV, S, T, I, f, g, R)
#define MATHRI_RM_DIRVAN2(S, T, I, f, g, R) MATHRI_RM_DIRVN2_(MATHRI_RM_DIR_RUNVA, S, T, I, f, g, R)
#define MATHRI_RM_DIRI2(S, T, I, f, g, R, O) MATHRI_RM_DIRI2_(MATHRI_RM_DIR_RUN, S, T, I, f, g, R, O)
#define MATHRI_RM_DIRAI2(S, T, I, f, g, R, O) MATHRI_RM_DIRI2_(MATHRI_RM_DIR_RUNA, S, T, I, f, g, R, O)
#define MATHRI_RM_DIRVI2(S, T, I, M, f, g, R) MATHRI_RM_DIRVI2_(MATHRI_RM_DIR_RUNV, S, T, I, M, f, g, R)
#define MATHRI_RM_DIRVAI2(S, T, I, M, f, g, R) MATHRI_RM_DIRVI2_(MATHRI_RM_DIR_RUNVA, S, T, I, M, f, g, R)
#define MATHRI_RM_DIRNI2(S, T, I, f, g, R, O) MATHRI_RM_DIRNI2_(MATHRI_RM_DIR_RUN, S, T, I, f, g, R, O)
#define MATHRI_RM_DIRANI2(S, T, I, f, g, R, O) MATHRI_RM_DIRNI2_(MATHRI_RM_DIR_RUNA, S, T, I, f, g, R, O)
#define MATHRI_RM_DIRVNI2(S, T, I, M, f, g, R) MATHRI_RM_DIRVNI2_(MATHRI_RM_DIR_RUNV, S, T, I, M, f, g, R)
#define MATHRI_RM_DIRVANI2(S, T, I, M, f, g, R) MATHRI_RM_DIRVNI2_(MATHRI_RM_DIR_RUNVA, S, T, I, M, f, g, R)
#define MATHRI_RM_ENTRY(f, ...) if (mathri_expect(MATHRI_RM_NOT_RN(), 0)) return f##__rn(__VA_ARGS__)
#define MATHRI_RM_ALT(g, ...) if (mathri_expect(MATHRI_RM_NOT_RN(), 0)) return g(__VA_ARGS__)
#define MATHRI_RM_ALT64_IN(x, b) ((mathri_bits64(x) & UINT64_C(0x7fffffffffffffff)) < (b))
#define MATHRI_RM_ALT64(f, g, b, x) \
  if (mathri_expect(MATHRI_RM_NOT_RN(), 0)) return MATHRI_RM_ALT64_IN(x, b) ? g(x) : f##__rn(x)
#define MATHRI_RM_ALTDIR64(f, g, lo, b, x) \
  if (mathri_expect(MATHRI_RM_NOT_RN(), 0)) { \
    if ((mathri_bits64(x) & UINT64_C(0x7fffffffffffffff)) - (lo) < (b) - (lo)) { \
      double mathri_y = g(x); \
      if (mathri_y == mathri_y) return mathri_y; \
    } \
    return f##__rn(x); \
  }
#define MATHRI_RM_ALT64V(f, g, b, L, x) \
  if (mathri_expect(MATHRI_RM_NOT_RN(), 0)) { \
    int mathri_in = 1, mathri_out = 1; \
    for (int mathri_i = 0; mathri_i < (L); mathri_i++) { \
      int mathri_t = MATHRI_RM_ALT64_IN(x[mathri_i], b); mathri_in &= mathri_t; mathri_out &= !mathri_t; \
    } \
    if (mathri_in) return g(x); \
    if (mathri_out) return f##_x##L##__rn(x); \
    for (int mathri_i = 0; mathri_i < (L); mathri_i++) x[mathri_i] = f(x[mathri_i]); \
    return x; \
  }
#else
#define MATHRI_RM_RETRY(S, T, f)
#define MATHRI_RM_RETRY2(S, T, f)
#define MATHRI_RM_RETRYN(S, T, f)
#define MATHRI_RM_RETRYN2(S, T, f)
#define MATHRI_RM_RETRYI2(S, T, I, f)
#define MATHRI_RM_RETRYNI2(S, T, I, f)
#define MATHRI_RM_RETRYR(S, R, T, f)
#define MATHRI_RM_RETRYR2(S, R, T, f)
#define MATHRI_RM_RETRYRN2(S, R, T, f)
#define MATHRI_RM_RETRYRI2(S, R, T, I, f)
#define MATHRI_RM_RETRYRNI2(S, R, T, I, f)
#define MATHRI_RM_DIR(S, T, f, g, R, O)
#define MATHRI_RM_DIRA(S, T, f, g, R, O)
#define MATHRI_RM_DIRV(S, T, I, f, g, R)
#define MATHRI_RM_DIRVA(S, T, I, f, g, R)
#define MATHRI_RM_DIR2(S, T, f, g, R, O)
#define MATHRI_RM_DIRA2(S, T, f, g, R, O)
#define MATHRI_RM_DIRV2(S, T, I, f, g, R)
#define MATHRI_RM_DIRVA2(S, T, I, f, g, R)
#define MATHRI_RM_DIRN2(S, T, f, g, R, O)
#define MATHRI_RM_DIRAN2(S, T, f, g, R, O)
#define MATHRI_RM_DIRVN2(S, T, I, f, g, R)
#define MATHRI_RM_DIRVAN2(S, T, I, f, g, R)
#define MATHRI_RM_DIRI2(S, T, I, f, g, R, O)
#define MATHRI_RM_DIRAI2(S, T, I, f, g, R, O)
#define MATHRI_RM_DIRVI2(S, T, I, M, f, g, R)
#define MATHRI_RM_DIRVAI2(S, T, I, M, f, g, R)
#define MATHRI_RM_DIRNI2(S, T, I, f, g, R, O)
#define MATHRI_RM_DIRANI2(S, T, I, f, g, R, O)
#define MATHRI_RM_DIRVNI2(S, T, I, M, f, g, R)
#define MATHRI_RM_DIRVANI2(S, T, I, M, f, g, R)
#define MATHRI_RM_ENTRY(f, ...) (void)0
#define MATHRI_RM_ALT(g, ...) (void)0
#define MATHRI_RM_ALT64(f, g, b, x) (void)0
#define MATHRI_RM_ALTDIR64(f, g, lo, b, x) (void)0
#define MATHRI_RM_ALT64V(f, g, b, L, x) (void)0
#endif

/* Failure (IR `fail`): a program that cannot decide its result reports the public function that
   was called (fn) and its n arguments on stderr, and aborts. Only programs that can fail call it;
   it is defined once, in shared/fail.c. */
MATHRI_HIDDEN MATHRI_NORETURN MATHRI_NOINLINE MATHRI_COLD void mathri_fail(const char *fn, int n, ...);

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
static inline MATHRI_ALWAYS_INLINE double mathri_opq64(double a) {
#ifdef MATHRI_OPAQUE_FP
  MATHRI_OPAQUE_FP(a);
#endif
  return a;
}

/* The high 64 bits of the 128-bit product of a and b (IR `umulhi` on 64-bit words): one
   instruction where the compiler has 128-bit integers (umulh on AArch64, mul on x86-64), else the
   product of the 32-bit halves. */
#ifdef __SIZEOF_INT128__
__extension__ typedef unsigned __int128 mathri_u128;
static inline MATHRI_ALWAYS_INLINE uint64_t mathri_umulhi64(uint64_t a, uint64_t b) {
  return (uint64_t)(((mathri_u128)a * b) >> 64);
}
#else
static inline MATHRI_ALWAYS_INLINE uint64_t mathri_umulhi64(uint64_t a, uint64_t b) {
  const uint64_t al = a & 0xffffffffu, ah = a >> 32, bl = b & 0xffffffffu, bh = b >> 32;
  const uint64_t ll = al * bl, lh = al * bh, hl = ah * bl;
  const uint64_t mid = (ll >> 32) + (lh & 0xffffffffu) + (hl & 0xffffffffu);
  return ah * bh + (lh >> 32) + (hl >> 32) + (mid >> 32);
}
#endif

/* Whether the dynamic rounding mode is round-to-nearest-even (IR `isRn`), by arithmetic (as
   Mathri.F32.Dual's first test did): (1 + 2^-53) + 1.5*2^-53 is 1 + 2^-52 in that mode only (the
   first sum is a tie). The 1 is opaque, so that the compiler does not fold the test, and the
   addends come from a pool behind an opaque pointer, one load for both (as the printed pools).
   Without the guard (-DMATHRI_RM_GUARD=0) the caller stays in round-to-nearest, and the test is 1. */
static inline MATHRI_ALWAYS_INLINE int mathri_is_rn(void) {
#if !MATHRI_RM_GUARD
  return 1;
#else
  static const double k_tab[2] MATHRI_POOL_ALIGN(2 * sizeof(double)) = {0x1p-53, 0x1.8p-53};
  const double *k = k_tab;
  double one = 0x1p0;
  MATHRI_OPAQUE(k);
#ifdef MATHRI_OPAQUE_FP
  MATHRI_OPAQUE_FP(one);
#else
  MATHRI_SPILL(one);
#endif
  return mathri_bits64(one + k[0] + k[1]) == UINT64_C(0x3ff0000000000001);
#endif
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
   (MATHRI_OPAQUE_FP, MATHRI_KEEP_FP; elsewhere, volatile accesses). */
#ifdef MATHRI_FP_REG
#define MATHRI_FLAG(name, T, op) \
  static inline MATHRI_ALWAYS_INLINE MATHRI_UNUSED void name(T b) { \
    MATHRI_OPAQUE_FP(b); \
    const T v = op; \
    MATHRI_KEEP_FP(v); \
  }
#else
#define MATHRI_FLAG(name, T, op) \
  static inline MATHRI_ALWAYS_INLINE MATHRI_UNUSED void name(T a) { \
    volatile T v = a; \
    const T b = v; \
    v = op; \
  }
#endif
MATHRI_FLAG(mathri_flag_invalid_f, float, (b - b) * mathri_inff())
MATHRI_FLAG(mathri_flag_divbyzero_f, float, 1.0f / b)
MATHRI_FLAG(mathri_flag_overflow_f, float, b * b)
MATHRI_FLAG(mathri_flag_underflow_f, float, b * 0x1.fffffep-1f)
MATHRI_FLAG(mathri_flag_invalid_d, double, (b - b) * mathri_inf())
MATHRI_FLAG(mathri_flag_divbyzero_d, double, 1.0 / b)
MATHRI_FLAG(mathri_flag_overflow_d, double, b * b)
MATHRI_FLAG(mathri_flag_underflow_d, double, b * 0x1.fffffffffffffp-1)
MATHRI_FLAG(mathri_flag_inexact_f, float, b + 0x1p-100f)
MATHRI_FLAG(mathri_flag_inexact_d, double, b + 0x1p-1000)
static inline MATHRI_UNUSED int mathri_rm_dir_nan_float(float a) {
  uint32_t u;
  mathri_memcpy(&u, &a, 4);
  return (u & 0x7fffffffu) > 0x7f800000u;
}
static inline MATHRI_UNUSED int mathri_rm_dir_fin_float(float a) {
  uint32_t u;
  mathri_memcpy(&u, &a, 4);
  return (u & 0x7fffffffu) < 0x7f800000u;
}
static inline MATHRI_UNUSED int mathri_rm_dir_nan_double(double a) {
  uint64_t u;
  mathri_memcpy(&u, &a, 8);
  return (u & UINT64_C(0x7fffffffffffffff)) > UINT64_C(0x7ff0000000000000);
}
static inline MATHRI_UNUSED int mathri_rm_dir_fin_double(double a) {
  uint64_t u;
  mathri_memcpy(&u, &a, 8);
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
static inline MATHRI_UNUSED void mathri_rm_dir_flags_float(float y, float lo, float hi,
                                                                      int nan, int fin, int o) {
  if (lo == hi) {
    if (fin && mathri_isinf(lo)) mathri_flag_divbyzero_f(0.0f);
  } else if (mathri_isnan(lo)) {
    if (!nan) mathri_flag_invalid_f(0.0f);
  } else if (o || mathri_isinf(y)) mathri_flag_overflow_f(0x1.fffffep127f);
  else if (mathri_isless(mathri_fabsf(lo), 0x1p-126f) ||
           mathri_isless(mathri_fabsf(hi), 0x1p-126f)) mathri_flag_underflow_f(0x1p-149f);
  else mathri_flag_inexact_f(1.0f);
}
static inline MATHRI_UNUSED void mathri_rm_dir_flags_double(double y, double lo, double hi,
                                                                       int nan, int fin, int o) {
  if (lo == hi) {
    if (fin && mathri_isinf(lo)) mathri_flag_divbyzero_d(0.0);
  } else if (mathri_isnan(lo)) {
    if (!nan) mathri_flag_invalid_d(0.0);
  } else if (o || mathri_isinf(y)) mathri_flag_overflow_d(0x1.fffffffffffffp1023);
  else if (mathri_isless(mathri_fabs(lo), 0x1p-1022) ||
           mathri_isless(mathri_fabs(hi), 0x1p-1022)) mathri_flag_underflow_d(0x1p-1074);
  else mathri_flag_inexact_d(1.0);
}


#endif
