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
   that another runs outside round-to-nearest (MATHRI_RM_ALT) is hidden instead: MATHRI_IMPL_ALT. One that another tries
   outside round-to-nearest (MATHRI_RM_TRY and the like) is part of that one's f__try, its only
   caller: a call would save the same registers twice (6 cycles of exp's 12). */
#define MATHRI_IMPL_TRY static inline MATHRI_ALWAYS_INLINE MATHRI_UNUSED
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

/* The low k bits of x, 32 < k < 64. With BMI2 clang turns x & (2^k - 1) into a move of k to the low
   byte of a register and bzhi, which reads all of it, so that it waits for the register's old value,
   like the conversions below: the mask is a constant the compiler does not see. */
static inline MATHRI_ALWAYS_INLINE uint64_t mathri_low64(uint64_t x, int k) {
  uint64_t m = (UINT64_C(1) << k) - 1;
#ifdef __BMI2__
  MATHRI_OPAQUE(m);
#endif
  return x & m;
}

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

/* Square roots and conversions on x86. Their scalar instructions write the low lane of an XMM register
   and keep the rest, so each waits for whatever last wrote that register, in the previous call even:
   calls that could overlap then run one after another. Compilers break the dependency only where they
   judge it worthwhile. Here the rest comes from the operand itself (AVX's third operand, or the same
   register), or from a register zeroed just before. (An asm operand tied to a result of another type
   is no way to get the same register: clang converts it first.) */
#if defined(__SSE2__)
#ifdef __AVX__
#define MATHRI_X86_SQRT(op) "v" op " %1, %1, %0"
#define MATHRI_X86_F2F(op) "v" op " %1, %1, %0"
#define MATHRI_X86_I2F(op) "vpxor %0, %0, %0\n\tv" op " %1, %0, %0"
#else
#define MATHRI_X86_SQRT(op) op " %0, %0"
#define MATHRI_X86_F2F(op) "xorps %0, %0\n\t" op " %1, %0"
#define MATHRI_X86_I2F(op) "pxor %0, %0\n\t" op " %1, %0"
#endif
#define MATHRI_X86_CVT(name, R, A, C, text) \
  static inline MATHRI_ALWAYS_INLINE R name(A a) { \
    R r; \
    __asm__(text : "=&x"(r) : C(a)); \
    return r; \
  }
#endif

/* The square root, IEEE 754 squareRoot: one instruction, never a call of the library's sqrt, which
   __builtin_sqrt keeps for negative inputs unless errno is off. */
#if defined(__SSE2__)
static inline MATHRI_ALWAYS_INLINE float mathri_sqrtf(float a) {
#ifdef __AVX__
  float r;
  __asm__(MATHRI_X86_SQRT("sqrtss") : "=x"(r) : "x"(a));
  return r;
#else
  __asm__(MATHRI_X86_SQRT("sqrtss") : "+x"(a));
  return a;
#endif
}
static inline MATHRI_ALWAYS_INLINE double mathri_sqrt(double a) {
#ifdef __AVX__
  double r;
  __asm__(MATHRI_X86_SQRT("sqrtsd") : "=x"(r) : "x"(a));
  return r;
#else
  __asm__(MATHRI_X86_SQRT("sqrtsd") : "+x"(a));
  return a;
#endif
}
#elif defined(__NO_MATH_ERRNO__)
#define mathri_sqrtf(a) __builtin_sqrtf(a)
#define mathri_sqrt(a) __builtin_sqrt(a)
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
   between the two. MATHRI_RM_RETRY2 is for `f(T x, T y)`, MATHRI_RM_RETRY3 for three, MATHRI_RM_RETRYI2(S, T, I, f) for
   `f(T x, I n)` (I an int64_t or a vector of them); MATHRI_RM_RETRYN, MATHRI_RM_RETRYN2 and
   MATHRI_RM_RETRYNI2 for a program that can fail, which takes the public name first;
   MATHRI_RM_RETRYR, MATHRI_RM_RETRYR2 and MATHRI_RM_RETRYR3 for a result of another type R (the interval versions),
   MATHRI_RM_RETRYRN2 and MATHRI_RM_RETRYRNI2 for one that can fail.
   MATHRI_RM_ENTRY(f, args) begins the program: in any mode but round-to-nearest it returns
   f__rn(args). MATHRI_RM_ALT(g, args) begins the program instead: in any mode but round-to-nearest
   it returns g(args), a program of the same function that keeps a promise at least as strong in
   every mode (Mathri.AltMode32, Mathri.AltMode64), with no change of mode.
   MATHRI_RM_ALT64(f, g, b, x) begins a binary64 program instead: in any mode but round-to-nearest
   it returns g(x), a program proved in the caller's mode where the word of |x| is below b
   (Mathri.AltMode64), and f__rn(x) elsewhere. The other choices are a function f__try, which the
   macros below define before the program and MATHRI_RM_ENTRY_TRY(f, args) calls in any mode but
   round-to-nearest: written in the program itself, their calls would make it save registers in every
   mode (2 to 5 cycles of hypot's 4). It is not marked cold, which would compile it for size (50
   cycles more on 8 lanes). MATHRI_RM_ALT64V(f, g, b, L) does the same as MATHRI_RM_ALT64 on
   L lanes: g(x) on those below b, f_xL__rn(x) on the others; it runs only the one that every lane
   takes, if any.
   MATHRI_RM_ENTRY_SWITCH(f, g, args) is for as many lanes as make one change of mode cost less than what
   g, f__try or a program of the caller's mode, costs more than f__rn: it runs f__rn on the Apple M4 (MATHRI_M4), g elsewhere
   (Mathri.Registry.Entries.switchLanesNoFma).
   MATHRI_RM_ALTDIR64(f, g, lo, b) is for a correctly rounded binary64 program that takes the
   directed modes from an interval version (MATHRI_RM_DIR below): where the word of |x| is in
   [lo, b), it first runs g(x), a fast path proved in the caller's mode
   (Mathri.AltDir64) that returns f(x) rounded in that mode (or the value f's promise states where
   rounding does not say it, such as the sign of a zero) or NaN when it cannot decide, and returns
   f__rn(x) on NaN and elsewhere. On [lo, b), g raises no flag but inexact (lo keeps out the
   inputs where an intermediate could underflow), so the flags are those of f__rn on the same input
   but for inexact, which g may raise on an exact result (exp2 at the integers), as the
   round-to-nearest program does (C Annex F leaves inexact unspecified). MATHRI_RM_ALTDIR64V does
   the same on L lanes: where g decides all but one or two (MATHRI_RM_FEW; each costs a
   change of mode), f__rn takes those one by one,
   else f_xL__rn takes them all: each rounds correctly.
   MATHRI_RM_FIRST64(g, lo, b, x) is the same for a correctly rounded program that is itself right in
   every mode (Mathri.CRMode64), only slower than g: where g does not decide, the program goes on.
   MATHRI_RM_FIRST64V does it on L lanes, all by g or all by the program, and only when a word is below
   w: elsewhere the program is as fast.
   MATHRI_RM_TRY(T, f, (params), (args), g, (args)) is for a program of any arguments and of result
   T: it returns g(args), a program proved in the caller's mode
   (Mathri.TryMode, Mathri.TryDir), unless that is NaN, undecided, and then f__rn(args). g itself
   tells which arguments it covers, and raises no flag but inexact on the others. The two lists of
   arguments differ for an f that can fail, whose first one is a name. MATHRI_RM_TRYV(T, L, …) does
   the same on L lanes, T their type: where g decides all but a few, the scalar f1__rn takes those one by
   one, args1 its arguments on the lane mathri_i, else f__rn takes them. MATHRI_RM_TRYI and MATHRI_RM_TRYIV do it for an interval version
   (Mathri.TryIn), undecided where the lower end is NaN (T1 the scalar result).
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
   unspecified flags (no O). MATHRI_RM_DIR2 and MATHRI_RM_DIRV2 are for `f(T x, T y)`, MATHRI_RM_DIR3 and MATHRI_RM_DIRV3 for three,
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
#define MATHRI_RM_RETRY3(S, T, f) S T f(T x, T y, T z); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(T x, T y, T z) { \
    MATHRI_RM_RUN(T, f(x, y, z), MATHRI_SPILL(x); MATHRI_SPILL(y); MATHRI_SPILL(z);) \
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
#define MATHRI_RM_RETRYR3(S, R, T, f) S R f(T x, T y, T z); \
  static MATHRI_NOINLINE MATHRI_COLD R f##__rn(T x, T y, T z) { \
    MATHRI_RM_RUN(R, f(x, y, z), MATHRI_SPILL(x); MATHRI_SPILL(y); MATHRI_SPILL(z);) \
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
/* As MATHRI_RM_RETRYR2 for the complex functions of two complex arguments, or of one and an integer. */
#define MATHRI_RM_RETRYR4(S, R, T, f) S R f(T x, T y, T u, T v); \
  static MATHRI_NOINLINE MATHRI_COLD R f##__rn(T x, T y, T u, T v) { \
    MATHRI_RM_RUN(R, f(x, y, u, v), \
      MATHRI_SPILL(x); MATHRI_SPILL(y); MATHRI_SPILL(u); MATHRI_SPILL(v);) \
  }
#define MATHRI_RM_RETRYRI3(S, R, T, I, f) S R f(T x, T y, I n); \
  static MATHRI_NOINLINE MATHRI_COLD R f##__rn(T x, T y, I n) { \
    MATHRI_RM_RUN(R, f(x, y, n), MATHRI_SPILL(x); MATHRI_SPILL(y); MATHRI_SPILL(n);) \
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
/* The cold path's result has a name of its own (z is an argument). */
#define MATHRI_RM_DIR3_(RUN, S, T, f, g, R, O) S T f(T x, T y, T z); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__dir3(int d, int o, R e, int nan, int fin) { \
    MATHRI_RM_DIR_SEL(T, nan, fin) \
  } \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(T x, T y, T z) { \
    RUN(g, R, (x, y, z), O, \
                      MATHRI_SPILL(x); MATHRI_SPILL(y); MATHRI_SPILL(z);) \
    return f##__dir3(d, o, e, MATHRI_RM_DIR_NAN(T, x) || MATHRI_RM_DIR_NAN(T, y) || MATHRI_RM_DIR_NAN(T, z), \
                     MATHRI_RM_DIR_FIN(T, x) && MATHRI_RM_DIR_FIN(T, y) && MATHRI_RM_DIR_FIN(T, z)); \
  }
#define MATHRI_RM_DIRV3_(RUN, S, T, I, f, g, R) S T f(T x, T y, T z); \
  static MATHRI_NOINLINE MATHRI_COLD T f##__rn(T x, T y, T z) { \
    RUN(g, R, (x, y, z), \
                       MATHRI_SPILL(x); MATHRI_SPILL(y); MATHRI_SPILL(z);) \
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
/* MATHRI_RM_DIR, and MATHRI_RM_DIRA's f__any beside it, for MATHRI_RM_ALTDIR64E */
#define MATHRI_RM_DIRE(S, T, f, g, R, O) MATHRI_RM_DIR(S, T, f, g, R, O) \
  static MATHRI_NOINLINE MATHRI_COLD T f##__any(T x) { \
    MATHRI_RM_DIR_RUNA(g, R, (x), O, MATHRI_SPILL(x);) \
    MATHRI_RM_DIR_SEL(T, MATHRI_RM_DIR_NAN(T, x), MATHRI_RM_DIR_FIN(T, x)) \
  }
#define MATHRI_RM_DIRV(S, T, I, f, g, R) MATHRI_RM_DIRV_(MATHRI_RM_DIR_RUNV, S, T, I, f, g, R)
#define MATHRI_RM_DIRVA(S, T, I, f, g, R) MATHRI_RM_DIRV_(MATHRI_RM_DIR_RUNVA, S, T, I, f, g, R)
#define MATHRI_RM_DIR2(S, T, f, g, R, O) MATHRI_RM_DIR2_(MATHRI_RM_DIR_RUN, S, T, f, g, R, O)
#define MATHRI_RM_DIRA2(S, T, f, g, R, O) MATHRI_RM_DIR2_(MATHRI_RM_DIR_RUNA, S, T, f, g, R, O)
#define MATHRI_RM_DIRV2(S, T, I, f, g, R) MATHRI_RM_DIRV2_(MATHRI_RM_DIR_RUNV, S, T, I, f, g, R)
#define MATHRI_RM_DIRVA2(S, T, I, f, g, R) MATHRI_RM_DIRV2_(MATHRI_RM_DIR_RUNVA, S, T, I, f, g, R)
#define MATHRI_RM_DIR3(S, T, f, g, R, O) MATHRI_RM_DIR3_(MATHRI_RM_DIR_RUN, S, T, f, g, R, O)
#define MATHRI_RM_DIRA3(S, T, f, g, R, O) MATHRI_RM_DIR3_(MATHRI_RM_DIR_RUNA, S, T, f, g, R, O)
#define MATHRI_RM_DIRV3(S, T, I, f, g, R) MATHRI_RM_DIRV3_(MATHRI_RM_DIR_RUNV, S, T, I, f, g, R)
#define MATHRI_RM_DIRVA3(S, T, I, f, g, R) MATHRI_RM_DIRV3_(MATHRI_RM_DIR_RUNVA, S, T, I, f, g, R)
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
#define MATHRI_RM_ALT64_IN(x, b) (mathri_low64(mathri_bits64(x), 63) < (b))
#define MATHRI_RM_ALT64(f, g, b, x) \
  if (mathri_expect(MATHRI_RM_NOT_RN(), 0)) return MATHRI_RM_ALT64_IN(x, b) ? g(x) : f##__rn(x)
#define MATHRI_RM_ENTRY_TRY(f, ...) if (mathri_expect(MATHRI_RM_NOT_RN(), 0)) return f##__try(__VA_ARGS__)
#if MATHRI_M4
#define MATHRI_RM_ENTRY_SWITCH(f, g, ...) \
  if (mathri_expect(MATHRI_RM_NOT_RN(), 0)) return 1 ? f##__rn(__VA_ARGS__) : g(__VA_ARGS__)
#define MATHRI_RM_ENTRY_M4(f, g, ...) \
  if (mathri_expect(MATHRI_RM_NOT_RN(), 0)) return 0 ? f##__rn(__VA_ARGS__) : g(__VA_ARGS__)
#else
#define MATHRI_RM_ENTRY_SWITCH(f, g, ...) \
  if (mathri_expect(MATHRI_RM_NOT_RN(), 0)) return 0 ? f##__rn(__VA_ARGS__) : g(__VA_ARGS__)
#define MATHRI_RM_ENTRY_M4(f, g, ...) \
  if (mathri_expect(MATHRI_RM_NOT_RN(), 0)) return 1 ? f##__rn(__VA_ARGS__) : g(__VA_ARGS__)
#endif
#define MATHRI_RM_FIRST64(g, lo, b, x) \
  if (mathri_expect(MATHRI_RM_NOT_RN(), 0) && mathri_low64(mathri_bits64(x), 63) - (lo) < (b) - (lo)) { \
    const double mathri_y = g(x); \
    if (mathri_expect(mathri_y == mathri_y, 1)) return mathri_y; \
  } (void)0
#define MATHRI_RM_FIRST64V(g, lo, b, w, L, x) \
  if (mathri_expect(MATHRI_RM_NOT_RN(), 0)) { \
    int mathri_in = 1, mathri_any = 0; \
    for (int i = 0; i < (L); i++) { \
      const uint64_t mathri_a = mathri_low64(mathri_bits64(x[i]), 63); \
      mathri_in &= mathri_a - (lo) < (b) - (lo); \
      mathri_any |= mathri_a < (w); \
    } \
    if (mathri_in & mathri_any) { \
      const mathri_f64x##L mathri_y = g(x); \
      for (int i = 0; i < (L); i++) mathri_in &= mathri_y[i] == mathri_y[i]; \
      if (mathri_expect(mathri_in, 1)) return mathri_y; \
    } \
  } (void)0
/* Outside [lo, b) `out` decides, and where g returns NaN f__rn: in round-to-nearest, as the interval
   version without a change of mode has the kernel of g, which has just failed there. */
#define MATHRI_RM_ALTDIR64_(f, g, lo, b, out) \
  static MATHRI_NOINLINE double f##__try(double x) { \
    if (mathri_low64(mathri_bits64(x), 63) - (lo) < (b) - (lo)) { \
      const double y = g(x); \
      return mathri_expect(y == y, 1) ? y : f##__rn(x); \
    } \
    return out(x); \
  }
#define MATHRI_RM_ALTDIR64(f, g, lo, b) MATHRI_RM_ALTDIR64_(f, g, lo, b, f##__rn)
#define MATHRI_RM_ALTDIR64E(f, g, lo, b) MATHRI_RM_ALTDIR64_(f, g, lo, b, f##__any)
/* The same where g returns NaN on every x that it does not decide, so that no range is to check. What is left is
   mostly the hard inputs, 1 in 180 for the exponentials: on the Apple M4 the interval version decides them in the
   caller's mode (f##__any) for less than two changes of the mode, elsewhere for more. */
#if MATHRI_M4
#define MATHRI_RM_HARD64(f) f##__any
#else
#define MATHRI_RM_HARD64(f) f##__rn
#endif
#define MATHRI_RM_ALTDIR64A(f, g) \
  static MATHRI_NOINLINE double f##__try(double x) { \
    (void)f##__any; (void)f##__rn; \
    const double y = g(x); \
    return mathri_expect(y == y, 1) ? y : MATHRI_RM_HARD64(f)(x); \
  }
#define MATHRI_RM_ALTDIR64VA(f, g, L) \
  static MATHRI_NOINLINE mathri_f64x##L f##_x##L##__try(mathri_f64x##L x) { \
    mathri_f64x##L y = g(x); \
    unsigned out = 0, n = 0; \
    for (int i = 0; i < (L); i++) { \
      const unsigned t = y[i] != y[i]; \
      out |= t << i; \
      n += t; \
    } \
    if (mathri_expect(n == 0, 1)) return y; \
    if (!MATHRI_RM_FEW(n, L)) return f##_x##L##__rn(x); \
    for (int i = 0; i < (L); i++) \
      if (out >> i & 1) y[i] = MATHRI_RM_HARD64(f)(x[i]); \
    return y; \
  }
#define MATHRI_RM_ALT64V(f, g, b, L) \
  static MATHRI_NOINLINE mathri_f64x##L f##_x##L##__try(mathri_f64x##L x) { \
    int in = 1, out = 1; \
    for (int i = 0; i < (L); i++) { \
      const int t = MATHRI_RM_ALT64_IN(x[i], b); \
      in &= t; \
      out &= !t; \
    } \
    if (in) return g(x); \
    mathri_f64x##L y = f##_x##L##__rn(x); \
    if (out) return y; \
    const mathri_f64x##L z = g(x); \
    for (int i = 0; i < (L); i++) \
      if (MATHRI_RM_ALT64_IN(x[i], b)) y[i] = z[i]; \
    return y; \
  }
/* A binary64 kernel on [lo,b) in magnitude words. Doubling the bits is
   modulo 2^64 and drops the sign. Outside, a separate scalar program handles
   the two ends or returns NaN to request the round-to-nearest program. */
#define MATHRI_IN_WINDOW64(x, lo, b) \
  (mathri_bits64(x) * 2 - (lo) * 2 < ((b) - (lo)) * 2)
#define MATHRI_RM_WINDOW64_END(f) \
  MATHRI_IMPL_TRY double f##_end(double x); \
  static MATHRI_NOINLINE double f##__cold(double x) { \
    const double t = f##_end(x); \
    return mathri_expect(t == t, 1) ? t : f##__rn(x); \
  }
#define MATHRI_RM_WINDOW64(f, g, lo, b, x) \
  if (mathri_expect(MATHRI_RM_NOT_RN(), 0)) \
    return mathri_expect(MATHRI_IN_WINDOW64(x, lo, b), 1) ? g(x) : f##__cold(x)
#define MATHRI_RM_WINDOW64V(f, g, lo, b, L) \
  static MATHRI_NOINLINE mathri_f64x##L f##_x##L##__try(mathri_f64x##L x) { \
    int in = 1; \
    for (int i = 0; i < (L); i++) in &= MATHRI_IN_WINDOW64(x[i], lo, b); \
    if (mathri_expect(in, 1)) return g(x); \
    mathri_f64x##L y; \
    for (int i = 0; i < (L); i++) y[i] = f(x[i]); \
    return y; \
  }
#define MATHRI_RM_FEW(n, L) ((n) <= ((L) < 8 ? 1 : 2))
#define MATHRI_RM_ALTDIR64V(f, g, lo, b, L) MATHRI_RM_ALTDIR64V_(f, g, lo, b, L, f##__rn)
#define MATHRI_RM_ALTDIR64VE(f, g, lo, b, L) MATHRI_RM_ALTDIR64V_(f, g, lo, b, L, f##__any)
#define MATHRI_RM_ALTDIR64V_(f, g, lo, b, L, far) \
  static MATHRI_NOINLINE mathri_f64x##L f##_x##L##__try(mathri_f64x##L x) { \
    mathri_f64x##L y = g(x); \
    unsigned out = 0, n = 0; \
    for (int i = 0; i < (L); i++) { \
      const unsigned t = !((mathri_low64(mathri_bits64(x[i]), 63) - (lo) < (b) - (lo)) & (y[i] == y[i])); \
      out |= t << i; \
      n += t; \
    } \
    if (mathri_expect(n == 0, 1)) return y; \
    if (!MATHRI_RM_FEW(n, L)) return f##_x##L##__rn(x); \
    for (int i = 0; i < (L); i++) \
      if (out >> i & 1) y[i] = y[i] == y[i] ? far(x[i]) : f##__rn(x[i]); \
    return y; \
  }
#define MATHRI_RM_TRY(T, f, params, args, g, gargs) \
  static MATHRI_NOINLINE T f##__try params { \
    const T mathri_y = g gargs; \
    return mathri_expect(mathri_y == mathri_y, 1) ? mathri_y : f##__rn args; \
  }
#define MATHRI_RM_TRYV(T, L, f, params, args, g, gargs, f1, args1) \
  static MATHRI_NOINLINE T f##__try params { \
    T mathri_y = g gargs; \
    unsigned mathri_out = 0, mathri_n = 0; \
    for (int mathri_i = 0; mathri_i < (L); mathri_i++) { \
      const unsigned mathri_t = mathri_y[mathri_i] != mathri_y[mathri_i]; \
      mathri_out |= mathri_t << mathri_i; \
      mathri_n += mathri_t; \
    } \
    if (mathri_expect(mathri_n == 0, 1)) return mathri_y; \
    if (MATHRI_RM_FEW(mathri_n, L)) { \
      for (int mathri_i = 0; mathri_i < (L); mathri_i++) \
        if (mathri_out >> mathri_i & 1) mathri_y[mathri_i] = f1##__rn args1; \
      return mathri_y; \
    } \
    const T mathri_z = f##__rn args; \
    for (int mathri_i = 0; mathri_i < (L); mathri_i++) \
      if (mathri_out >> mathri_i & 1) mathri_y[mathri_i] = mathri_z[mathri_i]; \
    return mathri_y; \
  }
/* As MATHRI_RM_TRY, where NaN can also be the result: g says "undecided" by the NaN of one word. */
#define MATHRI_RM_UNDECIDED_float(y) (mathri_bits(y) == 0x7fc00001)
#define MATHRI_RM_UNDECIDED_double(y) (mathri_bits64(y) == UINT64_C(0x7ff8000000000001))
#define MATHRI_RM_TRYN(T, f, params, args, g, gargs) \
  static MATHRI_NOINLINE T f##__try params { \
    const T mathri_y = g gargs; \
    return mathri_expect(MATHRI_RM_UNDECIDED_##T(mathri_y), 0) ? f##__rn args : mathri_y; \
  }
#define MATHRI_RM_TRYNV(T, L, S, f, params, args, g, gargs, f1, args1) \
  static MATHRI_NOINLINE T f##__try params { \
    T mathri_y = g gargs; \
    unsigned mathri_out = 0, mathri_n = 0; \
    for (int mathri_i = 0; mathri_i < (L); mathri_i++) { \
      const S mathri_s = mathri_y[mathri_i]; \
      const unsigned mathri_t = MATHRI_RM_UNDECIDED_##S(mathri_s); \
      mathri_out |= mathri_t << mathri_i; \
      mathri_n += mathri_t; \
    } \
    if (mathri_expect(mathri_n == 0, 1)) return mathri_y; \
    if (MATHRI_RM_FEW(mathri_n, L)) { \
      for (int mathri_i = 0; mathri_i < (L); mathri_i++) \
        if (mathri_out >> mathri_i & 1) mathri_y[mathri_i] = f1##__rn args1; \
      return mathri_y; \
    } \
    const T mathri_z = f##__rn args; \
    for (int mathri_i = 0; mathri_i < (L); mathri_i++) \
      if (mathri_out >> mathri_i & 1) mathri_y[mathri_i] = mathri_z[mathri_i]; \
    return mathri_y; \
  }
#define MATHRI_RM_TRYI(T, f, params, args, g, gargs) \
  static MATHRI_NOINLINE T f##__try params { \
    const T mathri_y = g gargs; \
    return mathri_expect(mathri_y.lo == mathri_y.lo, 1) ? mathri_y : f##__rn args; \
  }
#define MATHRI_RM_TRYIV(T, L, f, params, args, g, gargs, T1, f1, args1) \
  static MATHRI_NOINLINE T f##__try params { \
    T mathri_y = g gargs; \
    unsigned mathri_out = 0, mathri_n = 0; \
    for (int mathri_i = 0; mathri_i < (L); mathri_i++) { \
      const unsigned mathri_t = mathri_y.lo[mathri_i] != mathri_y.lo[mathri_i]; \
      mathri_out |= mathri_t << mathri_i; \
      mathri_n += mathri_t; \
    } \
    if (mathri_expect(mathri_n == 0, 1)) return mathri_y; \
    if (MATHRI_RM_FEW(mathri_n, L)) { \
      for (int mathri_i = 0; mathri_i < (L); mathri_i++) \
        if (mathri_out >> mathri_i & 1) { \
          const T1 mathri_z = f1##__rn args1; \
          mathri_y.lo[mathri_i] = mathri_z.lo; \
          mathri_y.hi[mathri_i] = mathri_z.hi; \
        } \
      return mathri_y; \
    } \
    const T mathri_z = f##__rn args; \
    for (int mathri_i = 0; mathri_i < (L); mathri_i++) \
      if (mathri_out >> mathri_i & 1) { \
        mathri_y.lo[mathri_i] = mathri_z.lo[mathri_i]; \
        mathri_y.hi[mathri_i] = mathri_z.hi[mathri_i]; \
      } \
    return mathri_y; \
  }
#else
#define MATHRI_RM_RETRY(S, T, f)
#define MATHRI_RM_RETRY2(S, T, f)
#define MATHRI_RM_RETRY3(S, T, f)
#define MATHRI_RM_RETRYN(S, T, f)
#define MATHRI_RM_RETRYN2(S, T, f)
#define MATHRI_RM_RETRYI2(S, T, I, f)
#define MATHRI_RM_RETRYNI2(S, T, I, f)
#define MATHRI_RM_RETRYR(S, R, T, f)
#define MATHRI_RM_RETRYR2(S, R, T, f)
#define MATHRI_RM_RETRYR3(S, R, T, f)
#define MATHRI_RM_RETRYRN2(S, R, T, f)
#define MATHRI_RM_RETRYRI2(S, R, T, I, f)
#define MATHRI_RM_RETRYRNI2(S, R, T, I, f)
#define MATHRI_RM_RETRYR4(S, R, T, f)
#define MATHRI_RM_RETRYRI3(S, R, T, I, f)
#define MATHRI_RM_DIR(S, T, f, g, R, O)
#define MATHRI_RM_DIRA(S, T, f, g, R, O)
#define MATHRI_RM_DIRE(S, T, f, g, R, O)
#define MATHRI_RM_DIRV(S, T, I, f, g, R)
#define MATHRI_RM_DIRVA(S, T, I, f, g, R)
#define MATHRI_RM_DIR2(S, T, f, g, R, O)
#define MATHRI_RM_DIRA2(S, T, f, g, R, O)
#define MATHRI_RM_DIRV2(S, T, I, f, g, R)
#define MATHRI_RM_DIRVA2(S, T, I, f, g, R)
#define MATHRI_RM_DIR3(S, T, f, g, R, O)
#define MATHRI_RM_DIRA3(S, T, f, g, R, O)
#define MATHRI_RM_DIRV3(S, T, I, f, g, R)
#define MATHRI_RM_DIRVA3(S, T, I, f, g, R)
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
#define MATHRI_RM_WINDOW64_END(f)
#define MATHRI_RM_WINDOW64(f, g, lo, b, x) (void)0
#define MATHRI_RM_WINDOW64V(f, g, lo, b, L)
#define MATHRI_RM_ENTRY_TRY(f, ...) (void)0
#define MATHRI_RM_ENTRY_SWITCH(f, g, ...) (void)0
#define MATHRI_RM_ENTRY_M4(f, g, ...) (void)0
#define MATHRI_RM_FIRST64(g, lo, b, x) (void)0
#define MATHRI_RM_FIRST64V(g, lo, b, w, L, x) (void)0
#define MATHRI_RM_ALTDIR64(f, g, lo, b)
#define MATHRI_RM_ALTDIR64E(f, g, lo, b)
#define MATHRI_RM_ALTDIR64A(f, g)
#define MATHRI_RM_ALTDIR64VA(f, g, L)
#define MATHRI_RM_ALT64V(f, g, b, L)
#define MATHRI_RM_ALTDIR64V(f, g, lo, b, L)
#define MATHRI_RM_ALTDIR64VE(f, g, lo, b, L)
#define MATHRI_RM_TRY(T, f, params, args, g, gargs)
#define MATHRI_RM_TRYV(T, L, f, params, args, g, gargs, f1, args1)
#define MATHRI_RM_TRYN(T, f, params, args, g, gargs)
#define MATHRI_RM_TRYNV(T, L, S, f, params, args, g, gargs, f1, args1)
#define MATHRI_RM_TRYI(T, f, params, args, g, gargs)
#define MATHRI_RM_TRYIV(T, L, f, params, args, g, gargs, T1, f1, args1)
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

/* c ? a : b as a select, never a branch, which an unpredictable condition (a sign, an interval)
   mispredicts, about 20 cycles each time. Written with the target's instructions, because a ?: need
   not be a select: compilers make it a branch on x86 for floats without AVX-512.
     mathri_selT(c, a, b)           c ? a : b
     mathri_selT_OPK(x, y, a, b)    x OP y ? a : b, comparing and selecting in one
     mathri_selT_posK(x, a, b)      a if the sign bit of the word x is clear, else b
   and below, for the choices that have shorter forms, mathri_selT_evenK, mathri_maxT, mathri_minT,
   mathri_xsgnT_K and mathri_negT_OPK,
   on a and b of type T (f, d: float, double; 32, 64: words) and x and y of type K; OPK is ltf, ltd,
   lt32, lt64, eq32 or eq64. MATHRI_SELECT: 3, AArch64 (fcmpe or cmp, then fcsel or csel); 2, AVX-512
   (masks); 1, SSE2 (a comparison's mask and a blend); 0, the plain ?: (other targets). x86 words take
   cmov, which has no intrinsic. */
#ifndef MATHRI_SELECT
#if defined(__AVX512F__)
#define MATHRI_SELECT 2
#elif defined(__SSE2__)
#define MATHRI_SELECT 1
#elif defined(__aarch64__)
#define MATHRI_SELECT 3
#else
#define MATHRI_SELECT 0
#endif
#endif
#if MATHRI_SELECT == 3 && defined(__ARM_NEON)
#include <arm_neon.h>
#endif
#if MATHRI_SELECT == 1 || MATHRI_SELECT == 2
#include <immintrin.h>
/* A 64-bit word in a vector register (32-bit x86 has no _mm_cvtsi64_si128). */
static inline MATHRI_ALWAYS_INLINE __m128i mathri_u64x(uint64_t x) {
#ifdef __x86_64__
  return _mm_cvtsi64_si128((int64_t)x);
#else
  return _mm_unpacklo_epi32(_mm_cvtsi32_si128((int32_t)(uint32_t)x), _mm_cvtsi32_si128((int32_t)(uint32_t)(x >> 32)));
#endif
}
#endif
#define MATHRI_SEL(T, type) static inline MATHRI_ALWAYS_INLINE type mathri_sel##T(int c, type a, type b)
#define MATHRI_SELP(T, type, K) \
  static inline MATHRI_ALWAYS_INLINE type mathri_sel##T##_pos##K(uint##K##_t x, type a, type b)
#define MATHRI_SELC(T, type, OPK, ktype) \
  static inline MATHRI_ALWAYS_INLINE type mathri_sel##T##_##OPK(ktype x, ktype y, type a, type b)
/* The six comparisons for the type T, by the select on an int. */
#define MATHRI_SELC_F(T, type) \
  MATHRI_SELC(T, type, ltf, float) { return mathri_sel##T(x < y, a, b); } \
  MATHRI_SELC(T, type, ltd, double) { return mathri_sel##T(x < y, a, b); }
#define MATHRI_SELC_W(T, type) \
  MATHRI_SELC(T, type, lt32, uint32_t) { return mathri_sel##T(x < y, a, b); } \
  MATHRI_SELC(T, type, lt64, uint64_t) { return mathri_sel##T(x < y, a, b); } \
  MATHRI_SELC(T, type, eq32, uint32_t) { return mathri_sel##T(x == y, a, b); } \
  MATHRI_SELC(T, type, eq64, uint64_t) { return mathri_sel##T(x == y, a, b); }
#define MATHRI_SELP_W(T, type) \
  MATHRI_SELP(T, type, 32) { return mathri_sel##T(x >> 31 == 0, a, b); } \
  MATHRI_SELP(T, type, 64) { return mathri_sel##T(x >> 63 == 0, a, b); }
#if MATHRI_SELECT == 3
/* SEL "%R0, %R3, %R4": the select on registers printed as R of the class C. */
#define MATHRI_SELA(T, type, C, SEL, R) \
  MATHRI_SEL(T, type) { \
    type r; \
    __asm__("cmp %w1, #0\n\t" SEL " %" R "0, %" R "2, %" R "3, ne" : "=" C(r) : "r"(c), C(a), C(b) : "cc"); \
    return r; \
  } \
  MATHRI_SELA1(T, type, C, SEL, R, ltf, float, "w", "w", "fcmpe", "s", "mi") \
  MATHRI_SELA1(T, type, C, SEL, R, ltd, double, "w", "w", "fcmpe", "d", "mi") \
  MATHRI_SELA1(T, type, C, SEL, R, lt32, uint32_t, "r", "rI", "cmp", "w", "lo") \
  MATHRI_SELA1(T, type, C, SEL, R, lt64, uint64_t, "r", "rI", "cmp", "x", "lo") \
  MATHRI_SELA1(T, type, C, SEL, R, eq32, uint32_t, "r", "rI", "cmp", "w", "eq") \
  MATHRI_SELA1(T, type, C, SEL, R, eq64, uint64_t, "r", "rI", "cmp", "x", "eq") \
  MATHRI_SELAP(T, type, C, SEL, R, 32, "w") \
  MATHRI_SELAP(T, type, C, SEL, R, 64, "x")
#define MATHRI_SELAP(T, type, C, SEL, R, K, W) \
  MATHRI_SELP(T, type, K) { \
    type r; \
    __asm__("cmp %" W "1, #0\n\t" SEL " %" R "0, %" R "2, %" R "3, ge" \
            : "=" C(r) : "r"(x), C(a), C(b) : "cc"); \
    return r; \
  }
#define MATHRI_SELA1(T, type, C, SEL, R, OPK, ktype, X, Y, CMP, K, cond) \
  MATHRI_SELC(T, type, OPK, ktype) { \
    type r; \
    __asm__(CMP " %" K "1, %" K "2\n\t" SEL " %" R "0, %" R "3, %" R "4, " cond \
            : "=" C(r) : X(x), Y(y), C(a), C(b) : "cc"); \
    return r; \
  }
MATHRI_SELA(f, float, "w", "fcsel", "s")
MATHRI_SELA(d, double, "w", "fcsel", "d")
MATHRI_SELA(32, uint32_t, "r", "csel", "w")
MATHRI_SELA(64, uint64_t, "r", "csel", "x")
#elif MATHRI_SELECT == 1 || MATHRI_SELECT == 2
#if MATHRI_SELECT == 2
/* Both values are in registers before the choice. A constant left to the compiler may be loaded by the
   masked move itself, and where the mask is clear such a load does not fault: from a page the process
   has not mapped yet it takes hundreds of cycles (about 600 on Zen 5) and leaves the page unmapped, so
   that every call pays again. (The SPMD versions' masked loads are of the function's own pool, one page
   that its other loads map: MATHRI_POOL_ALIGN.) */
#define MATHRI_IN_REG(v) __asm__("" : "+v"(v))
static inline MATHRI_ALWAYS_INLINE float mathri_blendf(__mmask8 k, float a, float b) {
  MATHRI_IN_REG(a);
  MATHRI_IN_REG(b);
  const __m128 y = _mm_set_ss(b);
  return _mm_cvtss_f32(_mm_mask_move_ss(y, k, y, _mm_set_ss(a)));
}
static inline MATHRI_ALWAYS_INLINE double mathri_blendd(__mmask8 k, double a, double b) {
  MATHRI_IN_REG(a);
  MATHRI_IN_REG(b);
  const __m128d y = _mm_set_sd(b);
  return _mm_cvtsd_f64(_mm_mask_move_sd(y, k, y, _mm_set_sd(a)));
}
#define MATHRI_SELX(T, type) \
  MATHRI_SEL(T, type) { return mathri_blend##T((__mmask8)(c != 0), a, b); } \
  MATHRI_SELC(T, type, ltf, float) { \
    return mathri_blend##T(_mm_cmp_ss_mask(_mm_set_ss(x), _mm_set_ss(y), _CMP_LT_OS), a, b); \
  } \
  MATHRI_SELC(T, type, ltd, double) { \
    return mathri_blend##T(_mm_cmp_sd_mask(_mm_set_sd(x), _mm_set_sd(y), _CMP_LT_OS), a, b); \
  } \
  MATHRI_SELC_W(T, type) \
  MATHRI_SELP(T, type, 32) { return mathri_blend##T((__mmask8)(x >> 31), b, a); } \
  MATHRI_SELP(T, type, 64) { return mathri_blend##T((__mmask8)(x >> 63), b, a); }
#else
/* k: all ones or zero in its low 64 bits. */
static inline MATHRI_ALWAYS_INLINE float mathri_blendf(__m128i k, float a, float b) {
  const __m128 m = _mm_castsi128_ps(k), x = _mm_set_ss(a), y = _mm_set_ss(b);
#ifdef __SSE4_1__
  return _mm_cvtss_f32(_mm_blendv_ps(y, x, m));
#else
  return _mm_cvtss_f32(_mm_or_ps(_mm_and_ps(m, x), _mm_andnot_ps(m, y)));
#endif
}
static inline MATHRI_ALWAYS_INLINE double mathri_blendd(__m128i k, double a, double b) {
  const __m128d m = _mm_castsi128_pd(k), x = _mm_set_sd(a), y = _mm_set_sd(b);
#ifdef __SSE4_1__
  return _mm_cvtsd_f64(_mm_blendv_pd(y, x, m));
#else
  return _mm_cvtsd_f64(_mm_or_pd(_mm_and_pd(m, x), _mm_andnot_pd(m, y)));
#endif
}
#ifdef __x86_64__
/* x < y as a mask: the borrow of x - y, spread by sbb. The register is zeroed first, because not
   every processor knows that sbb of a register with itself does not depend on it. */
static inline MATHRI_ALWAYS_INLINE __m128i mathri_mask_lt32(uint32_t x, uint32_t y) {
  uint64_t m;
  __asm__("xorl %k0, %k0\n\tcmpl %2, %1\n\tsbbq %0, %0" : "=&r"(m) : "r"(x), "ri"(y) : "cc");
  return _mm_cvtsi64_si128((int64_t)m);
}
static inline MATHRI_ALWAYS_INLINE __m128i mathri_mask_lt64(uint64_t x, uint64_t y) {
  uint64_t m;
  __asm__("xorl %k0, %k0\n\tcmpq %2, %1\n\tsbbq %0, %0" : "=&r"(m) : "r"(x), "re"(y) : "cc");
  return _mm_cvtsi64_si128((int64_t)m);
}
/* The word comparisons and the select on an int, for floats. */
#define MATHRI_SELC_M(T, type) \
  MATHRI_SEL(T, type) { return mathri_blend##T(mathri_mask_lt32((uint32_t)c, 1), b, a); } \
  MATHRI_SELC(T, type, lt32, uint32_t) { return mathri_blend##T(mathri_mask_lt32(x, y), a, b); } \
  MATHRI_SELC(T, type, lt64, uint64_t) { return mathri_blend##T(mathri_mask_lt64(x, y), a, b); } \
  MATHRI_SELC(T, type, eq32, uint32_t) { return mathri_blend##T(mathri_mask_lt32(x ^ y, 1), a, b); } \
  MATHRI_SELC(T, type, eq64, uint64_t) { return mathri_blend##T(mathri_mask_lt64(x ^ y, 1), a, b); }
#else
/* MATHRI_OPAQUE keeps the compiler from seeing the ?: in the mask. */
static inline MATHRI_ALWAYS_INLINE __m128i mathri_mask(int c) {
  uint32_t m = -(uint32_t)(c != 0);
  MATHRI_OPAQUE(m);
  const __m128i w = _mm_cvtsi32_si128((int32_t)m);
  return _mm_unpacklo_epi32(w, w);
}
#define MATHRI_SELC_M(T, type) \
  MATHRI_SEL(T, type) { return mathri_blend##T(mathri_mask(c), a, b); } \
  MATHRI_SELC_W(T, type)
#endif
static inline MATHRI_ALWAYS_INLINE __m128i mathri_maskf(float x, float y) {
  const __m128 k = _mm_cmplt_ss(_mm_set_ss(x), _mm_set_ss(y));
  return _mm_castps_si128(_mm_unpacklo_ps(k, k));
}
static inline MATHRI_ALWAYS_INLINE __m128i mathri_maskd(double x, double y) {
  return _mm_castpd_si128(_mm_cmplt_sd(_mm_set_sd(x), _mm_set_sd(y)));
}
/* The sign of the word x (K: 32 or 64 bits) as a mask for a blend of type T, mathri_signKT: the top
   bit alone, all blendv reads, or, without SSE4.1, every bit. In vector registers, where x often
   comes from. */
static inline MATHRI_ALWAYS_INLINE __m128i mathri_sign32f(uint32_t x) {
  const __m128i w = _mm_cvtsi32_si128((int32_t)x);
#ifdef __SSE4_1__
  return w;
#else
  return _mm_srai_epi32(w, 31);
#endif
}
static inline MATHRI_ALWAYS_INLINE __m128i mathri_sign64d(uint64_t x) {
  const __m128i w = mathri_u64x(x);
#ifdef __SSE4_1__
  return w;
#else
  return _mm_shuffle_epi32(_mm_srai_epi32(w, 31), 0xf5);
#endif
}
static inline MATHRI_ALWAYS_INLINE __m128i mathri_sign32d(uint32_t x) {
  const __m128i w = _mm_cvtsi32_si128((int32_t)x);
#ifdef __SSE4_1__
  return _mm_slli_epi64(w, 32);
#else
  return _mm_shuffle_epi32(_mm_srai_epi32(w, 31), 0xe0);
#endif
}
static inline MATHRI_ALWAYS_INLINE __m128i mathri_sign64f(uint64_t x) {
  return mathri_sign32f((uint32_t)(x >> 32));
}
#define MATHRI_SELX(T, type) \
  MATHRI_SELP(T, type, 32) { return mathri_blend##T(mathri_sign32##T(x), b, a); } \
  MATHRI_SELP(T, type, 64) { return mathri_blend##T(mathri_sign64##T(x), b, a); } \
  MATHRI_SELC(T, type, ltf, float) { return mathri_blend##T(mathri_maskf(x, y), a, b); } \
  MATHRI_SELC(T, type, ltd, double) { return mathri_blend##T(mathri_maskd(x, y), a, b); } \
  MATHRI_SELC_M(T, type)
#endif
MATHRI_SELX(f, float)
MATHRI_SELX(d, double)
#ifdef __x86_64__
#ifdef __AVX__
#define MATHRI_COMIS "vcomis"
#else
#define MATHRI_COMIS "comis"
#endif
/* AT&T operands: cmp y, x sets the flags of x - y; comis x, y those of y against x, "above" when
   x < y and never on a NaN. S is the suffix of a cmov of type T. No operand may be in memory: clang
   takes "rm" as "m", and stores a value it has in a register only to load it again. */
#define MATHRI_SELM(T, type, S) \
  MATHRI_SEL(T, type) { \
    __asm__("testl %1, %1\n\tcmovne" S " %2, %0" : "+r"(b) : "r"(c), "r"(a) : "cc"); \
    return b; \
  } \
  MATHRI_SELM1(T, type, S, ltf, float, MATHRI_COMIS "s %1, %2", "x", "x", "a") \
  MATHRI_SELM1(T, type, S, ltd, double, MATHRI_COMIS "d %1, %2", "x", "x", "a") \
  MATHRI_SELM1(T, type, S, lt32, uint32_t, "cmpl %2, %1", "r", "ri", "b") \
  MATHRI_SELM1(T, type, S, lt64, uint64_t, "cmpq %2, %1", "r", "re", "b") \
  MATHRI_SELM1(T, type, S, eq32, uint32_t, "cmpl %2, %1", "r", "ri", "e") \
  MATHRI_SELM1(T, type, S, eq64, uint64_t, "cmpq %2, %1", "r", "re", "e") \
  MATHRI_SELMP(T, type, S, 32, "testl") \
  MATHRI_SELMP(T, type, S, 64, "testq")
#define MATHRI_SELMP(T, type, S, K, TEST) \
  MATHRI_SELP(T, type, K) { \
    __asm__(TEST " %1, %1\n\tcmovns" S " %2, %0" : "+r"(b) : "r"(x), "r"(a) : "cc"); \
    return b; \
  }
#define MATHRI_SELM1(T, type, S, OPK, ktype, CMP, X, Y, cond) \
  MATHRI_SELC(T, type, OPK, ktype) { \
    __asm__(CMP "\n\tcmov" cond S " %3, %0" : "+r"(b) : X(x), Y(y), "r"(a) : "cc"); \
    return b; \
  }
MATHRI_SELM(32, uint32_t, "l")
MATHRI_SELM(64, uint64_t, "q")
#else
MATHRI_SEL(32, uint32_t) {
  uint32_t m = -(uint32_t)(c != 0);
  MATHRI_OPAQUE(m);
  return b ^ ((a ^ b) & m);
}
MATHRI_SEL(64, uint64_t) {
  uint32_t m = -(uint32_t)(c != 0);
  MATHRI_OPAQUE(m);
  return b ^ ((a ^ b) & ((uint64_t)m << 32 | m));
}
MATHRI_SELC_F(32, uint32_t)
MATHRI_SELC_W(32, uint32_t)
MATHRI_SELC_F(64, uint64_t)
MATHRI_SELC_W(64, uint64_t)
MATHRI_SELP_W(32, uint32_t)
MATHRI_SELP_W(64, uint64_t)
#endif
#else
MATHRI_SEL(f, float) { return c ? a : b; }
MATHRI_SEL(d, double) { return c ? a : b; }
MATHRI_SEL(32, uint32_t) { return c ? a : b; }
MATHRI_SEL(64, uint64_t) { return c ? a : b; }
MATHRI_SELC_F(f, float)
MATHRI_SELC_W(f, float)
MATHRI_SELC_F(d, double)
MATHRI_SELC_W(d, double)
MATHRI_SELC_F(32, uint32_t)
MATHRI_SELC_W(32, uint32_t)
MATHRI_SELC_F(64, uint64_t)
MATHRI_SELC_W(64, uint64_t)
MATHRI_SELP_W(f, float)
MATHRI_SELP_W(d, double)
MATHRI_SELP_W(32, uint32_t)
MATHRI_SELP_W(64, uint64_t)
#endif

/* The larger and the smaller of two numbers, as the selects x < y ? y : x and x < y ? x : y give
   them, on zeros and NaNs too: maxss and minss return their second operand unless the first one is
   the larger, or the smaller. AArch64's fmax and fmin differ there. */
#if MATHRI_SELECT == 1 || MATHRI_SELECT == 2
static inline MATHRI_ALWAYS_INLINE float mathri_maxf(float x, float y) {
  return _mm_cvtss_f32(_mm_max_ss(_mm_set_ss(y), _mm_set_ss(x)));
}
static inline MATHRI_ALWAYS_INLINE float mathri_minf(float x, float y) {
  return _mm_cvtss_f32(_mm_min_ss(_mm_set_ss(x), _mm_set_ss(y)));
}
static inline MATHRI_ALWAYS_INLINE double mathri_maxd(double x, double y) {
  return _mm_cvtsd_f64(_mm_max_sd(_mm_set_sd(y), _mm_set_sd(x)));
}
static inline MATHRI_ALWAYS_INLINE double mathri_mind(double x, double y) {
  return _mm_cvtsd_f64(_mm_min_sd(_mm_set_sd(x), _mm_set_sd(y)));
}
#else
#define mathri_maxf(x, y) mathri_self_ltf(x, y, y, x)
#define mathri_minf(x, y) mathri_self_ltf(x, y, x, y)
#define mathri_maxd(x, y) mathri_seld_ltd(x, y, y, x)
#define mathri_mind(x, y) mathri_seld_ltd(x, y, x, y)
#endif

/* x to the nearest integer, ties to even, whatever the rounding mode (a zero has the sign of x), and the low
   32 bits of that integer, for |x| < 2^31. Without an instruction: x less its integer part is exact. */
#if MATHRI_SELECT == 3 && defined(__ARM_NEON)
static inline MATHRI_ALWAYS_INLINE double mathri_rintd(double x) {
  return vget_lane_f64(vrndn_f64(vdup_n_f64(x)), 0);
}
static inline MATHRI_ALWAYS_INLINE uint32_t mathri_rintw(double x) { return (uint32_t)vcvtnd_s64_f64(x); }
#else
static inline MATHRI_ALWAYS_INLINE double mathri_rintd(double x) {
#if (MATHRI_SELECT == 1 || MATHRI_SELECT == 2) && defined(__SSE4_1__)
  const __m128d v = _mm_set_sd(x);
  return _mm_cvtsd_f64(_mm_round_sd(v, v, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC));
#else
  uint64_t w = mathri_bits64(x), a = w & ~(UINT64_C(1) << 63);
  if (a >= UINT64_C(0x4330000000000000)) return x;
  int64_t i = (int64_t)mathri_double(a);
  const double f = mathri_double(a) - (double)i;
  i += f > 0.5 || (f == 0.5 && (i & 1));
  return mathri_double(mathri_bits64((double)i) | (w ^ a));
#endif
}
/* The integer is exact in the sum, in every mode. */
static inline MATHRI_ALWAYS_INLINE uint32_t mathri_rintw(double x) {
  return (uint32_t)mathri_bits64(mathri_rintd(x) + 0x1.8p52);
}
#endif
/* The word of x to the nearest multiple of 2^29, in the register x is in. */
static inline MATHRI_ALWAYS_INLINE double mathri_snapd(double x) {
#if MATHRI_SELECT == 3 && defined(__ARM_NEON)
  const uint64x1_t v = vadd_u64(vreinterpret_u64_f64(vdup_n_f64(x)), vdup_n_u64(0x10000000));
  return vget_lane_f64(vreinterpret_f64_u64(vand_u64(v, vdup_n_u64(~UINT64_C(0x1fffffff)))), 0);
#elif MATHRI_SELECT == 1 || MATHRI_SELECT == 2
  const __m128i v = _mm_add_epi64(_mm_castpd_si128(_mm_set_sd(x)), _mm_set1_epi64x(0x10000000));
  return _mm_cvtsd_f64(_mm_castsi128_pd(_mm_and_si128(v, _mm_set1_epi64x(~INT64_C(0x1fffffff)))));
#else
  return mathri_double((mathri_bits64(x) + 0x10000000) & ~UINT64_C(0x1fffffff));
#endif
}

/* To nearest (ties to even) whatever the rounding mode, for |x| < 2^(22-s), s a constant; beyond, the result
   is of no use and no program reads it (Mathri/F32/Nearest.lean):
   mathri_nearf(x, s), the nearest multiple of 2^-s, a zero with the sign of x;
   mathri_neari(x, s), that multiple times 2^s, modulo 128.
   mathri_near24(y): the double y with its significand rounded to 24 bits, a tie away from zero, on its
   word, so that the conversion to float after it is exact for a normal result (Mathri/F32/Near24.lean).
   In the register y is in: the way through a general register costs more than the two operations. */
#if MATHRI_SELECT == 3 && defined(__ARM_NEON)
#define mathri_nearf(x, s) (vrndns_f32((x) * (float)(1 << (s))) * (1.0f / (float)(1 << (s))))
#define mathri_neari(x, s) ((uint32_t)vcvtns_s32_f32((x) * (float)(1 << (s))) & 127)
static inline MATHRI_ALWAYS_INLINE double mathri_near24(double y) {
  const uint64x2_t v = vaddq_u64(vreinterpretq_u64_f64(vdupq_n_f64(y)), vdupq_n_u64(UINT64_C(0x10000000)));
  return vgetq_lane_f64(vreinterpretq_f64_u64(vandq_u64(v, vdupq_n_u64(UINT64_C(0xffffffffe0000000)))), 0);
}
#else
#if MATHRI_SELECT == 2
#define mathri_nearf(x, s) _mm_cvtss_f32(_mm_roundscale_ss(_mm_set_ss(x), _mm_set_ss(x), ((s) << 4) | 8))
#elif MATHRI_SELECT == 1 && (defined(__SSE4_1__) || defined(__AVX__))
#define mathri_nearf(x, s) \
  (_mm_cvtss_f32(_mm_round_ss(_mm_set_ss((x) * (float)(1 << (s))), _mm_set_ss((x) * (float)(1 << (s))), 8)) * \
   (1.0f / (float)(1 << (s))))
#else
static inline float mathri_nearf(float x, int s) {
  const float y = mathri_fabsf(x) * (float)(1 << s);
  int32_t n = y < 0x1p22f ? (int32_t)y : 0;
  const float f = y - (float)n;
  n += f > 0.5f || (f == 0.5f && (n & 1));
  return __builtin_copysignf((float)n * (1.0f / (float)(1 << s)), x);
}
#endif
#define mathri_neari(x, s) (mathri_bits(mathri_nearf(x, s) + (float)(3 << (22 - (s)))) & 127)
#if MATHRI_SELECT == 1 || MATHRI_SELECT == 2
static inline MATHRI_ALWAYS_INLINE double mathri_near24(double y) {
  const __m128i v = _mm_add_epi64(_mm_castpd_si128(_mm_set_sd(y)), _mm_set_epi32(0, 0, 0, 0x10000000));
  return _mm_cvtsd_f64(_mm_castsi128_pd(_mm_and_si128(v, _mm_set_epi32(0, 0, -1, (int)0xe0000000))));
}
#else
static inline MATHRI_ALWAYS_INLINE double mathri_near24(double y) {
  return mathri_double((mathri_bits64(y) + UINT64_C(0x10000000)) & UINT64_C(0xffffffffe0000000));
}
#endif
#endif

/* v as it was rounded, for a change of its sign: a compiler that takes round-to-nearest for granted
   computes -(a*b + c) as (-a)*b - c (FNMADD of AArch64), -(a*b) as (-a)*b and -(a/b) as (-a)/b, which
   round to the other side in RD and RU, where the programs without a rounding-mode guard run. A
   constant stays one, for the compiler to use. */
static inline MATHRI_ALWAYS_INLINE float mathri_roundedf(float v) {
#ifdef MATHRI_OPAQUE_FP
  if (!__builtin_constant_p(v)) MATHRI_OPAQUE_FP(v);
#endif
  return v;
}
static inline MATHRI_ALWAYS_INLINE double mathri_roundedd(double v) {
#ifdef MATHRI_OPAQUE_FP
  if (!__builtin_constant_p(v)) MATHRI_OPAQUE_FP(v);
#endif
  return v;
}

/* mathri_selT_evenK(x, a, b): a if the word x of K bits is even, else b.
   mathri_xsgnT_K(v, x): v, negated if the sign bit of the word x is set.
   mathri_negT_OPK(x, y, v): x OP y ? -v : v. */
#if MATHRI_SELECT == 3
#define MATHRI_SELE(T, type, C, SEL, R, K, W) \
  static inline MATHRI_ALWAYS_INLINE type mathri_sel##T##_even##K(uint##K##_t x, type a, type b) { \
    type r; \
    __asm__("tst %" W "1, #1\n\t" SEL " %" R "0, %" R "2, %" R "3, eq" \
            : "=" C(r) : "r"(x), C(a), C(b) : "cc"); \
    return r; \
  }
#define MATHRI_SELE2(T, type, C, SEL, R) \
  MATHRI_SELE(T, type, C, SEL, R, 32, "w") MATHRI_SELE(T, type, C, SEL, R, 64, "x")
MATHRI_SELE2(f, float, "w", "fcsel", "s")
MATHRI_SELE2(d, double, "w", "fcsel", "d")
MATHRI_SELE2(32, uint32_t, "r", "csel", "w")
MATHRI_SELE2(64, uint64_t, "r", "csel", "x")
#else
/* Bit 0 becomes the sign, by one shift. */
#define mathri_self_even32(x, a, b) mathri_self_pos32((uint32_t)(x) << 31, a, b)
#define mathri_seld_even32(x, a, b) mathri_seld_pos32((uint32_t)(x) << 31, a, b)
#define mathri_sel32_even32(x, a, b) mathri_sel32_pos32((uint32_t)(x) << 31, a, b)
#define mathri_sel64_even32(x, a, b) mathri_sel64_pos32((uint32_t)(x) << 31, a, b)
#define mathri_self_even64(x, a, b) mathri_self_pos32((uint32_t)(x) << 31, a, b)
#define mathri_seld_even64(x, a, b) mathri_seld_pos64((uint64_t)(x) << 63, a, b)
#define mathri_sel32_even64(x, a, b) mathri_sel32_pos32((uint32_t)(x) << 31, a, b)
#define mathri_sel64_even64(x, a, b) mathri_sel64_pos32((uint32_t)(x) << 31, a, b)
#endif
#if MATHRI_SELECT == 1 || MATHRI_SELECT == 2
/* v with its sign flipped where the mask k has the sign bit. */
static inline MATHRI_ALWAYS_INLINE float mathri_flipf(float v, __m128i k) {
  const __m128 m = _mm_and_ps(_mm_castsi128_ps(k), _mm_set1_ps(-0.0f));
  return _mm_cvtss_f32(_mm_xor_ps(_mm_set_ss(mathri_roundedf(v)), m));
}
static inline MATHRI_ALWAYS_INLINE double mathri_flipd(double v, __m128i k) {
  const __m128d m = _mm_and_pd(_mm_castsi128_pd(k), _mm_set1_pd(-0.0));
  return _mm_cvtsd_f64(_mm_xor_pd(_mm_set_sd(mathri_roundedd(v)), m));
}
#define mathri_xsgnf_32(v, x) mathri_flipf(v, _mm_cvtsi32_si128((int32_t)(x)))
#define mathri_xsgnf_64(v, x) mathri_flipf(v, _mm_cvtsi32_si128((int32_t)(uint32_t)((x) >> 32)))
#define mathri_xsgnd_32(v, x) mathri_flipd(v, _mm_slli_epi64(_mm_cvtsi32_si128((int32_t)(x)), 32))
#define mathri_xsgnd_64(v, x) mathri_flipd(v, mathri_u64x(x))
#else
static inline MATHRI_ALWAYS_INLINE float mathri_xsgnf_32(float v, uint32_t x) { return mathri_self_pos32(x, v, -mathri_roundedf(v)); }
static inline MATHRI_ALWAYS_INLINE float mathri_xsgnf_64(float v, uint64_t x) { return mathri_self_pos64(x, v, -mathri_roundedf(v)); }
static inline MATHRI_ALWAYS_INLINE double mathri_xsgnd_32(double v, uint32_t x) { return mathri_seld_pos32(x, v, -mathri_roundedd(v)); }
static inline MATHRI_ALWAYS_INLINE double mathri_xsgnd_64(double v, uint64_t x) { return mathri_seld_pos64(x, v, -mathri_roundedd(v)); }
#endif
/* mathri_flipsignT(v, x): mathri_xsgnT_K for a word x of v's width. On other targets it is written
   with words, where the program takes the sign of a word rather than chooses on it.
   mathri_xorf(v, x): the word of v, xor x, as a float. */
#if MATHRI_SELECT == 1 || MATHRI_SELECT == 2
#define mathri_flipsignf(v, x) mathri_xsgnf_32(v, x)
#define mathri_flipsignd(v, x) mathri_xsgnd_64(v, x)
static inline MATHRI_ALWAYS_INLINE float mathri_xorf(float v, uint32_t x) {
  return _mm_cvtss_f32(_mm_xor_ps(_mm_set_ss(mathri_roundedf(v)), _mm_castsi128_ps(_mm_cvtsi32_si128((int32_t)x))));
}
#elif MATHRI_SELECT == 3 && defined(__ARM_NEON)
/* In the vector registers: with words, v goes to a general register and back (10 cycles on the Apple
   M4), as the compiler does not turn the xor of a value behind mathri_rounded into a vector one. A
   constant v stays in words, where the compiler knows the bits of the result but the sign. */
static inline MATHRI_ALWAYS_INLINE float mathri_xorf(float v, uint32_t x) {
  const uint32x2_t a = vreinterpret_u32_f32(vset_lane_f32(mathri_roundedf(v), vdup_n_f32(0), 0));
  return vget_lane_f32(vreinterpret_f32_u32(veor_u32(a, vset_lane_u32(x, vdup_n_u32(0), 0))), 0);
}
static inline MATHRI_ALWAYS_INLINE float mathri_flipsignf(float v, uint32_t x) {
  if (__builtin_constant_p(v)) return mathri_float(mathri_bits(v) ^ (x & 0x80000000));
  const uint32x2_t a = vreinterpret_u32_f32(vset_lane_f32(mathri_roundedf(v), vdup_n_f32(0), 0));
  const uint32x2_t s = vand_u32(vset_lane_u32(x, vdup_n_u32(0), 0), vdup_n_u32(0x80000000));
  return vget_lane_f32(vreinterpret_f32_u32(veor_u32(a, s)), 0);
}
static inline MATHRI_ALWAYS_INLINE double mathri_flipsignd(double v, uint64_t x) {
  if (__builtin_constant_p(v)) return mathri_double(mathri_bits64(v) ^ (x & UINT64_C(0x8000000000000000)));
  const uint64x1_t s = vand_u64(vdup_n_u64(x), vdup_n_u64(UINT64_C(0x8000000000000000)));
  return vget_lane_f64(vreinterpret_f64_u64(veor_u64(vreinterpret_u64_f64(vdup_n_f64(mathri_roundedd(v))), s)), 0);
}
#else
#define mathri_xorf(v, x) mathri_float(mathri_bits(mathri_roundedf(v)) ^ (x))
#define mathri_flipsignf(v, x) mathri_float(mathri_bits(mathri_roundedf(v)) ^ ((x) & 0x80000000))
#define mathri_flipsignd(v, x) mathri_double(mathri_bits64(mathri_roundedd(v)) ^ ((x) & UINT64_C(0x8000000000000000)))
#endif
#if MATHRI_SELECT == 1 && defined(__x86_64__)
#define mathri_negf_ltf(x, y, v) mathri_flipf(v, mathri_maskf(x, y))
#define mathri_negf_ltd(x, y, v) mathri_flipf(v, mathri_maskd(x, y))
#define mathri_negf_lt32(x, y, v) mathri_flipf(v, mathri_mask_lt32(x, y))
#define mathri_negf_lt64(x, y, v) mathri_flipf(v, mathri_mask_lt64(x, y))
#define mathri_negf_eq32(x, y, v) mathri_flipf(v, mathri_mask_lt32((x) ^ (y), 1))
#define mathri_negf_eq64(x, y, v) mathri_flipf(v, mathri_mask_lt64((x) ^ (y), 1))
#define mathri_negd_ltf(x, y, v) mathri_flipd(v, mathri_maskf(x, y))
#define mathri_negd_ltd(x, y, v) mathri_flipd(v, mathri_maskd(x, y))
#define mathri_negd_lt32(x, y, v) mathri_flipd(v, mathri_mask_lt32(x, y))
#define mathri_negd_lt64(x, y, v) mathri_flipd(v, mathri_mask_lt64(x, y))
#define mathri_negd_eq32(x, y, v) mathri_flipd(v, mathri_mask_lt32((x) ^ (y), 1))
#define mathri_negd_eq64(x, y, v) mathri_flipd(v, mathri_mask_lt64((x) ^ (y), 1))
#else
#define mathri_negf_ltf(x, y, v) mathri_self_ltf(x, y, -mathri_roundedf(v), v)
#define mathri_negf_ltd(x, y, v) mathri_self_ltd(x, y, -mathri_roundedf(v), v)
#define mathri_negf_lt32(x, y, v) mathri_self_lt32(x, y, -mathri_roundedf(v), v)
#define mathri_negf_lt64(x, y, v) mathri_self_lt64(x, y, -mathri_roundedf(v), v)
#define mathri_negf_eq32(x, y, v) mathri_self_eq32(x, y, -mathri_roundedf(v), v)
#define mathri_negf_eq64(x, y, v) mathri_self_eq64(x, y, -mathri_roundedf(v), v)
#define mathri_negd_ltf(x, y, v) mathri_seld_ltf(x, y, -mathri_roundedd(v), v)
#define mathri_negd_ltd(x, y, v) mathri_seld_ltd(x, y, -mathri_roundedd(v), v)
#define mathri_negd_lt32(x, y, v) mathri_seld_lt32(x, y, -mathri_roundedd(v), v)
#define mathri_negd_lt64(x, y, v) mathri_seld_lt64(x, y, -mathri_roundedd(v), v)
#define mathri_negd_eq32(x, y, v) mathri_seld_eq32(x, y, -mathri_roundedd(v), v)
#define mathri_negd_eq64(x, y, v) mathri_seld_eq64(x, y, -mathri_roundedd(v), v)
#endif

static inline int64_t mathri_i64(uint64_t u) {
  union { uint64_t u; int64_t i; } v;
  v.u = u;
  return v.i;
}

/* Conversions: f2d and d2f between the formats, i2f and i2d of a word's two's complement value. */
#if defined(__SSE2__)
MATHRI_X86_CVT(mathri_f2d, double, float, "x", MATHRI_X86_F2F("cvtss2sd"))
MATHRI_X86_CVT(mathri_d2f, float, double, "x", MATHRI_X86_F2F("cvtsd2ss"))
#else
static inline MATHRI_ALWAYS_INLINE double mathri_f2d(float a) { return (double)a; }
static inline MATHRI_ALWAYS_INLINE float mathri_d2f(double a) { return (float)a; }
#endif
#if defined(__x86_64__)
MATHRI_X86_CVT(mathri_i2f, float, uint64_t, "r", MATHRI_X86_I2F("cvtsi2ssq"))
MATHRI_X86_CVT(mathri_i2d, double, uint64_t, "r", MATHRI_X86_I2F("cvtsi2sdq"))
#else
static inline MATHRI_ALWAYS_INLINE float mathri_i2f(uint64_t a) { return (float)mathri_i64(a); }
static inline MATHRI_ALWAYS_INLINE double mathri_i2d(uint64_t a) { return (double)mathri_i64(a); }
#endif

/* Conditions as words: 1 or 0, all ones or 0; mathri_nbitK and mathri_nmask32 of the condition's
   negation, mathri_not. */
#define mathri_bit32(c) ((uint32_t)(c))
#define mathri_bit64(c) ((uint64_t)(c))
#define mathri_nbit32(c) ((uint32_t)!(c))
#define mathri_nbit64(c) ((uint64_t)!(c))
#define mathri_mask32(c) (0 - (uint32_t)(c))
#define mathri_nmask32(c) ((uint32_t)(c) - 1)
#define mathri_not(c) (!(c))
/* The double of a word with its sign flipped or cleared, and the word of a double without its sign,
   the sign changed in the register of the double. */
#define mathri_ndouble(u) (-mathri_double(u))
#define mathri_adouble(u) mathri_fabs(mathri_double(u))
#if defined(__x86_64__) && defined(__BMI2__)
/* The mask of 63 bits would be a move of a byte and bzhi, which waits for the register's old value
   (mathri_low64): btr clears the one bit, without a constant. */
static inline MATHRI_ALWAYS_INLINE uint64_t mathri_abits64(double v) {
  uint64_t u = mathri_bits64(v);
  __asm__("btrq $63, %0" : "+r"(u) : : "cc");
  return u;
}
#else
#define mathri_abits64(v) mathri_bits64(mathri_fabs(v))
#endif

/* The identity, opaque to the optimizer (IR `opq64`): keeps the compiler from packing independent
   scalar lines into vectors (SLP), whose lane moves cost latency. */
static inline MATHRI_ALWAYS_INLINE double mathri_opq64(double a) {
#ifdef MATHRI_OPAQUE_FP
  MATHRI_OPAQUE_FP(a);
#endif
  return a;
}

/* x rounded to an integer, ties to even, in every rounding mode (Mathri/F64/RoundInt.lean): by the
   instruction that names its rounding, else on the word of x. */
static inline MATHRI_ALWAYS_INLINE double mathri_rne64(double x) {
#if defined(__aarch64__) && !defined(__SOFTFP__)
  double r;
  __asm__("frintn %d0, %d1" : "=w"(r) : "w"(x));
  return r;
#elif defined(__SSE4_1__)
  const __m128d v = _mm_set_sd(x);
  return _mm_cvtsd_f64(_mm_round_sd(v, v, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC));
#else
  const uint64_t u = mathri_bits64(x), s = u & UINT64_C(0x8000000000000000);
  const unsigned e = (unsigned)(u >> 52) & 2047;
  if (e >= 1075) return x;
  if (e < 1022) return mathri_double(s);
  const unsigned k = 1075 - e;
  const uint64_t m = (u & UINT64_C(0xfffffffffffff)) | UINT64_C(0x10000000000000);
  const uint64_t h = UINT64_C(1) << (k - 1), r = m & (2 * h - 1);
  const uint64_t n = (m >> k) + (r > h || (r == h && ((m >> k) & 1)));
  return mathri_double(mathri_bits64((double)n) | s);
#endif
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

/* Whether the dynamic rounding mode is round-to-nearest-even (IR `isRn`): the guard's test, a read of
   FPCR (nearly free on the Apple M4) or one addition on x86. Without the guard (-DMATHRI_RM_GUARD=0)
   the caller stays in round-to-nearest, and the test is 1. */
#if MATHRI_RM_GUARD
#define mathri_is_rn() (!MATHRI_RM_NOT_RN())
#else
#define mathri_is_rn() 1
#endif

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
  return mathri_low64(u, 63) > UINT64_C(0x7ff0000000000000);
}
static inline MATHRI_UNUSED int mathri_rm_dir_fin_double(double a) {
  uint64_t u;
  mathri_memcpy(&u, &a, 8);
  return mathri_low64(u, 63) < UINT64_C(0x7ff0000000000000);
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
