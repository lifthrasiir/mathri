/* What the files of complex/ include: the parts of a complex value, and the macros that define the
   public names (MATHRI_CDEF…) as calls of a program on the parts. Not generated. */
#ifndef MATHRI_COMPLEX_INTERNAL_H
#define MATHRI_COMPLEX_INTERNAL_H

#include "internal.h"
#include "mathri_complex.h"

struct mathri_c32 { float re, im; };
struct mathri_c64 { double re, im; };

/* A complex type has the layout of an array of its two parts (C99 6.2.5). x + y * I would lose signed
   zeros and infinities, and CMPLX is not in C99. */
typedef union { float _Complex z; struct mathri_c32 p; } mathri_u32c;
typedef union { double _Complex z; struct mathri_c64 p; } mathri_u64c;

#define MATHRI_CDEF_(b, T, a, f, g, args, params, ...) \
  T _Complex mathri_##f##_##a params { __VA_ARGS__ mathri_u##b##c r; r.p = g args; return r.z; }
#define MATHRI_CDEF32(a, f, g) MATHRI_CDEF_(32, float, a, f, g, (u.p.re, u.p.im), \
  (float _Complex z), mathri_u32c u; u.z = z;)
#define MATHRI_CDEF64(a, f, g) MATHRI_CDEF_(64, double, a, f, g, (u.p.re, u.p.im), \
  (double _Complex z), mathri_u64c u; u.z = z;)
#define MATHRI_CDEF32_2(a, f, g) MATHRI_CDEF_(32, float, a, f, g, (u.p.re, u.p.im, v.p.re, v.p.im), \
  (float _Complex z, float _Complex w), mathri_u32c u; mathri_u32c v; u.z = z; v.z = w;)
#define MATHRI_CDEF64_2(a, f, g) MATHRI_CDEF_(64, double, a, f, g, (u.p.re, u.p.im, v.p.re, v.p.im), \
  (double _Complex z, double _Complex w), mathri_u64c u; mathri_u64c v; u.z = z; v.z = w;)
#define MATHRI_CDEF32_n(a, f, g) MATHRI_CDEF_(32, float, a, f, g, (u.p.re, u.p.im, n), \
  (float _Complex z, int64_t n), mathri_u32c u; u.z = z;)
#define MATHRI_CDEF64_n(a, f, g) MATHRI_CDEF_(64, double, a, f, g, (u.p.re, u.p.im, n), \
  (double _Complex z, int64_t n), mathri_u64c u; u.z = z;)

#endif
