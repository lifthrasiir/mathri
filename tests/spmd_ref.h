/* The SPMD versions of a function whose scalar code runs another program (Mathri.Registry.Rung.spmd),
 * as a function of their own: with -include tests/spmd_ref.h -DFN=mathri_spmd_ref -DSPMD_OF=NAME,
 * the tests that take a scalar function FN and its versions FN_xL test the program of NAME_xL.
 * mathri_spmd_ref is the first lane of the narrowest version (x2 in binary64, with
 * -DSPMD_F64, else x4), and mathri_spmd_ref_xL is NAME_xL. -DSPMD_ARGS2: two arguments.
 */
#ifndef MATHRI_TEST_SPMD_REF_H
#define MATHRI_TEST_SPMD_REF_H
#include "mathri.h"

#define SPMD_CAT_(a, b) a##b
#define SPMD_CAT(a, b) SPMD_CAT_(a, b)
#define mathri_spmd_ref_x2 SPMD_CAT(SPMD_OF, _x2)
#define mathri_spmd_ref_x4 SPMD_CAT(SPMD_OF, _x4)
#define mathri_spmd_ref_x8 SPMD_CAT(SPMD_OF, _x8)
#define mathri_spmd_ref_x16 SPMD_CAT(SPMD_OF, _x16)
#ifdef SPMD_F64
#define SPMD_T double
#define SPMD_V(a) ((mathri_f64x2){a, a})
#define SPMD_FN mathri_spmd_ref_x2
#else
#define SPMD_T float
#define SPMD_V(a) ((mathri_f32x4){a, a, a, a})
#define SPMD_FN mathri_spmd_ref_x4
#endif

#ifdef SPMD_ARGS2
static inline SPMD_T mathri_spmd_ref(SPMD_T x, SPMD_T y) { return SPMD_FN(SPMD_V(x), SPMD_V(y))[0]; }
#else
static inline SPMD_T mathri_spmd_ref(SPMD_T x) { return SPMD_FN(SPMD_V(x))[0]; }
#endif
#endif
