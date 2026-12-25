/-
The `cexpm1f` and `cexpm1` families (`Mathri.Complex.CFamily`): `e^z - 1`, in ulps of the modulus.
-/
module

public import Mathri.Complex.Expm1.Spec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Mathri.Complex.Expm1

open Mathri.IR

def cexpm1f : CFamily Fn2I where
  name := "cexpm1f"
  promise f p := Cm1Spec32 Complex.exp 1 f.run (2 ^ p)
  weaken h hmn := h.mono (zpow_le_zpow_right₀ (by norm_num) hmn)
  doc := "for every finite z, each part of mathri_cexpm1f_pnN(z) is within 2^N ulp of the modulus
   |e^z - 1| from the part of e^z - 1, or the infinity of its sign where a value that near is beyond
   the largest finite one. The special values are those of cexp (ISO C23, G.6.3.1) minus 1,
   and +-0 +- i0 for itself."

def cexpm1 : CFamily Fn2DI where
  name := "cexpm1"
  promise f p := Cm1Spec64 Complex.exp 1 f.run (2 ^ p)
  weaken h hmn := h.mono (zpow_le_zpow_right₀ (by norm_num) hmn)
  doc := "for every finite z, each part of mathri_cexpm1_pnN(z) is within 2^N ulp of the modulus
   |e^z - 1| from the part of e^z - 1, or the infinity of its sign where a value that near is beyond
   the largest finite one; on the real axis the real part is correctly rounded.
   The special values are those of cexp (ISO C23, G.6.3.1) minus 1, and +-0 +- i0 for itself."

end Mathri.Complex.Expm1
