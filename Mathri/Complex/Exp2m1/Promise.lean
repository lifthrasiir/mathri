/-
The `cexp2m1f` and `cexp2m1` families (`Mathri.Complex.CFamily`): `2^z - 1`, in ulps of the modulus.
-/
module

public import Mathri.Complex.Expm1.Spec
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section

namespace Mathri.Complex.Exp2m1

open Mathri.IR Mathri.Complex.Expm1

def cexp2m1f : CFamily Fn2I where
  name := "cexp2m1f"
  promise f p := Cm1Spec32 (fun z => (2 : ℂ) ^ z) (Real.log 2) f.run (2 ^ p)
  weaken h hmn := h.mono (zpow_le_zpow_right₀ (by norm_num) hmn)
  doc := "for every finite z, each part of mathri_cexp2m1f_pnN(z) is within 2^N ulp of the modulus
   |2^z - 1| from the part of 2^z - 1, or the infinity of its sign where a value that near is beyond
   the largest finite one. The special values are those of cexp (ISO C23, G.6.3.1) at z log 2 minus 1,
   and +-0 +- i0 for itself."

def cexp2m1 : CFamily Fn2DI where
  name := "cexp2m1"
  promise f p := Cm1Spec64 (fun z => (2 : ℂ) ^ z) (Real.log 2) f.run (2 ^ p)
  weaken h hmn := h.mono (zpow_le_zpow_right₀ (by norm_num) hmn)
  doc := "for every finite z, each part of mathri_cexp2m1_pnN(z) is within 2^N ulp of the modulus
   |2^z - 1| from the part of 2^z - 1, or the infinity of its sign where a value that near is beyond
   the largest finite one; on the real axis the real part is correctly rounded.
   The special values are those of cexp (ISO C23, G.6.3.1) at z log 2 minus 1, and +-0 +- i0 for itself."

end Mathri.Complex.Exp2m1
