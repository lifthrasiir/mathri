/-
The tiny branch of the binary64 `atan2pi_p0`: `Mathri.Atanpi.a2pFixIR` rounded to nearest, whether
the last bits decide it or not.
-/
module

public import Mathri.Atanpi.F64.Atan2TinyFix

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan2 (Tiny64Ctx Tiny64OK)

/-- The model of the tiny branch on `a`, `b`. -/
def a2pTiny (fm : Bool) (a b : Binary64) : Binary64 := (a2pFix fm 1086#64 a b).rn

/-- The tiny branch, in a context `[word(b), word(a), b, a, …]`. -/
def a2pTinyIR (fm : Bool) {Γ : List Ty} : Exp (Tiny64Ctx Γ) .f64 := a2pFixIR fm 1086#64 a2pTinyRnIR

theorem a2pTinyIR_ok (fm : Bool) :
    Tiny64OK (fun w => ExecFloat.Binary.ofNatBits w) (a2pTinyIR fm) (a2pTiny fm) := by
  intro Γ' a b ρ
  obtain ⟨f, s, p, B, A, w1, a1, sub, h⟩ := a2pFixIR_eval fm 1086#64 a2pTinyRnIR a b ρ
  exact h.trans (a2pTinyRnIR_eval _ _ _ _ _ _ _ _ _ _ _ _ _)

end Mathri.Atanpi
