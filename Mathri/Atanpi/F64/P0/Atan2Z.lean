/-
`mathri_atan2pi_p0` with FMA in scalar code (docs/atan2pi.md): the first stage of
`mathri_atan2pi_cr` without its rounding test (`Mathri.Atan2.z2P0Fn`), and the program of
`Mathri.Atanpi.F64.P0.Atan2Gen`, called as a cold function, outside its range. Faithful with no axiom.
-/
module

public import Mathri.Atan2.F64.CR.ZEnd
public import Mathri.Atanpi.F64.CR.Atan2ZGen
public import Mathri.Atanpi.F64.P0.Atan2Gen
public import Mathri.Atanpi.F64.Atan2Far
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atanpi.F64.P0.Atan2Z

open Mathri.IR Mathri.F64 Mathri.Atan2 Mathri.Atanpi

/-- The far quotients: those of the former program. -/
def rest : Exp Flat .f64 := farIR wHalf64 wOne64 (a2pTinyIR true) Atan2Gen.p0.fn.body "atan2pi_p0_rest"

private theorem rest_ok (y x : FloatLib.Floats.Binary64) : rest.eval (flatEnv y x) = Atan2Gen.p0.fn.run y x := 
  farIR_atan2pi (a2pTinyIR_ok true) (a2pTailIR_ok _ true _) _ _ y x

/-- `mathri_atan2pi_p0`. -/
def p0 : CertifiedAtan2pi where
  fn := z2P0Fn CR.Atan2ZGen.W (atan2piZKIR CR.Atan2ZGen.cW) Atan2Gen.p0.fn rest
    "atan2pi_p0_slow" "mathri_atan2pi_p0"
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.Atan2Z.p0"
  sound := by
    have h := z2P0Fn_spec CR.Atan2ZGen.inst (atan2piZKIR_ok _) (CR.Atan2ZGen.ker true) Atan2Gen.p0.fn
      rest_ok "atan2pi_p0_slow" "mathri_atan2pi_p0"
    obtain ⟨s1, s2⟩ := Atan2Gen.p0.sound
    refine ⟨fun y x hy hx hy0 hx0 => ?_, A2Ends.congr (fun x hx => by
      have := sp64_nan_not_fin hx; exact Bool.eq_false_iff.2 this) (fun y x k => ?_) s2⟩
    · rcases h y x with h | ⟨-, -, -, -, h1, h2⟩
      · rw [h]; exact s1 y x hy hx hy0 hx0
      · rw [one_div_mul_eq_div] at h2; rw [zpow_zero, one_mul]; exact ⟨h1, h2⟩
    · rcases h y x with h | ⟨fy, fx, y0, x0, -⟩
      · exact h
      · exact absurd k (not_or.2 ⟨by rw [fy]; decide, not_or.2 ⟨by rw [fx]; decide, not_or.2 ⟨y0, x0⟩⟩⟩)

end Mathri.Atanpi.F64.P0.Atan2Z
