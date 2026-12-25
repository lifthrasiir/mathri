/-
`mathri_atan2_p0` with FMA in scalar code (docs/atan2.md): the first stage of `mathri_atan2_cr`
without its rounding test (`Mathri.Atan2.z2P0Fn`), and the program of `Mathri.Atan2.F64.P0.XInst`,
called as a cold function, outside its range. Faithful with no axiom.
-/
module

public import Mathri.Atan2.F64.CR.ZEnd
public import Mathri.Atan2.F64.CR.ZInst
public import Mathri.Atan2.F64.P0.XInst
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atan2.F64.P0.Z

open Mathri.IR Mathri.F64 Mathri.Atan2

/-- `mathri_atan2_p0`. -/
def atan2_p0 : CertifiedAtan2 where
  fn := z2P0Fn CR.ZInst.W (atan2ZKIR Mathri.Atan.F64.CR.FastData.W) XInst.atan2_p0.fn "atan2_p0_slow"
    "mathri_atan2_p0"
  p := 0
  theorem_ := "Mathri.Atan2.F64.P0.Z.atan2_p0"
  sound := by
    have h := z2P0Fn_spec CR.ZInst.inst (atan2ZKIR_ok _) CR.ZInst.ker XInst.atan2_p0.fn "atan2_p0_slow"
      "mathri_atan2_p0"
    obtain ⟨s1, s2⟩ := XInst.atan2_p0.sound
    refine ⟨fun y x hy hx hy0 hx0 => ?_, A2Ends.congr (fun x hx => by
      have := sp64_nan_not_fin hx; exact Bool.eq_false_iff.2 this) (fun y x k => ?_) s2⟩
    · rcases h y x with h | ⟨-, -, -, -, h1, h2⟩
      · rw [h]; exact s1 y x hy hx hy0 hx0
      · rw [one_mul] at h2; rw [zpow_zero, one_mul]; exact ⟨h1, h2⟩
    · rcases h y x with h | ⟨fy, fx, y0, x0, -⟩
      · exact h
      · exact absurd k (not_or.2 ⟨by rw [fy]; decide, not_or.2 ⟨by rw [fx]; decide, not_or.2 ⟨y0, x0⟩⟩⟩)

end Mathri.Atan2.F64.P0.Z
