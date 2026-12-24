/-
`mathri_acospif_cr` (docs/acospif.md, "Rows"): in round-to-nearest one polynomial for each cell of
`2^-6 ≤ |x| < 1` and one square root (`Mathri.Atan.ArcRow.ir`), and the program of
`Mathri.Atanpi.F32.CR.AcosGen` elsewhere and in the other rounding modes, called as
a cold function. Correctly rounded in every rounding mode under `Mathri.TMD.acospif_cell` (`spec`).
-/
module

public import Mathri.Atanpi.F32.CR.ArcRow.Rows
public import Mathri.Atanpi.F32.CR.AcosGen

@[expose] public section

namespace Mathri.Atanpi.F32.CR.ArcRow.AcosGen

open Mathri.IR Mathri.Atanpi Mathri.Atan.ArcRow FloatLib.Floats

/-- `mathri_acospif_cr`. -/
def fn : Fn1 :=
  Fn1.fastRn "mathri_acospif_cr" "acospif_cr_slow"
    (ir Data.T (some φ.H) (CR.AcosGen.fn.cold "acospif_cr_slow" (v# 1))) CR.AcosGen.fn

theorem fn_run (x : Binary32) : fn.run x = model Data.T (some φ.H) CR.AcosGen.fn.run x := by
  unfold fn
  rw [Fn1.fastRn_run]
  exact ir_eval (by decide +kernel) _ _ _ (fun _ _ => rfl) x

private theorem fast {x : Binary32} (h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.IsRound .nearest (acospiR (F32.val x)) (model Data.T (some φ.H) CR.AcosGen.fn.run x) := by
  have F := fast_range h
  unfold acospiR
  have := acos_isRound φ_ok (by positivity) (by decide) rows CR.AcosGen.fn.run F.1 h.1 h.2 near_acos ?_
  · rwa [one_div_mul_eq_div] at this
  · have := Mathri.TMD.acospif_cell x F.1 (le_trans (by norm_num) F.2.2.1) F.2.2.2
    unfold Mathri.TMD.acospifCellB at this
    unfold AxCell
    simp only [one_div_mul_eq_div] at this ⊢
    exact this

/-- **`mathri_acospif_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.acospif_cell`. -/
theorem spec (m : Mode) : AcospiSpec32RM m (fn.runM m) := by
  by_cases hm : m = .nearest
  · subst hm
    have e : fn.runM .nearest = model Data.T (some φ.H) CR.AcosGen.fn.run :=
      funext fun x => (fn.runM_nearest x).trans (fn_run x)
    have hs := CR.AcosGen.spec .nearest
    rw [show CR.AcosGen.fn.runM .nearest = CR.AcosGen.fn.run from funext CR.AcosGen.fn.runM_nearest] at hs
    rw [e]
    refine ⟨fun x hx h1 => ?_, fun x hx => by
      rw [model_slow _ _ _ (fun h => hx (by obtain ⟨a, -, -, b⟩ := fast_range h; exact ⟨a, b.le⟩))]; exact hs.2 x hx⟩
    by_cases h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
    · exact fast h
    · rw [model_slow _ _ _ h]; exact hs.1 x hx h1
  · rw [show fn.runM m = CR.AcosGen.fn.runM m from funext (Fn1.fastRn_runM _ _ hm _ _)]
    exact CR.AcosGen.spec m

/-- `mathri_acospif_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedAcospifCR where
  fn := fn
  theorem_ := "Mathri.Atanpi.F32.CR.ArcRow.AcosGen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸
    acospiSpec32CR_of_RM (spec .nearest)

end Mathri.Atanpi.F32.CR.ArcRow.AcosGen
