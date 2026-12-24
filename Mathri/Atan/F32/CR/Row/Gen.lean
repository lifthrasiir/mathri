/-
`mathri_atanf_cr` (docs/atanf.md, "Rows"): in round-to-nearest one polynomial for each cell of
`2^-5 ≤ |x| < 4` (`Mathri.Atan.Row.ir`), and the CellPoly program (`Mathri.Atan.F32.CR.CellPoly.Gen`)
elsewhere and in the other rounding modes, called as a cold function. Correctly rounded in every
rounding mode under `Mathri.TMD.atanf_cell` (`spec`).
-/
module

public import Mathri.Atan.F32.CR.Row.Rows
public import Mathri.Atan.F32.CR.CellPoly.Gen
import Mathri.F32.Dual
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Atan.F32.CR.Row.Gen

open Mathri.IR Mathri.Atan Mathri.Atan.Row FloatLib.Floats

/-- `mathri_atanf_cr`. -/
def fn : Fn1 :=
  Fn1.fastRn "mathri_atanf_cr" "atanf_cr_slow"
    (ir Data.T (CellPoly.Gen.fn.cold "atanf_cr_slow" (v# 1))) CellPoly.Gen.fn

theorem fn_run (x : Binary32) : fn.run x = model Data.T CellPoly.Gen.fn.run x := by
  unfold fn
  rw [Fn1.fastRn_run]
  exact ir_eval (by decide +kernel) _ _ (fun _ _ => rfl) x

private theorem fast {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x3d000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40800000) :
    F32.IsRound .nearest (Real.arctan (F32.val x)) (model Data.T CellPoly.Gen.fn.run x) := by
  have h := model_isRound (T := Data.T) (κ := 1) one_pos CellPoly.Gen.fn.run hx (fun w hw => by
    rw [hw] at hw0 hw1
    refine inCell_of_near rows (by norm_num) (by norm_num) (by norm_num) le_rfl near hw0 hw1 ?_
    obtain ⟨f, v, b⟩ := abs32_word hw0 hw1
    have h2 : 1 / 2 ^ 12 ≤ F32.val (ExecFloat.Binary.ofNatBits w : Binary32) := by
      rw [v]; exact le_trans (by norm_num) (abs32_ge hw0)
    have := Mathri.TMD.atanf_cell _ f h2
    rw [b] at this
    unfold Mathri.TMD.atanfCellB at this
    rw [v] at this
    simp only [one_mul]
    exact this) hw0 hw1
  rwa [one_mul] at h

/-- **`mathri_atanf_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.atanf_cell`. -/
theorem spec (m : Mode) : AtanSpec32RM m (fn.runM m) := by
  by_cases hm : m = .nearest
  · subst hm
    have e : fn.runM .nearest = model Data.T CellPoly.Gen.fn.run :=
      funext fun x => (fn.runM_nearest x).trans (fn_run x)
    have e' : CellPoly.Gen.fn.runM .nearest = CellPoly.Gen.fn.run :=
      funext CellPoly.Gen.fn.runM_nearest
    obtain ⟨s1, s2, s3, s4, s5⟩ := CellPoly.Gen.spec .nearest
    rw [e'] at s1 s2 s3 s4 s5
    rw [e]
    refine ⟨fun x hx h0 => ?_, fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_⟩
    · by_cases h : 0x3d000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40800000
      · exact fast hx h.1 h.2
      · rw [model_slow _ _ h]; exact s1 x hx h0
    · rw [model_slow _ _ (by have := F32.word_zero hx h0; omega)]; exact s2 x hx h0
    · have hn := F32.nan_ax hx
      rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
      rw [model_slow _ _ (by omega)]; exact s3 x hx
    · rw [model_slow _ _ (by decide)]; exact s4
    · rw [model_slow _ _ (by decide)]; exact s5
  · rw [show fn.runM m = CellPoly.Gen.fn.runM m from funext (Fn1.fastRn_runM _ _ hm _ _)]
    exact CellPoly.Gen.spec m

/-- `mathri_atanf_cr` in round-to-nearest, as the family promises (`Mathri.Atan.atanf`). -/
def cr : CertifiedAtanfCR where
  fn := fn
  theorem_ := "Mathri.Atan.F32.CR.Row.Gen.cr"
  sound := by
    have e : fn.runM .nearest = fn.run := funext fn.runM_nearest
    refine atanSpec32CR_of_RM (e ▸ spec .nearest) ?_ ?_
    · rw [fn_run, model_slow _ _ (by decide)]; exact CellPoly.Gen.cr.sound.2.2.1
    · rw [fn_run, model_slow _ _ (by decide)]; exact CellPoly.Gen.cr.sound.2.2.2.1

end Mathri.Atan.F32.CR.Row.Gen
