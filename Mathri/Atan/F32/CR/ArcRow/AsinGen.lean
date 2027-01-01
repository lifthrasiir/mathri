/-
`mathri_asinf_cr` (docs/asinf.md, "Rows"): in every rounding mode one polynomial for each cell of
`2^-6 ≤ |x| < 1` and one square root (`Mathri.Atan.ArcRow.ir`), a short one below
(`Mathri.Atan.ArcRow.asinRestIR`), and for the other inputs that of `Mathri.Atan.F32.CR.CellPoly.SqAsinGen`, called as a
cold function. Correctly rounded in every rounding mode under `Mathri.TMD.asinf_cell` (`spec`).
-/
module

public import Mathri.Atan.F32.CR.ArcRow.Rows
public import Mathri.Atan.F32.CR.ArcRow.SmallSpec
public import Mathri.Atan.F32.CR.CellPoly.SqAsinGen

@[expose] public section

namespace Mathri.Atan.F32.CR.ArcRow.AsinGen

open Mathri.IR Mathri.Atan Mathri.Atan.ArcRow FloatLib.Floats

/-- `mathri_asinf_cr`. -/
def fn : Fn1 :=
  ⟨"mathri_asinf_cr", ir Data.T none (asinRestIR (CellPoly.SqAsinGen.fn.cold "asinf_cr_slow" (v# 1)))⟩

theorem fn_runM (m : Mode) (x : Binary32) :
    fn.runM m x = model m Data.T none (asinRest m (CellPoly.SqAsinGen.fn.runM m)) x :=
  (ir_evalM m (by decide +kernel) _ _ x).trans
    (congrArg (fun f => model m Data.T none f x) (funext fun x => asinRestIR_evalM m _ x))

set_option maxRecDepth 100000 in
private theorem near_small : ∀ m, nearOddS m (asinSmall m) 0x39800000 Mathri.TMD.asinfCellNear = true := by
  intro m; cases m <;> decide +kernel

private theorem fast (m : Mode) {x : Binary32} (h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.IsRound m (Real.arcsin (F32.val x)) (model m Data.T none (asinRest m (CellPoly.SqAsinGen.fn.runM m)) x) := by
  have F := fast_range h
  have := asin_isRound φ_ok one_pos (by decide) rows (asinRest m (CellPoly.SqAsinGen.fn.runM m)) F.1 h.1 h.2 m (near_asin m) ?_
  · rwa [one_mul] at this
  · obtain ⟨f, v, b⟩ := abs32_word h.1 h.2
    obtain ⟨-, -, -, -, -, A, A1⟩ := arg_spec h.1 h.2
    have := Mathri.TMD.asinf_cell _ f (by rw [v]; exact le_trans (by norm_num) A) (by rw [v]; exact lt_of_le_of_lt A1 (by norm_num))
    rw [b] at this
    unfold Mathri.TMD.asinfCellB at this
    rw [v] at this
    unfold AxCell
    simp only [one_mul] at this ⊢
    exact this

/-- **`mathri_asinf_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.asinf_cell`. -/
theorem spec (m : Mode) : AsinSpec32RM m (fn.runM m) := by
  have hs := asinRest_spec m (CellPoly.SqAsinGen.spec m) (near_small m)
  rw [show fn.runM m = model m Data.T none (asinRest m (CellPoly.SqAsinGen.fn.runM m)) from funext (fn_runM m)]
  refine ⟨fun x hx h1 h0 => ?_, ⟨fun x hx => by
    rw [model_rest _ _ _ _ (fun h => hx (by obtain ⟨a, -, -, b⟩ := fast_range h; exact ⟨a, b.le⟩))]; exact hs.2.1 x hx, fun x hx h0 => by
    rw [model_rest _ _ _ _ (fun h => (fast_range h).2.1 h0)]; exact hs.2.2 x hx h0⟩⟩
  by_cases h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
  · exact fast m h
  · rw [model_rest _ _ _ _ h]; exact hs.1 x hx h1 h0

/-- `mathri_asinf_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedAsinfCR where
  fn := fn
  theorem_ := "Mathri.Atan.F32.CR.ArcRow.AsinGen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸
    asinSpec32CR_of_RM (spec .nearest)

end Mathri.Atan.F32.CR.ArcRow.AsinGen
