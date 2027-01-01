/-
`mathri_acospif_cr` (docs/acospif.md, "Rows"): in every rounding mode one polynomial for each cell of
`2^-6 ≤ |x| < 1` and one square root (`Mathri.Atan.ArcRow.ir`), a short one below
(`Mathri.Atanpi.acospiSmallIR`), and for the other inputs that of `Mathri.Atanpi.F32.CR.AcosGen`, called as a
cold function. Correctly rounded in every rounding mode under `Mathri.TMD.acospif_cell` (`spec`).
-/
module

public import Mathri.Atanpi.F32.CR.ArcRow.Rows
public import Mathri.Atanpi.F32.CR.ArcRow.SmallSpec
public import Mathri.Atanpi.F32.CR.AcosGen

@[expose] public section

namespace Mathri.Atanpi.F32.CR.ArcRow.AcosGen

open Mathri.IR Mathri.Atanpi Mathri.Atan.ArcRow FloatLib.Floats

/-- `mathri_acospif_cr`. -/
def fn : Fn1 :=
  ⟨"mathri_acospif_cr", ir Data.T (some φ.H) (smallRestIR acospiSmallIR (CR.AcosGen.fn.cold "acospif_cr_slow" (v# 1)))⟩

theorem fn_runM (m : Mode) (x : Binary32) :
    fn.runM m x = model m Data.T (some φ.H) (smallRest m (acospiSmall m) (CR.AcosGen.fn.runM m)) x :=
  (ir_evalM m (by decide +kernel) _ _ x).trans (congrArg (fun f => model m Data.T (some φ.H) f x)
    (funext fun x => smallRestIR_evalM m (acospiSmallIR_evalM m) _ x))

set_option maxRecDepth 100000 in
private theorem near_small : ∀ m, nearPosS m (acospiSmall m) Mathri.TMD.acospifCellNear = true := by
  intro m; cases m <;> decide +kernel

private theorem fast (m : Mode) {x : Binary32} (h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.IsRound m (acospiR (F32.val x)) (model m Data.T (some φ.H) (smallRest m (acospiSmall m) (CR.AcosGen.fn.runM m)) x) := by
  have F := fast_range h
  unfold acospiR
  have := acos_isRound φ_ok (by positivity) (by decide) rows (smallRest m (acospiSmall m) (CR.AcosGen.fn.runM m)) F.1 h.1 h.2 m (near_acos m) ?_
  · rwa [one_div_mul_eq_div] at this
  · have := Mathri.TMD.acospif_cell x F.1 (le_trans (by norm_num) F.2.2.1) F.2.2.2
    unfold Mathri.TMD.acospifCellB at this
    unfold AxCell
    simp only [one_div_mul_eq_div] at this ⊢
    exact this

/-- **`mathri_acospif_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.acospif_cell`. -/
theorem spec (m : Mode) : AcospiSpec32RM m (fn.runM m) := by
  have hs := acospiRest_spec m (CR.AcosGen.spec m) (near_small m)
  rw [show fn.runM m = model m Data.T (some φ.H) (smallRest m (acospiSmall m) (CR.AcosGen.fn.runM m)) from funext (fn_runM m)]
  refine ⟨fun x hx h1 => ?_, fun x hx => by
    rw [model_rest _ _ _ _ (fun h => hx (by obtain ⟨a, -, -, b⟩ := fast_range h; exact ⟨a, b.le⟩))]; exact hs.2 x hx⟩
  by_cases h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
  · exact fast m h
  · rw [model_rest _ _ _ _ h]; exact hs.1 x hx h1

/-- `mathri_acospif_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedAcospifCR where
  fn := fn
  theorem_ := "Mathri.Atanpi.F32.CR.ArcRow.AcosGen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸
    acospiSpec32CR_of_RM (spec .nearest)

end Mathri.Atanpi.F32.CR.ArcRow.AcosGen
