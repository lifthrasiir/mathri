/-
`mathri_sinpif_cr` and `mathri_cospif_cr` on targets with FMA, for every rounding mode (docs/pif.md): the row kernel in the caller's
mode (`Mathri.Pi.F32.AnyRow.Fn`), its reduction a sum in round-to-nearest-even and an instruction that rounds to
nearest elsewhere, and the programs of `Mathri.Pi.F32.CR.CellPoly.Inst` in the slow path. In every mode `m` each keeps
`SinPiSpec32RM m` or `CosPiSpec32RM m`, under the axioms of those programs: the kernel's are the cell axioms, whose listed inputs are
checked here by evaluation in each mode.
-/
module

public import Mathri.Pi.F32.AnyRow.Shell
public import Mathri.Pi.F32.CR.CellPoly.Inst
import Mathri.Pi.F32.AnyRow.CrSpec

@[expose] public section

namespace Mathri.Pi.F32.CR.RowInst

open Mathri.Pi Mathri.Pi.AnyRow Mathri.TMD Mathri.IR

/-- The inputs of `sinpi` whose value can round to the wrong side: a tie to away
(`0x3dfd7f58`, `0x3f605015`). -/
def excSin : Exc := ⟨0x2c9a5d09#32, 0x1d0000#32⟩

/-- Those of `cospi`: the first downward and toward zero, the others ties to away
(`0x3c3a80f1`; `0x3ec0a02a`, `0x3f1fafeb`). -/
def excCos : Exc := ⟨0x2cd69895#32, 0x570000#32⟩

set_option maxRecDepth 100000 in
private theorem sin_chk_nearest : nearChk .sin (.rn 0x48400000 3) pSin none .nearest sinpifCellNear = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem sin_chk_nearestAway : nearChk .sin (.any 6 3) pSin (some excSin) .nearestAway sinpifCellNear = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem sin_chk_towardZero : nearChk .sin (.any 6 3) pSin (some excSin) .towardZero sinpifCellNear = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem sin_chk_up : nearChk .sin (.any 6 3) pSin (some excSin) .up sinpifCellNear = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem sin_chk_down : nearChk .sin (.any 6 3) pSin (some excSin) .down sinpifCellNear = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem sin_chk_away : nearChk .sin (.any 6 3) pSin (some excSin) .away sinpifCellNear = true := by
  decide +kernel

/-- `mathri_sinpif_cr`. -/
def sinpif_fn : Fn1 :=
  ⟨"mathri_sinpif_cr", .ite (.expect .isRn true)
    (arIR .sin (.rn 0x48400000 3) kSin false none (hiOf .sin) CellPoly.Inst.sinpif_fn "sinpif_cr_slow")
    (arIR .sin (.any 6 3) kSin false (some excSin) (hiOf .sin) CellPoly.Inst.sinpif_fn "sinpif_cr_slow")⟩

private theorem sinpif_runM (m : Mode) : sinpif_fn.runM m =
    arG .sin (if m = .nearest then (.rn 0x48400000 3) else (.any 6 3)) kSin false (if m = .nearest then none else some excSin) (hiOf .sin) m (CellPoly.Inst.sinpif_fn.runM m) := by
  funext x
  have h : sinpif_fn.runM m x = if decide (m = .nearest) = true then
      (arIR .sin (.rn 0x48400000 3) kSin false none (hiOf .sin) CellPoly.Inst.sinpif_fn "sinpif_cr_slow").evalM m _ (.cons x .nil)
    else (arIR .sin (.any 6 3) kSin false (some excSin) (hiOf .sin) CellPoly.Inst.sinpif_fn "sinpif_cr_slow").evalM m _ (.cons x .nil) := rfl
  rw [h, arIR_evalM, arIR_evalM]
  by_cases hm : m = .nearest <;> simp [hm]

/-- **`mathri_sinpif_cr` is correctly rounded in every rounding mode.** -/
theorem sinpif_spec (m : Mode) : SinPiSpec32RM m (sinpif_fn.runM m) := by
  rw [sinpif_runM]
  by_cases hm : m = .nearest
  · subst hm
    exact sinG (Q := fun y v => F32.IsRound .nearest v y) rn_sRed_sin (CellPoly.Inst.sinpif_spec _) (sin_main_cr rn_sRed_sin sin_chk_nearest) (sin_tiny_cr _ CellPoly.GenSin.tinyOK)
  · simp only [hm, ite_false]
    have hr := any_sRed_sin m
    refine sinG (Q := fun y v => F32.IsRound m v y) hr (CellPoly.Inst.sinpif_spec _) (sin_main_cr hr ?_) (sin_tiny_cr _ CellPoly.GenSin.tinyOK)
    cases m
    exacts [absurd rfl hm, sin_chk_nearestAway, sin_chk_towardZero, sin_chk_up, sin_chk_down, sin_chk_away]

/-- `mathri_sinpif_cr` in round-to-nearest, as the family promises. -/
def sinpif_cr : CertifiedPi32 where
  which := .sin
  fn := sinpif_fn
  p := none
  theorem_ := "Mathri.Pi.F32.CR.RowInst.sinpif_spec"
  axiom_ := some "Mathri.TMD.sinpif_tmd, Mathri.TMD.sinpif_cell"
  sound := (funext sinpif_fn.runM_nearest : sinpif_fn.runM .nearest = sinpif_fn.run) ▸
    sinPiSpec32_of_RM (sinpif_spec .nearest)

set_option maxRecDepth 100000 in
private theorem cos_chk_nearest : nearChk .cos (.rn 0x48400020 3) pSin none .nearest cospifCellNear = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem cos_chk_nearestAway : nearChk .cos (.anyO 6 3 32#32) pSin (some excCos) .nearestAway cospifCellNear = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem cos_chk_towardZero : nearChk .cos (.anyO 6 3 32#32) pSin (some excCos) .towardZero cospifCellNear = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem cos_chk_up : nearChk .cos (.anyO 6 3 32#32) pSin (some excCos) .up cospifCellNear = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem cos_chk_down : nearChk .cos (.anyO 6 3 32#32) pSin (some excCos) .down cospifCellNear = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem cos_chk_away : nearChk .cos (.anyO 6 3 32#32) pSin (some excCos) .away cospifCellNear = true := by
  decide +kernel

/-- `mathri_cospif_cr`. -/
def cospif_fn : Fn1 :=
  ⟨"mathri_cospif_cr", .ite (.expect .isRn true)
    (arIR .cos (.rn 0x48400020 3) kSin false none (hiOf .cos) CellPoly.Inst.cospif_fn "cospif_cr_slow")
    (arIR .cos (.anyO 6 3 32#32) kSin false (some excCos) (hiOf .cos) CellPoly.Inst.cospif_fn "cospif_cr_slow")⟩

private theorem cospif_runM (m : Mode) : cospif_fn.runM m =
    arG .cos (if m = .nearest then (.rn 0x48400020 3) else (.anyO 6 3 32#32)) kSin false (if m = .nearest then none else some excCos) (hiOf .cos) m (CellPoly.Inst.cospif_fn.runM m) := by
  funext x
  have h : cospif_fn.runM m x = if decide (m = .nearest) = true then
      (arIR .cos (.rn 0x48400020 3) kSin false none (hiOf .cos) CellPoly.Inst.cospif_fn "cospif_cr_slow").evalM m _ (.cons x .nil)
    else (arIR .cos (.anyO 6 3 32#32) kSin false (some excCos) (hiOf .cos) CellPoly.Inst.cospif_fn "cospif_cr_slow").evalM m _ (.cons x .nil) := rfl
  rw [h, arIR_evalM, arIR_evalM]
  by_cases hm : m = .nearest <;> simp [hm]

/-- **`mathri_cospif_cr` is correctly rounded in every rounding mode.** -/
theorem cospif_spec (m : Mode) : CosPiSpec32RM m (cospif_fn.runM m) := by
  rw [cospif_runM]
  by_cases hm : m = .nearest
  · subst hm
    exact cosG (Q := fun y v => F32.IsRound .nearest v y) rn_sRed_cos (CellPoly.Inst.cospif_spec _) (one_cr _) (cos_main_cr rn_sRed_cos cos_chk_nearest) (cos_tiny_cr _)
  · simp only [hm, ite_false]
    have hr := any_sRed_cos m
    refine cosG (Q := fun y v => F32.IsRound m v y) hr (CellPoly.Inst.cospif_spec _) (one_cr _) (cos_main_cr hr ?_) (cos_tiny_cr _)
    cases m
    exacts [absurd rfl hm, cos_chk_nearestAway, cos_chk_towardZero, cos_chk_up, cos_chk_down, cos_chk_away]

/-- `mathri_cospif_cr` in round-to-nearest, as the family promises. -/
def cospif_cr : CertifiedPi32 where
  which := .cos
  fn := cospif_fn
  p := none
  theorem_ := "Mathri.Pi.F32.CR.RowInst.cospif_spec"
  axiom_ := some "Mathri.TMD.cospif_tmd, Mathri.TMD.cospif_cell"
  sound := (funext cospif_fn.runM_nearest : cospif_fn.runM .nearest = cospif_fn.run) ▸
    cosPiSpec32_of_RM (cospif_spec .nearest)

end Mathri.Pi.F32.CR.RowInst
