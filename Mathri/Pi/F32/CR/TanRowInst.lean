/-
`mathri_tanpif_cr` on targets with FMA, for every rounding mode (docs/pif.md): the row kernel in the caller's
mode (`Mathri.Pi.F32.AnyRow.Fn`), its reduction a sum in round-to-nearest-even and an instruction that rounds to
nearest elsewhere, and the programs of `Mathri.Pi.F32.CR.CellPoly.Inst` in the slow path. In every mode `m` each keeps
`TanPiSpec32RM m`, under the axioms of those programs: the kernel's are the cell axioms, whose listed inputs are
checked here by evaluation in each mode.
-/
module

public import Mathri.Pi.F32.AnyRow.Shell
public import Mathri.Pi.F32.CR.CellPoly.Inst
import Mathri.Pi.F32.AnyRow.CrSpec

@[expose] public section

namespace Mathri.Pi.F32.CR.TanRowInst

open Mathri.Pi Mathri.Pi.AnyRow Mathri.TMD Mathri.IR

/-- The inputs of `tanpi` whose value can round to the wrong side in a directed mode
(`0x38f26685`, `0x3e933802`, `0x3f3663ff`). -/
def excTan : Exc := ⟨0x544fd795#32, 0x575000#32⟩

set_option maxRecDepth 100000 in
private theorem tan_chk_nearest : nearChk .tan (.rn 0x47c00000 2) pTan none .nearest tanpifCellNear = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem tan_chk_nearestAway : nearChk .tan (.any 7 2) pTan (some excTan) .nearestAway tanpifCellNear = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem tan_chk_towardZero : nearChk .tan (.any 7 2) pTan (some excTan) .towardZero tanpifCellNear = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem tan_chk_up : nearChk .tan (.any 7 2) pTan (some excTan) .up tanpifCellNear = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem tan_chk_down : nearChk .tan (.any 7 2) pTan (some excTan) .down tanpifCellNear = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem tan_chk_away : nearChk .tan (.any 7 2) pTan (some excTan) .away tanpifCellNear = true := by
  decide +kernel

/-- `mathri_tanpif_cr`. -/
def tanpif_fn : Fn1 :=
  ⟨"mathri_tanpif_cr", .ite (.expect .isRn true)
    (arIR .tan (.rn 0x47c00000 2) kTan false none (hiOf .tan) CellPoly.Inst.tanpif_fn "tanpif_cr_slow")
    (arIR .tan (.any 7 2) kTan false (some excTan) (hiOf .tan) CellPoly.Inst.tanpif_fn "tanpif_cr_slow")⟩

private theorem tanpif_runM (m : Mode) : tanpif_fn.runM m =
    arG .tan (if m = .nearest then (.rn 0x47c00000 2) else (.any 7 2)) kTan false (if m = .nearest then none else some excTan) (hiOf .tan) m (CellPoly.Inst.tanpif_fn.runM m) := by
  funext x
  have h : tanpif_fn.runM m x = if decide (m = .nearest) = true then
      (arIR .tan (.rn 0x47c00000 2) kTan false none (hiOf .tan) CellPoly.Inst.tanpif_fn "tanpif_cr_slow").evalM m _ (.cons x .nil)
    else (arIR .tan (.any 7 2) kTan false (some excTan) (hiOf .tan) CellPoly.Inst.tanpif_fn "tanpif_cr_slow").evalM m _ (.cons x .nil) := rfl
  rw [h, arIR_evalM, arIR_evalM]
  by_cases hm : m = .nearest <;> simp [hm]

/-- **`mathri_tanpif_cr` is correctly rounded in every rounding mode.** -/
theorem tanpif_spec (m : Mode) : TanPiSpec32RM m (tanpif_fn.runM m) := by
  rw [tanpif_runM]
  by_cases hm : m = .nearest
  · subst hm
    exact tanG (Q := fun y v => F32.IsRound .nearest v y) rn_tRed (CellPoly.Inst.tanpif_spec _) (tan_main_cr rn_tRed tan_chk_nearest) (tan_tiny_cr _ CellPoly.GenTan.tinyOK)
  · simp only [hm, ite_false]
    have hr := any_tRed m
    refine tanG (Q := fun y v => F32.IsRound m v y) hr (CellPoly.Inst.tanpif_spec _) (tan_main_cr hr ?_) (tan_tiny_cr _ CellPoly.GenTan.tinyOK)
    cases m
    exacts [absurd rfl hm, tan_chk_nearestAway, tan_chk_towardZero, tan_chk_up, tan_chk_down, tan_chk_away]

/-- `mathri_tanpif_cr` in round-to-nearest, as the family promises. -/
def tanpif_cr : CertifiedPi32 where
  which := .tan
  fn := tanpif_fn
  p := none
  theorem_ := "Mathri.Pi.F32.CR.TanRowInst.tanpif_spec"
  axiom_ := some "Mathri.TMD.tanpif_tmd, Mathri.TMD.tanpif_cell"
  sound := (funext tanpif_fn.runM_nearest : tanpif_fn.runM .nearest = tanpif_fn.run) ▸
    tanPiSpec32_of_RM (tanpif_spec .nearest)

end Mathri.Pi.F32.CR.TanRowInst
