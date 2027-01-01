/-
What the SPMD versions of `mathri_{sin,cos,tan}pif_cr` run on targets with FMA: in round-to-nearest the cell
polynomials (`Mathri.Pi.F32.CR.CellPoly.Inst`), in the other modes the row kernels (`RowInst`, `TanRowInst`), whose
reduction rounds to nearest whatever the mode, in place of an interval and a choice of its end. Both are correctly
rounded in every mode, and so is each of these, under the same axioms.
-/
module

public import Mathri.Pi.F32.CR.RowInst
public import Mathri.Pi.F32.CR.TanRowInst
public import Mathri.IR.SplitRn

@[expose] public section

namespace Mathri.Pi.F32.CR.LaneInst

open Mathri.Pi Mathri.Pi.AnyRow Mathri.IR

/-- The program `g` of the other modes, where it is the other arm of `f`, is `f` there. -/
private theorem arm_runM {name : String} {a g : Exp [.f32] .f32} {m : Mode} (h : m ≠ .nearest) :
    (Fn1.mk name (.ite (.expect .isRn true) a g)).runM m = (Fn1.mk name g).runM m := by
  funext x
  unfold Fn1.runM
  simp only [Exp.evalM, h, decide_false, Bool.false_eq_true, ite_false]

/-- `mathri_sinpif_cr` on lanes. -/
def sinpif_fn : Fn1 :=
  Fn1.splitRn "mathri_sinpif_cr" CellPoly.Inst.sinpif_fn
    ⟨"mathri_sinpif_cr", arIR .sin (.any 6 3) kSin false (some RowInst.excSin) (hiOf .sin) CellPoly.Inst.sinpif_fn "sinpif_cr_slow"⟩

theorem sinpif_spec (m : Mode) : SinPiSpec32RM m (sinpif_fn.runM m) := by
  by_cases h : m = .nearest
  · rw [sinpif_fn, Fn1.splitRn_runM, ite_eq_left h, ← funext CellPoly.Inst.sinpif_fn.runM_nearest, h]
    exact CellPoly.Inst.sinpif_spec _
  · rw [sinpif_fn, Fn1.splitRn_runM, ite_eq_right h, ← arm_runM h]
    exact RowInst.sinpif_spec m

def sinpif_cr : CertifiedPi32 where
  which := .sin
  fn := sinpif_fn
  p := none
  theorem_ := "Mathri.Pi.F32.CR.LaneInst.sinpif_spec"
  axiom_ := some "Mathri.TMD.sinpif_tmd, Mathri.TMD.sinpif_cell"
  sound := (funext sinpif_fn.runM_nearest : sinpif_fn.runM .nearest = sinpif_fn.run) ▸
    sinPiSpec32_of_RM (sinpif_spec .nearest)

/-- `mathri_cospif_cr` on lanes. -/
def cospif_fn : Fn1 :=
  Fn1.splitRn "mathri_cospif_cr" CellPoly.Inst.cospif_fn
    ⟨"mathri_cospif_cr", arIR .cos (.anyO 6 3 32#32) kSin false (some RowInst.excCos) (hiOf .cos) CellPoly.Inst.cospif_fn "cospif_cr_slow"⟩

theorem cospif_spec (m : Mode) : CosPiSpec32RM m (cospif_fn.runM m) := by
  by_cases h : m = .nearest
  · rw [cospif_fn, Fn1.splitRn_runM, ite_eq_left h, ← funext CellPoly.Inst.cospif_fn.runM_nearest, h]
    exact CellPoly.Inst.cospif_spec _
  · rw [cospif_fn, Fn1.splitRn_runM, ite_eq_right h, ← arm_runM h]
    exact RowInst.cospif_spec m

def cospif_cr : CertifiedPi32 where
  which := .cos
  fn := cospif_fn
  p := none
  theorem_ := "Mathri.Pi.F32.CR.LaneInst.cospif_spec"
  axiom_ := some "Mathri.TMD.cospif_tmd, Mathri.TMD.cospif_cell"
  sound := (funext cospif_fn.runM_nearest : cospif_fn.runM .nearest = cospif_fn.run) ▸
    cosPiSpec32_of_RM (cospif_spec .nearest)

/-- `mathri_tanpif_cr` on lanes. -/
def tanpif_fn : Fn1 :=
  Fn1.splitRn "mathri_tanpif_cr" CellPoly.Inst.tanpif_fn
    ⟨"mathri_tanpif_cr", arIR .tan (.any 7 2) kTan false (some TanRowInst.excTan) (hiOf .tan) CellPoly.Inst.tanpif_fn "tanpif_cr_slow"⟩

theorem tanpif_spec (m : Mode) : TanPiSpec32RM m (tanpif_fn.runM m) := by
  by_cases h : m = .nearest
  · rw [tanpif_fn, Fn1.splitRn_runM, ite_eq_left h, ← funext CellPoly.Inst.tanpif_fn.runM_nearest, h]
    exact CellPoly.Inst.tanpif_spec _
  · rw [tanpif_fn, Fn1.splitRn_runM, ite_eq_right h, ← arm_runM h]
    exact TanRowInst.tanpif_spec m

def tanpif_cr : CertifiedPi32 where
  which := .tan
  fn := tanpif_fn
  p := none
  theorem_ := "Mathri.Pi.F32.CR.LaneInst.tanpif_spec"
  axiom_ := some "Mathri.TMD.tanpif_tmd, Mathri.TMD.tanpif_cell"
  sound := (funext tanpif_fn.runM_nearest : tanpif_fn.runM .nearest = tanpif_fn.run) ▸
    tanPiSpec32_of_RM (tanpif_spec .nearest)

end Mathri.Pi.F32.CR.LaneInst
