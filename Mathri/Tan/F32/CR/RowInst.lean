/-
`mathri_tanf_cr` on targets with FMA, for every rounding mode (docs/tanf.md): the row kernel
(`Mathri.Tan.F32.CR.RowFn`) in round-to-nearest-even for `2^-12 ≤ |x| < 2^10`, and the program of
`Mathri.Tan.F32.CR.CellPoly.Inst` in its slow path and in the other modes. It keeps `TanSpec32RM m`
in every mode `m`, under the axioms of that program, `Mathri.TMD.tanf_tmd` and
`Mathri.TMD.tanf_cell`.
-/
module

public import Mathri.Tan.F32.CR.RowFn
public import Mathri.Tan.F32.CR.CellPoly.Inst

@[expose] public section

namespace Mathri.Tan.F32.CR.RowInst

open Mathri Mathri.IR Mathri.TMD Mathri.Tan Mathri.Tan.Row

set_option maxRecDepth 100000 in
private theorem hard : tnHardOK tanfHard = true := by decide +kernel

/-- `mathri_tanf_cr`: the row kernel to nearest-even. -/
def tanf_fn : Fn1 :=
  Fn1.fastRn "mathri_tanf_cr" "tanf_cr_slow" (tnIR CellPoly.Inst.tanf_fn "tanf_cr_slow")
    CellPoly.Inst.tanf_fn

/-- **`mathri_tanf_cr` is correctly rounded in every rounding mode.** -/
theorem tanf_spec (m : Mode) : TanSpec32RM m (tanf_fn.runM m) := by
  by_cases h : m = .nearest
  · subst h
    have e : tanf_fn.runM .nearest = tnFn CellPoly.Inst.tanf_fn.run :=
      funext fun x => (tanf_fn.runM_nearest x).trans (tnIR_eval _ _ x)
    rw [e]
    exact tanSpecRM_of_CR CellPoly.Gen.ok (tnFn_tan CellPoly.Inst.tanf_cr.sound tanf_tmd hard)
  · have e : tanf_fn.runM m = CellPoly.Inst.tanf_fn.runM m :=
      funext fun x => Fn1.fastRn_runM _ _ h _ _ x
    rw [e]
    exact CellPoly.Inst.tanf_spec m

/-- `mathri_tanf_cr` in round-to-nearest, as the family promises (`Mathri.Tan.tanf`). -/
def tanf_cr : CertifiedTanCR where
  fn := tanf_fn
  theorem_ := "Mathri.Tan.F32.CR.RowInst.tanf_spec"
  sound := (funext tanf_fn.runM_nearest : tanf_fn.runM .nearest = tanf_fn.run) ▸
    tanSpecCR_of_RM CellPoly.Gen.ok (tanf_spec .nearest)

end Mathri.Tan.F32.CR.RowInst
