/-
`mathri_tanf_cr` on targets with FMA, for every rounding mode (docs/tanf.md): the row kernel
(`Mathri.Tan.F32.CR.RowFn`) in round-to-nearest-even for `2^-12 ≤ |x| < 2^10`, its directed version
(`Mathri.Tan.F32.AnyMode.RowDir`) in the other modes for `2^-12 ≤ |x| < 2^20`, and the program of
`Mathri.Tan.F32.CR.CellPoly.Inst` elsewhere. It keeps `TanSpec32RM m`
in every mode `m`, under the axioms of that program, `Mathri.TMD.tanf_tmd` and
`Mathri.TMD.tanf_cell`.
-/
module

public import Mathri.Tan.F32.CR.RowFn
public import Mathri.Tan.F32.CR.CellPoly.Inst
public import Mathri.Tan.F32.AnyMode.RowDir
public import Mathri.IR.RnDir
import Mathri.Tan.F32.CR.RowCert

@[expose] public section

namespace Mathri.Tan.F32.CR.RowInst

open Mathri Mathri.IR Mathri.TMD Mathri.Tan Mathri.Tan.Row

set_option maxRecDepth 100000 in
private theorem hard : tnHardOK tanfHard = true := by decide +kernel

/-- `mathri_tanf_cr`: the row kernel to nearest-even, and in the other modes its directed version. -/
def tanf_fn : Fn1 :=
  Fn1.rnDir "mathri_tanf_cr" (tnIR CellPoly.Inst.tanf_fn "tanf_cr_slow")
    (dirIR (BitVec.ofNat 32 tanW0) CellPoly.Data.E CellPoly.HashData.H CellPoly.Inst.tanf_fn "tanf_cr_slow")

/-- **`mathri_tanf_cr` is correctly rounded in every rounding mode.** -/
theorem tanf_spec (m : Mode) : TanSpec32RM m (tanf_fn.runM m) := by
  by_cases h : m = .nearest
  · subst h
    have e : tanf_fn.runM .nearest = tnFn CellPoly.Inst.tanf_fn.run :=
      funext fun x => (tanf_fn.runM_nearest x).trans (tnIR_eval _ _ x)
    rw [e]
    exact tanSpecRM_of_CR CellPoly.Gen.ok (tnFn_tan CellPoly.Inst.tanf_cr.sound tanf_tmd hard)
  · rw [tanf_fn, Fn1.rnDir_runM _ _ _ h, dirIR_runM m _ CellPoly.Gen.hashOK]
    exact dirF_tan CellPoly.Gen.ok CellPoly.Gen.cell m (CellPoly.Gen.near_split ▸ RowCert.ok h) (CellPoly.Inst.tanf_spec m)

/-- `mathri_tanf_cr` in round-to-nearest, as the family promises (`Mathri.Tan.tanf`). -/
def tanf_cr : CertifiedTanCR where
  fn := tanf_fn
  theorem_ := "Mathri.Tan.F32.CR.RowInst.tanf_spec"
  sound := (funext tanf_fn.runM_nearest : tanf_fn.runM .nearest = tanf_fn.run) ▸
    tanSpecCR_of_RM CellPoly.Gen.ok (tanf_spec .nearest)

end Mathri.Tan.F32.CR.RowInst
