/-
`mathri_cosf_cr` on targets with FMA, for every rounding mode (docs/cosf.md): the row kernel
(`Mathri.Sin.F32.CR.RowFn`) in round-to-nearest-even for `2^-12 ≤ |x| < 2^10`, its directed version
(`Mathri.Sin.F32.AnyMode.RowDir`) in the other modes for `2^-12 ≤ |x| < 2^20`, and the program of
`Mathri.Cos.F32.CR.CellPoly.Inst` elsewhere. It keeps `CosSpec32RM m` in
every mode `m`, under the axioms of that program, `Mathri.TMD.cosf_tmd` and `Mathri.TMD.cosf_cell`.
-/
module

public import Mathri.Sin.F32.CR.RowFn
public import Mathri.Cos.F32.CR.CellPoly.Inst
public import Mathri.Sin.F32.AnyMode.RowDir
public import Mathri.IR.RnDir
import Mathri.Cos.F32.CR.RowCert

@[expose] public section

namespace Mathri.Cos.F32.CR.RowInst

open Mathri Mathri.IR Mathri.TMD Mathri.Sin Mathri.Sin.Row Mathri.Cos

set_option maxRecDepth 100000 in
private theorem hard : scHardOK true cosfHard = true := by decide +kernel

/-- `mathri_cosf_cr`: the row kernel to nearest-even, and in the other modes its directed version. -/
def cosf_fn : Fn1 :=
  Fn1.rnDir "mathri_cosf_cr" (scIR true CellPoly.Inst.cosf_fn "cosf_cr_slow")
    (dirIR true CellPoly.Data.E CellPoly.Data.H CellPoly.Inst.cosf_fn "cosf_cr_slow")

/-- **`mathri_cosf_cr` is correctly rounded in every rounding mode.** -/
theorem cosf_spec (m : Mode) : CosSpec32RM m (cosf_fn.runM m) := by
  by_cases h : m = .nearest
  · subst h
    have e : cosf_fn.runM .nearest = scFn true CellPoly.Inst.cosf_fn.run :=
      funext fun x => (cosf_fn.runM_nearest x).trans (scIR_eval _ _ _ x)
    rw [e]
    exact cosSpecRM_of_CR CellPoly.Gen.ok (scFn_cos CellPoly.Inst.cosf_cr.sound cosf_tmd hard)
  · rw [cosf_fn, Fn1.rnDir_runM _ _ _ h, dirIR_runM m true CellPoly.Gen.hashOK]
    exact dirF_cos CellPoly.Gen.ok CellPoly.Gen.cell m (RowCert.ok h) (CellPoly.Inst.cosf_spec m)

/-- `mathri_cosf_cr` in round-to-nearest, as the family promises (`Mathri.Cos.cosf`). -/
def cosf_cr : CertifiedCosCR where
  fn := cosf_fn
  theorem_ := "Mathri.Cos.F32.CR.RowInst.cosf_spec"
  sound := (funext cosf_fn.runM_nearest : cosf_fn.runM .nearest = cosf_fn.run) ▸
    cosSpecCR_of_RM (cosf_spec .nearest)

end Mathri.Cos.F32.CR.RowInst
