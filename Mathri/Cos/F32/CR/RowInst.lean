/-
`mathri_cosf_cr` on targets with FMA, for every rounding mode (docs/cosf.md): the row kernel
(`Mathri.Sin.F32.CR.RowFn`) in round-to-nearest-even for `2^-12 ≤ |x| < 2^10`, and the program of
`Mathri.Cos.F32.CR.CellPoly.Inst` in its slow path and in the other modes. It keeps `CosSpec32RM m` in
every mode `m`, under the axioms of that program, `Mathri.TMD.cosf_tmd` and `Mathri.TMD.cosf_cell`.
-/
module

public import Mathri.Sin.F32.CR.RowFn
public import Mathri.Cos.F32.CR.CellPoly.Inst

@[expose] public section

namespace Mathri.Cos.F32.CR.RowInst

open Mathri Mathri.IR Mathri.TMD Mathri.Sin Mathri.Sin.Row Mathri.Cos

set_option maxRecDepth 100000 in
private theorem hard : scHardOK true cosfHard = true := by decide +kernel

/-- `mathri_cosf_cr`: the row kernel to nearest-even. -/
def cosf_fn : Fn1 :=
  Fn1.fastRn "mathri_cosf_cr" "cosf_cr_slow" (scIR true CellPoly.Inst.cosf_fn "cosf_cr_slow")
    CellPoly.Inst.cosf_fn

/-- **`mathri_cosf_cr` is correctly rounded in every rounding mode.** -/
theorem cosf_spec (m : Mode) : CosSpec32RM m (cosf_fn.runM m) := by
  by_cases h : m = .nearest
  · subst h
    have e : cosf_fn.runM .nearest = scFn true CellPoly.Inst.cosf_fn.run :=
      funext fun x => (cosf_fn.runM_nearest x).trans (scIR_eval _ _ _ x)
    rw [e]
    exact cosSpecRM_of_CR CellPoly.Gen.ok (scFn_cos CellPoly.Inst.cosf_cr.sound cosf_tmd hard)
  · have e : cosf_fn.runM m = CellPoly.Inst.cosf_fn.runM m :=
      funext fun x => Fn1.fastRn_runM _ _ h _ _ x
    rw [e]
    exact CellPoly.Inst.cosf_spec m

/-- `mathri_cosf_cr` in round-to-nearest, as the family promises (`Mathri.Cos.cosf`). -/
def cosf_cr : CertifiedCosCR where
  fn := cosf_fn
  theorem_ := "Mathri.Cos.F32.CR.RowInst.cosf_spec"
  sound := (funext cosf_fn.runM_nearest : cosf_fn.runM .nearest = cosf_fn.run) ▸
    cosSpecCR_of_RM (cosf_spec .nearest)

end Mathri.Cos.F32.CR.RowInst
