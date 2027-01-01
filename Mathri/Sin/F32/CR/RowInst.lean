/-
`mathri_sinf_cr` on targets with FMA, for every rounding mode (docs/sinf.md): the row kernel
(`Mathri.Sin.F32.CR.RowFn`) in round-to-nearest-even for `2^-12 ≤ |x| < 2^10`, its directed version
(`Mathri.Sin.F32.AnyMode.RowDir`) in the other modes for `2^-12 ≤ |x| < 2^20`, and the program of
`Mathri.Sin.F32.CR.CellPoly.Inst` elsewhere. It keeps `SinSpec32RM m` in
every mode `m`, under the axioms of that program, `Mathri.TMD.sinf_tmd` and `Mathri.TMD.sinf_cell`.
-/
module

public import Mathri.Sin.F32.CR.RowFn
public import Mathri.Sin.F32.CR.CellPoly.Inst
public import Mathri.Sin.F32.AnyMode.RowDir
public import Mathri.IR.RnDir
import Mathri.Sin.F32.CR.RowCert

@[expose] public section

namespace Mathri.Sin.F32.CR.RowInst

open Mathri Mathri.IR Mathri.TMD Mathri.Sin Mathri.Sin.Row

set_option maxRecDepth 100000 in
private theorem hard : scHardOK false sinfHard = true := by decide +kernel

/-- `mathri_sinf_cr`: the row kernel to nearest-even, and in the other modes its directed version. -/
def sinf_fn : Fn1 :=
  Fn1.rnDir "mathri_sinf_cr" (scIR false CellPoly.Inst.sinf_fn "sinf_cr_slow")
    (dirIR false CellPoly.Data.E CellPoly.Data.H CellPoly.Inst.sinf_fn "sinf_cr_slow")

/-- **`mathri_sinf_cr` is correctly rounded in every rounding mode.** -/
theorem sinf_spec (m : Mode) : SinSpec32RM m (sinf_fn.runM m) := by
  by_cases h : m = .nearest
  · subst h
    have e : sinf_fn.runM .nearest = scFn false CellPoly.Inst.sinf_fn.run :=
      funext fun x => (sinf_fn.runM_nearest x).trans (scIR_eval _ _ _ x)
    rw [e]
    exact sinSpecRM_of_CR CellPoly.Gen.ok (scFn_sin CellPoly.Inst.sinf_cr.sound sinf_tmd hard)
  · rw [sinf_fn, Fn1.rnDir_runM _ _ _ h, dirIR_runM m false CellPoly.Gen.hashOK]
    exact dirF_sin CellPoly.Gen.ok CellPoly.Gen.cell m (RowCert.ok h) (CellPoly.Inst.sinf_spec m)

/-- `mathri_sinf_cr` in round-to-nearest, as the family promises (`Mathri.Sin.sinf`). -/
def sinf_cr : CertifiedSinCR where
  fn := sinf_fn
  theorem_ := "Mathri.Sin.F32.CR.RowInst.sinf_spec"
  sound := (funext sinf_fn.runM_nearest : sinf_fn.runM .nearest = sinf_fn.run) ▸
    sinSpecCR_of_RM (sinf_spec .nearest)

end Mathri.Sin.F32.CR.RowInst
