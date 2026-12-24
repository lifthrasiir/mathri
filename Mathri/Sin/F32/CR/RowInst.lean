/-
`mathri_sinf_cr` on targets with FMA, for every rounding mode (docs/sinf.md): the row kernel
(`Mathri.Sin.F32.CR.RowFn`) in round-to-nearest-even for `2^-12 ≤ |x| < 2^10`, and the program of
`Mathri.Sin.F32.CR.CellPoly.Inst` in its slow path and in the other modes. It keeps `SinSpec32RM m` in
every mode `m`, under the axioms of that program, `Mathri.TMD.sinf_tmd` and `Mathri.TMD.sinf_cell`.
-/
module

public import Mathri.Sin.F32.CR.RowFn
public import Mathri.Sin.F32.CR.CellPoly.Inst

@[expose] public section

namespace Mathri.Sin.F32.CR.RowInst

open Mathri Mathri.IR Mathri.TMD Mathri.Sin Mathri.Sin.Row

set_option maxRecDepth 100000 in
private theorem hard : scHardOK false sinfHard = true := by decide +kernel

/-- `mathri_sinf_cr`: the row kernel to nearest-even. -/
def sinf_fn : Fn1 :=
  Fn1.fastRn "mathri_sinf_cr" "sinf_cr_slow" (scIR false CellPoly.Inst.sinf_fn "sinf_cr_slow")
    CellPoly.Inst.sinf_fn

/-- **`mathri_sinf_cr` is correctly rounded in every rounding mode.** -/
theorem sinf_spec (m : Mode) : SinSpec32RM m (sinf_fn.runM m) := by
  by_cases h : m = .nearest
  · subst h
    have e : sinf_fn.runM .nearest = scFn false CellPoly.Inst.sinf_fn.run :=
      funext fun x => (sinf_fn.runM_nearest x).trans (scIR_eval _ _ _ x)
    rw [e]
    exact sinSpecRM_of_CR CellPoly.Gen.ok (scFn_sin CellPoly.Inst.sinf_cr.sound sinf_tmd hard)
  · have e : sinf_fn.runM m = CellPoly.Inst.sinf_fn.runM m :=
      funext fun x => Fn1.fastRn_runM _ _ h _ _ x
    rw [e]
    exact CellPoly.Inst.sinf_spec m

/-- `mathri_sinf_cr` in round-to-nearest, as the family promises (`Mathri.Sin.sinf`). -/
def sinf_cr : CertifiedSinCR where
  fn := sinf_fn
  theorem_ := "Mathri.Sin.F32.CR.RowInst.sinf_spec"
  sound := (funext sinf_fn.runM_nearest : sinf_fn.runM .nearest = sinf_fn.run) ▸
    sinSpecCR_of_RM (sinf_spec .nearest)

end Mathri.Sin.F32.CR.RowInst
