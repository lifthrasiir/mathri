/-
`mathri_tanf_cr` for every rounding mode (docs/tanf.md): the program `_cr` of `Mathri.Tan.F32.Inst`
in round-to-nearest-even, the CellPoly program (`Mathri.Tan.F32.CR.CellPoly.Gen`) in the other modes,
one MathriIR program (`Mathri.F32.dualFn`). It keeps `TanSpec32RM m` in every mode `m`, under two
axioms: the program `_cr`'s `Mathri.TMD.tanf_tmd` and the CellPoly program's `Mathri.TMD.tanf_cell`,
both proved in `MathriTMD`. Its SPMD versions run the CellPoly program alone in every mode
(`Mathri.Tan.F32.CR.CellPoly.Gen.cr`), faster there.
-/
module

public import Mathri.Tan.F32.CR.CellPoly.Gen
public import Mathri.Tan.F32.Inst
public import Mathri.F32.Dual

@[expose] public section

namespace Mathri.Tan.F32.CR.CellPoly.Inst

open Mathri Mathri.Tan

/-- `mathri_tanf_cr`: the program `_cr` to nearest-even, the CellPoly program otherwise. -/
def tanf_fn : Mathri.IR.Fn1 :=
  F32.dualFn "mathri_tanf_cr" Mathri.Tan.F32.Inst.cr.fn Gen.fn

/-- **`mathri_tanf_cr` is correctly rounded in every rounding mode.** -/
theorem tanf_spec (m : Mathri.IR.Mode) : TanSpec32RM m (tanf_fn.runM m) :=
  F32.dualFn_spec TanSpec32RM _ (tanSpecRM_of_CR Gen.ok Mathri.Tan.F32.Inst.cr.sound)
    (fun m _ => Gen.spec m) m

/-- `mathri_tanf_cr` in round-to-nearest, as the family promises (`Mathri.Tan.tanf`). -/
def tanf_cr : CertifiedTanCR where
  fn := tanf_fn
  theorem_ := "Mathri.Tan.F32.CR.CellPoly.Inst.tanf_spec"
  sound := (funext tanf_fn.runM_nearest : tanf_fn.runM .nearest = tanf_fn.run) ▸
    tanSpecCR_of_RM Gen.ok (tanf_spec .nearest)

end Mathri.Tan.F32.CR.CellPoly.Inst
