/-
`mathri_sinf_cr` for every rounding mode (docs/sinf.md): the program `_cr` of
`Mathri.Sin.F32.CR.Gen` in round-to-nearest-even, the CellPoly program (`Mathri.Sin.F32.CR.CellPoly.Gen`)
in the other modes, one MathriIR program (`Mathri.F32.dualFn`). It keeps `SinSpec32RM m` in every
mode `m`, under two axioms: the program `_cr`'s `Mathri.TMD.sinf_tmd` and the CellPoly program's
`Mathri.TMD.sinf_cell`, both proved in `MathriTMD`. Its SPMD versions run the same dual.
-/
module

public import Mathri.Sin.F32.CR.CellPoly.Gen
public import Mathri.Sin.F32.CR.Gen
public import Mathri.F32.Dual

@[expose] public section

namespace Mathri.Sin.F32.CR.CellPoly.Inst

open Mathri Mathri.Sin

/-- `mathri_sinf_cr`: the program `_cr` to nearest-even, the CellPoly program otherwise. -/
def sinf_fn : Mathri.IR.Fn1 :=
  F32.dualFn "mathri_sinf_cr" Mathri.Sin.F32.CR.Gen.certified.fn Gen.fn

/-- **`mathri_sinf_cr` is correctly rounded in every rounding mode.** -/
theorem sinf_spec (m : Mathri.IR.Mode) : SinSpec32RM m (sinf_fn.runM m) :=
  F32.dualFn_spec SinSpec32RM _ (sinSpecRM_of_CR Gen.ok Mathri.Sin.F32.CR.Gen.certified.sound)
    (fun m _ => Gen.spec m) m

/-- `mathri_sinf_cr` in round-to-nearest, as the family promises (`Mathri.Sin.sinf`). -/
def sinf_cr : CertifiedSinCR where
  fn := sinf_fn
  theorem_ := "Mathri.Sin.F32.CR.CellPoly.Inst.sinf_spec"
  sound := (funext sinf_fn.runM_nearest : sinf_fn.runM .nearest = sinf_fn.run) ▸
    sinSpecCR_of_RM (sinf_spec .nearest)

end Mathri.Sin.F32.CR.CellPoly.Inst
