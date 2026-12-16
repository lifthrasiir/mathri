/-
`mathri_cosf_cr` for every rounding mode (docs/cosf.md): the program `_cr` of
`Mathri.Cos.F32.CR.Gen` in round-to-nearest-even, the CellPoly program (`Mathri.Cos.F32.CR.CellPoly.Gen`)
in the other modes, one MathriIR program (`Mathri.F32.dualFn`). It keeps `CosSpec32RM m` in every
mode `m`, under two axioms: the program `_cr`'s `Mathri.TMD.cosf_tmd` and the CellPoly program's
`Mathri.TMD.cosf_cell`, both proved in `MathriTMD`. Its SPMD versions run the same dual.
-/
module

public import Mathri.Cos.F32.CR.CellPoly.Gen
public import Mathri.Cos.F32.CR.Gen
public import Mathri.F32.Dual

@[expose] public section

namespace Mathri.Cos.F32.CR.CellPoly.Inst

open Mathri Mathri.Sin Mathri.Cos

/-- `mathri_cosf_cr`: the program `_cr` to nearest-even, the CellPoly program otherwise. -/
def cosf_fn : Mathri.IR.Fn1 :=
  F32.dualFn "mathri_cosf_cr" Mathri.Cos.F32.CR.Gen.certified.fn Gen.fn

/-- **`mathri_cosf_cr` is correctly rounded in every rounding mode.** -/
theorem cosf_spec (m : Mathri.IR.Mode) : CosSpec32RM m (cosf_fn.runM m) :=
  F32.dualFn_spec CosSpec32RM _ (cosSpecRM_of_CR Gen.ok Mathri.Cos.F32.CR.Gen.certified.sound)
    (fun m _ => Gen.spec m) m

/-- `mathri_cosf_cr` in round-to-nearest, as the family promises (`Mathri.Cos.cosf`). -/
def cosf_cr : CertifiedCosCR where
  fn := cosf_fn
  theorem_ := "Mathri.Cos.F32.CR.CellPoly.Inst.cosf_spec"
  sound := (funext cosf_fn.runM_nearest : cosf_fn.runM .nearest = cosf_fn.run) ▸
    cosSpecCR_of_RM (cosf_spec .nearest)

end Mathri.Cos.F32.CR.CellPoly.Inst
