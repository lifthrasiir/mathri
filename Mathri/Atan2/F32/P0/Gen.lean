/-
`mathri_atan2f_p0`: faithful in every rounding mode with no axiom, with FMA (`certified`, `any`:
the core `Mathri.Atan.atKFmaIR`), and the FMA-free `mathri_atan2f_p0_any` (`noFma`, `noFma_any`:
the core `Mathri.Atan.atKIR`), which the FMA-free `atan2f` programs of round-to-nearest run in the
other modes (`Mathri.Atan2.F32.P0.NoFma`). Both have the core of `Mathri.Atan.F32.Data` and the
last rounding `Mathri.F32.rndBIR`: the conversion in round-to-nearest, on the words in the other
modes (`Mathri.Atan2.F32.P0.Spec`).
-/
module

public import Mathri.Atan2.F32.P0.Spec
public import Mathri.Atan.F32.Data

@[expose] public section

namespace Mathri.Atan2.F32.P0.Gen

open Mathri.Atan2 Mathri.Atan.F32.Data

/-- The faithful function with FMA, in every rounding mode. -/
def certified : CertifiedAtan2f where
  fn := atan2fFnFma W "mathri_atan2f_p0"
  p := 0
  theorem_ := "Mathri.Atan2.F32.P0.Gen.certified"
  sound := atan2f_rn (atan2fFnFma_p0 .nearest inst _)

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Atan2Spec32 (certified.fn.runM m) 0 :=
  atan2fFnFma_p0 m inst _

/-- The FMA-free program, in every rounding mode. -/
def noFma : CertifiedAtan2f where
  fn := atan2fFnB W "mathri_atan2f_p0_any"
  p := 0
  theorem_ := "Mathri.Atan2.F32.P0.Gen.noFma"
  sound := atan2f_rn (atan2fFnB_p0 .nearest inst _)

/-- `noFma` is faithful in every rounding mode. -/
theorem noFma_any (m : Mathri.IR.Mode) : Atan2Spec32 (noFma.fn.runM m) 0 :=
  atan2fFnB_p0 m inst _

end Mathri.Atan2.F32.P0.Gen
