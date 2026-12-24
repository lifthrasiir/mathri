/-
The correctly rounded binary64 `rootn`: `mathri_rootn_cr` (`Mathri.Rootn.rootnCR_spec`), with FMA
and without, on the kernels of `log2_cr` and `exp2`, the accurate path of
`Mathri.Pow.F64.CR.AccData` and the mid path on `Mathri.Log2.F64.Dd.Data` (its FMA-free twin
without FMA). No axiom.
-/
module

public import Mathri.Rootn.F64.CR.Spec
public import Mathri.Pow.F64.CR.Inst
public import Mathri.Log2.F64.Dd.Cert

@[expose] public section

namespace Mathri.Rootn.F64.CR.Inst

open Mathri.Rootn Mathri.IR
open Mathri.Pow.F64.CR.Inst (lin rn)

/-- The name of the core: `rootn_core_cr`, or `rootn_core_cr_nofma`. -/
def coreName (nf : Bool) : String :=
  if nf then "rootn_core_cr_nofma" else "rootn_core_cr"

/-- `mathri_rootn_cr`, with or without FMA. -/
def rootnCR (nf : Bool) (thm : String) : CertifiedRootnCR where
  fn := ⟨"mathri_rootn_cr", rootnCRIR nf (coreName nf) Mathri.Pow.F64.CR.AccData.D
      Mathri.Log2.F64.Data.W
    Mathri.Exp2.F64.Data.W Mathri.Log2.F64.Dd.Data.Q⟩
  theorem_ := thm
  sound := rootnCR_spec Mathri.Log2.F64.Inst.inst Mathri.Exp2.F64.Inst.inst
      Mathri.Log2.F64.Inst.accOK
    Mathri.Pow.F64.CR.AccData.ok rn lin Mathri.Log2.ddTab_ok Mathri.Log2.ddQ_ok
    (coreName nf)

/-- `mathri_rootn_cr` with FMA. -/
def rootn_cr : CertifiedRootnCR := rootnCR false "Mathri.Rootn.F64.CR.Inst.rootn_cr"

/-- `mathri_rootn_cr` without FMA. -/
def rootn_crNoFma : CertifiedRootnCR :=
  rootnCR true "Mathri.Rootn.F64.CR.Inst.rootn_crNoFma"

end Mathri.Rootn.F64.CR.Inst
