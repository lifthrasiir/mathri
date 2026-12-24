/-
The correctly rounded binary64 `compoundn`: `mathri_compoundn_cr`
(`Mathri.Compoundn.compoundnCR_spec`), with FMA and without, on the kernels of `log2_cr` and `exp2`,
the accurate path of `Mathri.Pow.F64.CR.AccData` and the mid path on `Mathri.Log2.F64.Dd.Data` (its
FMA-free twin without FMA). A run that does not fail is correct with no axiom; that no run with `1 +
x` a binary64 and `-180 ≤ n ≤ 13113` fails rests on `Mathri.TMD.pow_tmd`. Its directed modes test
for overflow with `compoundn_over` (`Mathri.Compoundn.certifiedOver`, on `Mathri.TMD.pow_in_tmd` and
`Mathri.TMD.compoundn_over_tmd`).
-/
module

public import Mathri.Compoundn.F64.CR.Spec
public import Mathri.Compoundn.F64.CR.Over
public import Mathri.Pow.F64.CR.Inst
public import Mathri.Log2.F64.Dd.Cert

@[expose] public section

namespace Mathri.Compoundn.F64.CR.Inst

open Mathri.Compoundn Mathri.IR
open Mathri.Pow.F64.CR.Inst (lin rn)

/-- The name of the core: `compoundn_core_cr`, or `compoundn_core_cr_nofma`. -/
def coreName (nf : Bool) : String :=
  if nf then "compoundn_core_cr_nofma" else "compoundn_core_cr"

/-- `mathri_compoundn_cr`, with or without FMA. -/
def compoundnCR (nf : Bool) (thm : String) : CertifiedCompoundnCR where
  fn := ⟨"mathri_compoundn_cr", compoundnCRIR nf (coreName nf) Mathri.Pow.F64.CR.AccData.D
      Mathri.Log2.F64.Data.W
    Mathri.Exp2.F64.Data.W Mathri.Log2.F64.Dd.Data.Q⟩
  theorem_ := thm
  sound := compoundnCR_spec Mathri.Log2.F64.Inst.inst Mathri.Exp2.F64.Inst.inst
      Mathri.Log2.F64.Inst.accOK
    Mathri.Pow.F64.CR.AccData.ok rn lin Mathri.Log2.ddTab_ok Mathri.Log2.ddQ_ok
    (coreName nf)

/-- `mathri_compoundn_cr` with FMA. -/
def compoundn_cr : CertifiedCompoundnCR := compoundnCR false
    "Mathri.Compoundn.F64.CR.Inst.compoundn_cr"

/-- `mathri_compoundn_cr` without FMA. -/
def compoundn_crNoFma : CertifiedCompoundnCR :=
  compoundnCR true "Mathri.Compoundn.F64.CR.Inst.compoundn_crNoFma"

/-- `compoundn_over`, the overflow test of the directed modes of `mathri_compoundn_cr`. -/
def compoundn_over : CertifiedCompoundnOver :=
  certifiedOver Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Pow.F64.CR.AccData.ok
    rn lin

end Mathri.Compoundn.F64.CR.Inst
