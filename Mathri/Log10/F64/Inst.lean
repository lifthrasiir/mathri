/-
The binary64 `log10` (`Mathri.Log10.F64.Fn`): `mathri_log10_p0`, faithful with no axiom
(`Mathri.Log10.F64.P0.Fn`), and `mathri_log10_cr`, correctly rounded under the axiom
`Mathri.TMD.log10_tmd`, each with its FMA-free variant (`Mathri.Log10.F64.P0.NoFma`,
`Mathri.Log10.F64.CR.NoFma`).

The kernels of both paths are the binary64 `log2`'s, with its checked data
(`Mathri.Log2.F64.Inst`, `Mathri.Log2.F64.Data`).
-/
module

public import Mathri.Log10.F64.CR.LinAcc
public import Mathri.Log10.F64.P0.Fn
public import Mathri.Log2.F64.Inst
public import Mathri.Log10.F64.CR.NoFma
public import Mathri.Log10.F64.P0.NoFma

@[expose] public section

namespace Mathri.Log10.F64.Inst

open Mathri.Log10 Mathri.Log2 Mathri.Log2.F64.Data

/-- The faithful function. -/
def p0 : CertifiedLog10 where
  fn := lgpFn W "mathri_log10_p0"
  p := 0
  theorem_ := "Mathri.Log10.F64.Inst.p0"
  sound := lgpFn_faithful Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst _

/-- The FMA-free variant of the faithful function: the kernel and the product by `log10 2` without
FMA. -/
def p0NoFma : CertifiedLog10 where
  fn := lgnFn W "mathri_log10_p0"
  p := 0
  theorem_ := "Mathri.Log10.F64.Inst.p0NoFma"
  sound := lgnFn_faithful Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst _

/-- The correctly rounded function. -/
def cr : CertifiedLog10CR where
  fn := lgCRFn W (lgAccCall D) "mathri_log10_cr"
  theorem_ := "Mathri.Log10.F64.Inst.cr"
  sound := lgCRFn_spec Mathri.Log2.F64.Inst.inst (lgAccCall_ir D)
    (lgAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK) _

/-- The FMA-free variant of the correctly rounded function: the kernel and the product by
`log10 2` without FMA, and a wider test. -/
def crNoFma : CertifiedLog10CR where
  fn := lgnCRFn W (lgAccCall D) "mathri_log10_cr"
  theorem_ := "Mathri.Log10.F64.Inst.crNoFma"
  sound := lgnCRFn_spec Mathri.Log2.F64.Inst.inst (lgAccCall_ir D)
    (lgAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK) _

end Mathri.Log10.F64.Inst
