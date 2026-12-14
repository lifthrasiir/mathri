/-
The binary64 `log` (`Mathri.Log.F64.Fn`): `mathri_log_p0`, faithful with no axiom
(`Mathri.Log.F64.P0.Fn`), and `mathri_log_cr`, correctly rounded under the axiom
`Mathri.TMD.log_tmd`, each with its FMA-free variant (`Mathri.Log.F64.P0.NoFma`,
`Mathri.Log.F64.CR.NoFma`).

The kernels of both paths are the binary64 `log2`'s, with its checked data
(`Mathri.Log2.F64.Inst`, `Mathri.Log2.F64.Data`).
-/
module

public import Mathri.Log.F64.CR.LinAcc
public import Mathri.Log.F64.P0.Fn
public import Mathri.Log2.F64.Inst
public import Mathri.Log.F64.CR.NoFma
public import Mathri.Log.F64.P0.NoFma

@[expose] public section

namespace Mathri.Log.F64.Inst

open Mathri.Log Mathri.Log2 Mathri.Log2.F64.Data

/-- The faithful function. -/
def p0 : CertifiedLog where
  fn := lnpFn W "mathri_log_p0"
  p := 0
  theorem_ := "Mathri.Log.F64.Inst.p0"
  sound := lnpFn_faithful Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst _

/-- The FMA-free variant of the faithful function: the kernel and the product by `log 2` without
FMA. -/
def p0NoFma : CertifiedLog where
  fn := lnnFn W "mathri_log_p0"
  p := 0
  theorem_ := "Mathri.Log.F64.Inst.p0NoFma"
  sound := lnnFn_faithful Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst _

/-- The correctly rounded function. -/
def cr : CertifiedLogCR where
  fn := lnCRFn W (lnAccCall D) "mathri_log_cr"
  theorem_ := "Mathri.Log.F64.Inst.cr"
  sound := lnCRFn_spec Mathri.Log2.F64.Inst.inst (lnAccCall_ir D)
    (lnAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK) _

/-- The FMA-free variant of the correctly rounded function: the kernel and the product by
`log 2` without FMA, and a wider test. -/
def crNoFma : CertifiedLogCR where
  fn := lnnCRFn W (lnAccCall D) "mathri_log_cr"
  theorem_ := "Mathri.Log.F64.Inst.crNoFma"
  sound := lnnCRFn_spec Mathri.Log2.F64.Inst.inst (lnAccCall_ir D)
    (lnAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK) _

end Mathri.Log.F64.Inst
