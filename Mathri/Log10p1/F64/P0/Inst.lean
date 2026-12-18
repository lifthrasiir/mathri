/-
`mathri_log10p1_p0`: faithful with no axiom, on the kernel data of the binary64 `log2`
(`Mathri.Log2.F64.Inst`, `Mathri.Log2.F64.Data`): with FMA (`log10p1_p0`) on the kernel of
`log2_p0` (`Mathri.Log10p1.p0P_faithful`), and its FMA-free variant (`log10p1_p0NoFma`,
`Mathri.Log10p1.p0F_faithful`, on `cr`'s kernel with Dekker's products in place of the
FMAs). Both run in round-to-nearest.
-/
module

public import Mathri.Log10p1.F64.P0.Spec
public import Mathri.Log10p1.F64.P0.Main
public import Mathri.Log10p1.Promise
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Log10p1.F64.P0.Inst

open Mathri.Log10p1 Mathri.Log2.F64.Data

def log10p1_p0 : CertifiedLog10p1 where
  fn := p0PFn W "mathri_log10p1_p0"
  p := 0
  theorem_ := "Mathri.Log10p1.F64.P0.Inst.log10p1_p0"
  sound := by
    rw [show (p0PFn W "mathri_log10p1_p0").run = p0P W from funext (p0PFn_run W _)]
    exact p0P_faithful Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst

def log10p1_p0NoFma : CertifiedLog10p1 where
  fn := p0Fn true W "mathri_log10p1_p0"
  p := 0
  theorem_ := "Mathri.Log10p1.F64.P0.Inst.log10p1_p0NoFma"
  sound := by
    rw [show (p0Fn true W "mathri_log10p1_p0").run = p0F true W from
      funext (p0Fn_run true W _)]
    exact p0F_faithful true Mathri.Log2.F64.Inst.inst

end Mathri.Log10p1.F64.P0.Inst
