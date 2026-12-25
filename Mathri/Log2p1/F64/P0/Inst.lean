/-
`mathri_log2p1_p0`: faithful with no axiom (`Mathri.Log2p1.lp0F_faithful`), on the kernel data of
the binary64 `log2` (`Mathri.Log2.F64.Inst`, `Mathri.Log2.F64.Data`): with FMA (`certified`, the
kernel of `log2_p0`), and its FMA-free variant under the same name (`noFma`, the kernel of the
FMA-free `log2_p0`), a program of its own. Both run in round-to-nearest.
-/
module

public import Mathri.Log2p1.F64.P0.Spec
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Log2p1.F64.P0.Inst

open Mathri.Log2p1 Mathri.Log2.F64.Data

/-- The faithful function, with FMA. -/
def certified : CertifiedLog2p1 where
  fn := lp0Fn false W "mathri_log2p1_p0"
  p := 0
  theorem_ := "Mathri.Log2p1.F64.P0.Inst.certified"
  sound := by
    rw [show (lp0Fn false W "mathri_log2p1_p0").run = lp0F false W from
      funext (lp0Fn_run false W _)]
    exact lp0F_faithful false Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst

/-- The FMA-free variant. -/
def noFma : CertifiedLog2p1 where
  fn := lp0Fn true W "mathri_log2p1_p0"
  p := 0
  theorem_ := "Mathri.Log2p1.F64.P0.Inst.noFma"
  sound := by
    rw [show (lp0Fn true W "mathri_log2p1_p0").run = lp0F true W from
      funext (lp0Fn_run true W _)]
    exact lp0F_faithful true Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst

end Mathri.Log2p1.F64.P0.Inst
