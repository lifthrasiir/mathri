/-
`mathri_log2p1_in`: an interval `[lo, hi]` around `log2(1 + x)` with no binary64 strictly between
(`Mathri.Log2p1.lpInF_spec`), under the axiom `Mathri.TMD.log2p1_in_tmd`, on the kernel and accurate
data of the binary64 `log2` (`Mathri.Log2.F64.Inst`, `Mathri.Log2.F64.Data`) and `cr`'s table check
(`Mathri.Log2p1.F64.CR.Inst.tabOK`): with FMA (`certified`) and its FMA-free variant under the same
name (`noFma`). It serves `log2p1_cr` in the directed rounding modes.
-/
module

public import Mathri.Log2p1.F64.IN.Spec
public import Mathri.Log2p1.F64.CR.Inst

@[expose] public section

namespace Mathri.Log2p1.F64.IN.Inst

open Mathri.Log2p1 Mathri.Log2.F64.Data

/-- The interval function, with FMA. -/
def certified : CertifiedLog2p1In where
  fn := lpInFn false W D "mathri_log2p1_in"
  theorem_ := "Mathri.Log2p1.F64.IN.Inst.certified"
  sound := lpInFn_spec false Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK
    Mathri.Log2.F64.Inst.linOK Mathri.Log2p1.F64.CR.Inst.tabOK _

/-- The FMA-free variant. -/
def noFma : CertifiedLog2p1In where
  fn := lpInFn true W D "mathri_log2p1_in"
  theorem_ := "Mathri.Log2p1.F64.IN.Inst.noFma"
  sound := lpInFn_spec true Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK
    Mathri.Log2.F64.Inst.linOK Mathri.Log2p1.F64.CR.Inst.tabOK _

end Mathri.Log2p1.F64.IN.Inst
