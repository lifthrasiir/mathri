/-
`mathri_log2p1_cr`: correctly rounded in round-to-nearest under the axiom `Mathri.TMD.log2p1_tmd`
(`Mathri.Log2p1.lpCRF_cr`), on the kernel and accurate data of the binary64 `log2`
(`Mathri.Log2.F64.Inst`, `Mathri.Log2.F64.Data`): with FMA (`certified`, log2's kernel), and its
FMA-free variant under the same name (`noFma`, log2's kernel with Dekker's products). The accurate
paths are word programs on that data, the table checked once more (`tabOK`).
-/
module

public import Mathri.Log2p1.F64.CR.Spec
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Log2p1.F64.CR.Inst

open Mathri.Log2p1 Mathri.Log2.F64.Data

set_option maxRecDepth 100000 in
/-- The table of `log2`'s accurate path is within `2^-8 - 2^-16` of its cells. -/
theorem tabOK : lpTabOK D = true := by decide +kernel

/-- The correctly rounded function, with FMA. -/
def certified : CertifiedLog2p1CR where
  fn := lpCRFn false W D "mathri_log2p1_cr"
  theorem_ := "Mathri.Log2p1.F64.CR.Inst.certified"
  sound := by
    rw [show (lpCRFn false W D "mathri_log2p1_cr").run = lpCRF false W D from
      funext (lpCRFn_run false W D _)]
    exact lpCRF_cr false Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK
      Mathri.Log2.F64.Inst.linOK tabOK

/-- The FMA-free variant. -/
def noFma : CertifiedLog2p1CR where
  fn := lpCRFn true W D "mathri_log2p1_cr"
  theorem_ := "Mathri.Log2p1.F64.CR.Inst.noFma"
  sound := by
    rw [show (lpCRFn true W D "mathri_log2p1_cr").run = lpCRF true W D from
      funext (lpCRFn_run true W D _)]
    exact lpCRF_cr true Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK
      Mathri.Log2.F64.Inst.linOK tabOK

end Mathri.Log2p1.F64.CR.Inst
