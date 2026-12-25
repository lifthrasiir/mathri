/-
The program of `mathri_log2_in` without a fast path (`full`), the enclosure of the binary64 `log2` under the axiom `Mathri.TMD.log2_in_tmd`
(`Mathri.Log2.l64InFn_spec`): the kernel and the data of `mathri_log2_cr` (`Mathri.Log2.F64.Inst`),
the accurate path with the truncating output (`log2_accurate_in`), with FMA, and without (`inNoFma`:
the kernel with Dekker's products, `Mathri.Log2.l64dKer`, as in `cr`'s FMA-free variant).
-/
module

public import Mathri.Log2.F64.Inst
public import Mathri.Log2.F64.IN.Spec
public import Mathri.Log2.F64.IN.LinAcc

@[expose] public section

namespace Mathri.Log2.F64.IN.Inst

open Mathri.Log2 Mathri.F64 Mathri.Log2.F64.Data Mathri.Log2.F64.Inst

set_option maxRecDepth 100000 in
theorem accIn : L64InAccSpec (accInF D) := fun _ hx hpos hp2 =>
  accInCall_spec inst accOK linOK Mathri.TMD.log2_in_tmd hx hpos hp2

/-- The enclosure: the slow path of `mathri_log2_in` with FMA (`Mathri.Log2.F64.IN.Gen`). -/
def full : CertifiedLog2In where
  fn := l64InFn false W (accInCall D) "mathri_log2_in"
  theorem_ := "Mathri.Log2.F64.IN.Inst.full"
  sound := l64InFn_spec false inst (accInCall_ir D) accIn _

/-- The FMA-free variant: the kernel with Dekker's products. -/
def inNoFma : CertifiedLog2In where
  fn := l64InFn true W (accInCall D) "mathri_log2_in"
  theorem_ := "Mathri.Log2.F64.IN.Inst.inNoFma"
  sound := l64InFn_spec true inst (accInCall_ir D) accIn _

end Mathri.Log2.F64.IN.Inst
