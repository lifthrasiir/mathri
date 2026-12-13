/-
`mathri_log2_in`, the enclosure of the binary64 `log2` under the axiom `Mathri.TMD.log2_in_tmd`
(`Mathri.Log2.l64InFn_spec`): the kernel and the data of `mathri_log2_cr` (`Mathri.Log2.F64.Inst`),
the accurate path with the truncating output (`log2_accurate_in`), with FMA, and without (`inNoFma`:
the accurate path alone off the powers of two, as in `cr`'s FMA-free variant).
-/
module

public import Mathri.Log2.F64.Inst
public import Mathri.Log2.F64.IN.Spec
public import Mathri.Log2.F64.IN.LinAcc

@[expose] public section

namespace Mathri.Log2.F64.IN.Gen

open Mathri.Log2 Mathri.F64 Mathri.Log2.F64.Data Mathri.Log2.F64.Inst

set_option maxRecDepth 100000 in
theorem accIn : L64InAccSpec (accInF D) := fun _ hx hpos hp2 =>
  accInCall_spec inst accOK linOK Mathri.TMD.log2_in_tmd hx hpos hp2

/-- The enclosure. -/
def certified : CertifiedLog2In where
  fn := l64InFn false W (accInCall D) "mathri_log2_in"
  theorem_ := "Mathri.Log2.F64.IN.Gen.certified"
  sound := l64InFn_spec false inst (accInCall_ir D) accIn _

/-- The FMA-free variant: the accurate path alone off the powers of two. -/
def inNoFma : CertifiedLog2In where
  fn := l64InFn true W (accInCall D) "mathri_log2_in"
  theorem_ := "Mathri.Log2.F64.IN.Gen.inNoFma"
  sound := l64InFn_spec true inst (accInCall_ir D) accIn _

end Mathri.Log2.F64.IN.Gen
