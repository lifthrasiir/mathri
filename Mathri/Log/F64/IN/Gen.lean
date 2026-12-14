/-
`mathri_log_in`, the enclosure of the binary64 `log` under the axiom `Mathri.TMD.log_in_tmd`
(`Mathri.Log.lnInFn_spec`): the kernel and the data of `mathri_log_cr` (`Mathri.Log2.F64.Inst`),
the accurate path with the truncating output (`log_accurate_in`), with FMA, and without (`inNoFma`:
log2's kernel and the product by `log 2` without FMA, as in `cr`'s FMA-free variant).
-/
module

public import Mathri.Log.F64.Inst
public import Mathri.Log.F64.IN.Spec
public import Mathri.Log.F64.IN.LinAcc

@[expose] public section

namespace Mathri.Log.F64.IN.Gen

open Mathri.Log Mathri.Log2 Mathri.F64 Mathri.Log2.F64.Data Mathri.Log2.F64.Inst

set_option maxRecDepth 100000 in
theorem accIn : LnInAccSpec (lnAccInF D) := fun _ hx hpos h1 =>
  lnAccInCall_spec inst accOK linOK Mathri.TMD.log_in_tmd hx hpos h1

/-- The enclosure. -/
def certified : CertifiedLogIn where
  fn := lnInFn false W (lnAccInCall D) "mathri_log_in"
  theorem_ := "Mathri.Log.F64.IN.Gen.certified"
  sound := lnInFn_spec false inst (lnAccInCall_ir D) accIn _

/-- The FMA-free variant: the kernel and the product by `log 2` without FMA. -/
def inNoFma : CertifiedLogIn where
  fn := lnInFn true W (lnAccInCall D) "mathri_log_in"
  theorem_ := "Mathri.Log.F64.IN.Gen.inNoFma"
  sound := lnInFn_spec true inst (lnAccInCall_ir D) accIn _

end Mathri.Log.F64.IN.Gen
