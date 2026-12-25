/-
The program of `mathri_log10_in` without a fast path (`full`), the enclosure of the binary64 `log10` under the axiom `Mathri.TMD.log10_in_tmd`
(`Mathri.Log10.lgInFn_spec`): the kernel and the data of `mathri_log10_cr` (`Mathri.Log2.F64.Inst`),
the powers of ten from a table, the accurate path with the truncating output (`log10_accurate_in`),
with FMA, and without (`inNoFma`: log2's kernel and the product by `log10 2` without FMA, as in
`cr`'s FMA-free variant).
-/
module

public import Mathri.Log2.F64.Inst
public import Mathri.Log10.F64.IN.Spec
public import Mathri.Log10.F64.IN.LinAcc

@[expose] public section

namespace Mathri.Log10.F64.IN.Inst

open Mathri.Log10 Mathri.Log2 Mathri.F64 Mathri.Log2.F64.Data Mathri.Log2.F64.Inst

theorem accIn : LgInAccSpec (lgAccInF D) := fun _ hx hpos h1 =>
  lgAccInCall_spec inst accOK linOK Mathri.TMD.log10_in_tmd hx hpos h1

/-- The enclosure: the slow path of `mathri_log10_in` with FMA (`Mathri.Log10.F64.IN.Gen`). -/
def full : CertifiedLog10In where
  fn := lgInFn false W (lgAccInCall D) "mathri_log10_in"
  theorem_ := "Mathri.Log10.F64.IN.Inst.full"
  sound := lgInFn_spec false inst (lgAccInCall_ir D) accIn _

/-- The FMA-free variant: the kernel and the product by `log10 2` without FMA. -/
def inNoFma : CertifiedLog10In where
  fn := lgInFn true W (lgAccInCall D) "mathri_log10_in"
  theorem_ := "Mathri.Log10.F64.IN.Inst.inNoFma"
  sound := lgInFn_spec true inst (lgAccInCall_ir D) accIn _

end Mathri.Log10.F64.IN.Inst
