/-
`mathri_log10f_p17`, the binary32 `log10` within 2^17 ulp with no axiom (`Mathri.Log10.lgsFn_spec`):
`mathri_log2f_p16` (`Mathri.Log2.F32.P16.Gen`) times `RN(log10 2)`, in binary32. `p17NoFma`: the same
on the FMA-free `mathri_log2f_p16`.
-/
module

public import Mathri.Log10.F32.PnFn
public import Mathri.Log2.F32.P16.Gen

@[expose] public section

namespace Mathri.Log10.F32.P17.Gen

open Mathri.Log10

/-- The program with FMA. -/
def fn : Mathri.IR.Fn1 := lgsFn Log2.F32.P16.Gen.p16.fn "mathri_log10f_p17"

/-- **Within `2^17` ulp in every rounding mode**: printed without the guard (`Mathri.Registry.anyModes32`). -/
theorem any (m : Mathri.IR.Mode) : Log10Spec32 (fn.runM m) 17 :=
  lgsFn_specM m (N := 16) (by norm_num) (by norm_num) (Log2.F32.P16.Gen.any m) _

/-- Within `2^17` ulp. -/
def p17 : CertifiedLog10f where
  fn := fn
  p := 17
  theorem_ := "Mathri.Log10.F32.P17.Gen.p17"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ any .nearest

/-- The program of the SPMD versions, which do without the test of `x = 1`: in round-to-nearest. -/
def p17V : CertifiedLog10f where
  fn := lgsFn Log2.F32.P16.Gen.p16V.fn "mathri_log10f_p17"
  p := 17
  theorem_ := "Mathri.Log10.F32.P17.Gen.p17V"
  sound := lgsFn_spec (N := 16) (by norm_num) (by norm_num) Log2.F32.P16.Gen.p16V.sound _

/-- Within `2^17` ulp, without FMA. -/
def p17NoFma : CertifiedLog10f where
  fn := lgsFn Log2.F32.P16.Gen.p16NoFma.fn "mathri_log10f_p17"
  p := 17
  theorem_ := "Mathri.Log10.F32.P17.Gen.p17NoFma"
  sound := lgsFn_spec (N := 16) (by norm_num) (by norm_num) Log2.F32.P16.Gen.p16NoFma.sound _

end Mathri.Log10.F32.P17.Gen
