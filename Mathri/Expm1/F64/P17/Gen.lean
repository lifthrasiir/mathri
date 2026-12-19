/-
`mathri_expm1_p17`: within 2^17 ulp in round-to-nearest with no axiom, `mathri_expm1_p0` below
`17·2^-11` in magnitude and `mathri_exp_p9(x) - 1` elsewhere (`Mathri.Expm1.em1PnFn_spec`), with
FMA only (`mathri_exp_p9` has no FMA-free program).
-/
module

public import Mathri.Expm1.F64.PnFn
public import Mathri.Expm1.F64.P0.Gen
public import Mathri.Exp.F64.P9.Gen

@[expose] public section

namespace Mathri.Expm1.F64.P17.Gen

open Mathri.Expm1

/-- `mathri_expm1_p17`: within 2^17 ulp. -/
def certified : CertifiedExpm1 where
  fn := em1PnFn Mathri.Expm1.F64.P0.Gen.certified.fn.body Mathri.Exp.F64.P9.Gen.certified.fn.body
    "mathri_expm1_p17"
  p := 17
  theorem_ := "Mathri.Expm1.F64.P17.Gen.certified"
  sound := em1PnFn_spec (p := 9) (by norm_num) Mathri.Expm1.F64.P0.Gen.certified.sound
    Mathri.Exp.F64.P9.Gen.certified.sound (by norm_num) (by norm_num) _

end Mathri.Expm1.F64.P17.Gen
