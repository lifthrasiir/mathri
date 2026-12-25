/-
`mathri_expm1_p9`: within 2^9 ulp in round-to-nearest with no axiom. With FMA (`certified`) one pass in
plain binary64, `Mathri.Expm1.ker9E`, with a whole faithful `expm1` as the cold path below `2^-54` and
from `620` up in magnitude. Without (`noFma`) `mathri_expm1_p0` below `17·2^-11` in magnitude and
`mathri_exp_p1(x) - 1` elsewhere (`Mathri.Expm1.em1PnFn_spec`), the FMA-free programs of both.
-/
module

public import Mathri.Expm1.F64.P9.Ker
public import Mathri.Expm1.F64.P9.Tail
public import Mathri.Expm1.F64.PnFn
public import Mathri.Expm1.F64.P0.Gen
public import Mathri.Exp.F64.Inst

@[expose] public section

namespace Mathri.Expm1.F64.P9.Gen

open Mathri.Expm1

/-- `mathri_expm1_p9`: within 2^9 ulp. -/
def certified : CertifiedExpm1 where
  fn := m1PFn (ker9E Mathri.Exp2.F64.CR.QuickData.T512) quickMLoP9 quickMHiP9
    Mathri.Expm1.F64.P0.Gen.full.fn "expm1_p0_full" "mathri_expm1_p9"
  p := 9
  theorem_ := "Mathri.Expm1.F64.P9.Gen.certified"
  sound := quickMP9_spec Mathri.Exp2.F64.CR.QuickData.tabOK Mathri.Expm1.F64.P9.Tail.tail512
    Mathri.Expm1.F64.P0.Gen.full.sound _ _

/-- `mathri_expm1_p9` without FMA: within 2^9 ulp. -/
def noFma : CertifiedExpm1 where
  fn := em1PnFn Mathri.Expm1.F64.P0.Gen.noFma.fn.body Mathri.Exp.F64.Inst.p1NoFma.fn.body
    "mathri_expm1_p9"
  p := 9
  theorem_ := "Mathri.Expm1.F64.P9.Gen.noFma"
  sound := em1PnFn_spec (p := 1) (by norm_num) Mathri.Expm1.F64.P0.Gen.noFma.sound
    Mathri.Exp.F64.Inst.p1NoFma.sound (by norm_num) (by norm_num) _

end Mathri.Expm1.F64.P9.Gen
