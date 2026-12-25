/-
`mathri_exp2m1_p9`: within 2^9 ulp in round-to-nearest with no axiom: one pass in plain
binary64, `Mathri.Exp2m1.ker92` with FMA and `Mathri.Exp2m1.ker9N2` without, with a whole faithful `exp2m1` as the cold path outside its range.
-/
module

public import Mathri.Exp2m1.F64.P0.Gen
public import Mathri.Exp2m1.F64.P9.Ker
public import Mathri.Exp2m1.F64.P9.NoFma.Ker
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Expm1.F64.P9.Tail

@[expose] public section

namespace Mathri.Exp2m1.F64.P9.Gen

open Mathri.Exp2m1 Mathri.Expm1

/-- `mathri_exp2m1_p9`: within 2^9 ulp. -/
def certified : CertifiedExp2m1 where
  fn := m1PFn (ker92 Mathri.Exp2.F64.CR.QuickData.C Mathri.Exp2.F64.CR.QuickData.T512) quick2LoP9 quick2HiP9
    Mathri.Exp2m1.F64.P0.Gen.full.fn "exp2m1_p0_full" "mathri_exp2m1_p9"
  p := 9
  theorem_ := "Mathri.Exp2m1.F64.P9.Gen.certified"
  sound := quick2P9_spec Mathri.Exp2.F64.CR.QuickData.inst Mathri.Expm1.F64.P9.Tail.tail512
    Mathri.Exp2m1.F64.P0.Gen.full.sound _ _

/-- `mathri_exp2m1_p9` without FMA: within 2^9 ulp. -/
def noFma : CertifiedExp2m1 where
  fn := m1PnFn (ker9N2 Mathri.Exp2.F64.CR.QuickData.T512) quick2LoP9 quick2HiP9
    Mathri.Exp2m1.F64.P0.Gen.fullNoFma.fn "exp2m1_p0_full" "mathri_exp2m1_p9"
  p := 9
  theorem_ := "Mathri.Exp2m1.F64.P9.Gen.noFma"
  sound := quick2NP9_spec Mathri.Exp2.F64.CR.QuickData.tabOK Mathri.Expm1.F64.P9.Tail.tail512
    Mathri.Exp2m1.F64.P0.Gen.fullNoFma.sound _ _

end Mathri.Exp2m1.F64.P9.Gen
