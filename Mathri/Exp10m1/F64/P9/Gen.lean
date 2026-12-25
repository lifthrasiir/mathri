/-
`mathri_exp10m1_p9`: within 2^9 ulp in round-to-nearest with no axiom: one pass in plain
binary64, `Mathri.Exp10m1.ker910` with FMA and `Mathri.Exp10m1.ker9N10` without, with a whole faithful `exp10m1` as the cold path outside its range.
-/
module

public import Mathri.Exp10m1.F64.P0.Gen
public import Mathri.Exp10m1.F64.P9.Ker
public import Mathri.Exp10m1.F64.P9.NoFma.Ker
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Expm1.F64.P9.Tail

@[expose] public section

namespace Mathri.Exp10m1.F64.P9.Gen

open Mathri.Exp10m1 Mathri.Expm1

/-- `mathri_exp10m1_p9`: within 2^9 ulp. -/
def certified : CertifiedExp10m1 where
  fn := m1PFn (ker910 Mathri.Exp2.F64.CR.QuickData.T512) quick10mLoP9 quick10mHiP9
    Mathri.Exp10m1.F64.P0.Gen.full.fn "exp10m1_p0_full" "mathri_exp10m1_p9"
  p := 9
  theorem_ := "Mathri.Exp10m1.F64.P9.Gen.certified"
  sound := quick10mP9_spec Mathri.Exp2.F64.CR.QuickData.tabOK Mathri.Expm1.F64.P9.Tail.tail512
    Mathri.Exp10m1.F64.P0.Gen.full.sound _ _

/-- `mathri_exp10m1_p9` without FMA: within 2^9 ulp. -/
def noFma : CertifiedExp10m1 where
  fn := m1PnFn (ker9N10 Mathri.Exp2.F64.CR.QuickData.T512) quick10mLoP9 quick10mNHiP9
    Mathri.Exp10m1.F64.P0.Gen.fullNoFma.fn "exp10m1_p0_full" "mathri_exp10m1_p9"
  p := 9
  theorem_ := "Mathri.Exp10m1.F64.P9.Gen.noFma"
  sound := quick10mNP9_spec Mathri.Exp2.F64.CR.QuickData.tabOK Mathri.Expm1.F64.P9.Tail.tail512
    Mathri.Exp10m1.F64.P0.Gen.fullNoFma.sound _ _

end Mathri.Exp10m1.F64.P9.Gen
