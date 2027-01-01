/-
`mathri_exp10m1_p8`: within 2^8 ulp in round-to-nearest with no axiom, `mathri_exp10m1_p0` below
`2^-7` in magnitude and `mathri_exp10_p1(x) - 1` elsewhere (`Mathri.Exp10m1.e10m1PnFn_spec`), with
FMA and without (the FMA-free programs of both). With FMA `p0` takes the huge arguments too, whose ends it shares with
the tiny ones (`Mathri.Exp10m1.e10m1MidFn`).
-/
module

public import Mathri.Exp10m1.F64.PnEnds
public import Mathri.Exp10m1.F64.PnFn
public import Mathri.Exp10m1.F64.P0.Gen
public import Mathri.Exp10.F64.P1.Gen
public import Mathri.Exp10.F64.P1.NoFma

@[expose] public section

namespace Mathri.Exp10m1.F64.P8.Gen

open Mathri.Exp10m1

/-- `mathri_exp10m1_p8`: within 2^8 ulp. -/
def certified : CertifiedExp10m1 where
  fn := e10m1MidFn Mathri.Exp10m1.F64.P0.Gen.certified.fn.body
    Mathri.Exp10.F64.P1.Gen.certified.fn.body "mathri_exp10m1_p8"
  p := 8
  theorem_ := "Mathri.Exp10m1.F64.P8.Gen.certified"
  sound := e10m1MidFn_spec (p := 1) (by norm_num) Mathri.Exp10m1.F64.P0.Gen.certified.sound
    Mathri.Exp10.F64.P1.Gen.certified.sound (by norm_num) (by norm_num) _

/-- `mathri_exp10m1_p8` without FMA: within 2^8 ulp. -/
def noFma : CertifiedExp10m1 where
  fn := e10m1PnFn Mathri.Exp10m1.F64.P0.Gen.fullNoFma.fn.body
    Mathri.Exp10.F64.P1.NoFma.certified.fn.body "mathri_exp10m1_p8"
  p := 8
  theorem_ := "Mathri.Exp10m1.F64.P8.Gen.noFma"
  sound := e10m1PnFn_spec (p := 1) (by norm_num) Mathri.Exp10m1.F64.P0.Gen.fullNoFma.sound
    Mathri.Exp10.F64.P1.NoFma.certified.sound (by norm_num) (by norm_num) _

end Mathri.Exp10m1.F64.P8.Gen
