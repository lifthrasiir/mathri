/-
`mathri_atan2_in`, with FMA and without (docs/atan2.md): the first stage of `mathri_atan2_cr` with the neighbour
test in place of its rounding test (`Mathri.Atan2.z2InFn`), and the program of
`Mathri.Atan2.F64.IN.Inst`, called as a cold function, where the test fails and outside the first
stage's range; that one alone needs the axiom `Mathri.TMD.atan2_in_tmd`.
-/
module

public import Mathri.Atan2.F64.CR.ZEnd
public import Mathri.Atan2.F64.CR.ZInst
public import Mathri.Atan2.F64.IN.Inst
public import Mathri.Atan2.F64.IN.Far
import Mathri.Atan2.EndsIn

@[expose] public section

namespace Mathri.Atan2.F64.IN.Z

open Mathri.Atan2

private theorem rest_ok (fm : Bool) (y x : FloatLib.Floats.Binary64) :
    (farInIR (atan2InFn fm Mathri.Atan.F64.CR.FastData.W Inst.accWBody "mathri_atan2_in").body
        (if fm then "atan2_in_rest" else "atan2_in_rest_nf")).eval (flatEnv y x) =
      (atan2InFn fm Mathri.Atan.F64.CR.FastData.W Inst.accWBody "mathri_atan2_in").body.eval
        (.cons x (.cons y .nil)) :=
  farInIR_run fm Mathri.Atan.F64.CR.FastData.W Inst.accWBody _ "mathri_atan2_in" y x

/-- The certificate of `mathri_atan2_in` with or without FMA. -/
def cert (fm : Bool) (theorem_ : String) : CertifiedAtan2In where
  fn := z2InFn CR.ZInst.W (atan2ZKIR Mathri.Atan.F64.CR.FastData.W fm) (Inst.cert fm theorem_).fn
    (farInIR (Inst.cert fm theorem_).fn.body (if fm then "atan2_in_rest" else "atan2_in_rest_nf"))
    (if fm then "atan2_in_slow" else "atan2_in_slow_nf") "mathri_atan2_in"
  theorem_ := theorem_
  sound := by
    refine spec64In_of (fun y x => ?_) (Inst.cert fm theorem_).sound
    have h := z2InFn_cases CR.ZInst.inst (atan2ZKIR_ok _ fm) (CR.ZInst.kfail fm) (CR.ZInst.ker fm)
      (Inst.cert fm theorem_).fn (rest_ok fm) (if fm then "atan2_in_slow" else "atan2_in_slow_nf") "mathri_atan2_in" y x
    rwa [one_mul] at h

/-- `mathri_atan2_in` with FMA. -/
def atan2_in : CertifiedAtan2In := cert true "Mathri.Atan2.F64.IN.Z.atan2_in"

/-- `mathri_atan2_in` without FMA. -/
def atan2_inNoFma : CertifiedAtan2In := cert false "Mathri.Atan2.F64.IN.Z.atan2_inNoFma"

end Mathri.Atan2.F64.IN.Z
