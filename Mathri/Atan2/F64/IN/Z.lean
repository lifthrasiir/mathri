/-
`mathri_atan2_in` with FMA (docs/atan2.md): the first stage of `mathri_atan2_cr` with the neighbour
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

private theorem rest_ok (y x : FloatLib.Floats.Binary64) :
    (farInIR Inst.atan2_in.fn.body "atan2_in_rest").eval (flatEnv y x) =
      Inst.atan2_in.fn.body.eval (.cons x (.cons y .nil)) :=
  farInIR_run true Mathri.Atan.F64.CR.FastData.W Inst.accWBody _ "mathri_atan2_in" y x

/-- `mathri_atan2_in`. -/
def atan2_in : CertifiedAtan2In where
  fn := z2InFn CR.ZInst.W (atan2ZKIR Mathri.Atan.F64.CR.FastData.W) Inst.atan2_in.fn
    (farInIR Inst.atan2_in.fn.body "atan2_in_rest") "atan2_in_slow" "mathri_atan2_in"
  theorem_ := "Mathri.Atan2.F64.IN.Z.atan2_in"
  sound := by
    refine spec64In_of (fun y x => ?_) Inst.atan2_in.sound
    have h := z2InFn_cases CR.ZInst.inst (atan2ZKIR_ok _) CR.ZInst.ker Inst.atan2_in.fn
      rest_ok "atan2_in_slow" "mathri_atan2_in" y x
    rwa [one_mul] at h

end Mathri.Atan2.F64.IN.Z
