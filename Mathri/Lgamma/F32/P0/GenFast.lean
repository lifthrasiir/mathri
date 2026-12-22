/-
The fast `mathri_lgammaf_p0`, within an ulp in round-to-nearest (`Mathri.Lgamma.F32.P0.FastSpec`):
`mathri_log_p26` (`Mathri.Log.F64.P26.Gen`) in place of the CellPoly logarithm on the kernel's
domain, the slow `mathri_lgammaf_p0_any` (`Mathri.Lgamma.F32.P0.Gen`) elsewhere and near the zeros of
`log |Γ|`. `fast` has FMA (the logarithm's); `fastNoFma` runs the FMA-free `p26NoFma`. Outside
round-to-nearest the name runs `mathri_lgammaf_p0_any` (`Mathri.Registry.altModes32`).
-/
module

public import Mathri.Lgamma.F32.P0.FastSpec
public import Mathri.Lgamma.F32.P0.Gen
public import Mathri.Log.F64.P26.Gen
public import Mathri.Lgamma.Promise

@[expose] public section

namespace Mathri.Lgamma.F32.P0.GenFast

open Mathri.Lgamma Mathri.Tgamma.F32.Data FloatLib.Floats

/-- The slow program in round-to-nearest. -/
theorem slow_spec : LgammaSpec32 (Gen.fn.runM .nearest) 0 := Gen.any .nearest

theorem logEval (c : Mathri.Log.CertifiedLog) (v : FloatLib.Floats.Binary64) :
    c.fn.body.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons v .nil) = c.fn.run v :=
  evalM_nearest _ _ _

/-- `mathri_lgammaf_p0` with FMA. -/
def fast : CertifiedLgammaf where
  fn := lgFastFn "lgammaf_logfast" Log.F64.P26.Gen.p26.fn.body words Gen.fn.body "mathri_lgammaf_p0"
  p := 0
  theorem_ := "Mathri.Lgamma.F32.P0.GenFast.fast"
  sound := lgFastFn_spec Mathri.Tgamma.F32.Cert.polyOK Mathri.Tgamma.F32.Cert.tinyOK
    Mathri.Tgamma.F32.Cert.endsOK (by norm_num [Log.F64.P26.Gen.p26]) Log.F64.P26.Gen.p26.sound
    (logEval _) (fun _ => rfl) slow_spec _ _

/-- `mathri_lgammaf_p0` without FMA. -/
def fastNoFma : CertifiedLgammaf where
  fn := lgFastFn "lgammaf_logfast_nf" Log.F64.P26.Gen.p26NoFma.fn.body words Gen.fn.body "mathri_lgammaf_p0"
  p := 0
  theorem_ := "Mathri.Lgamma.F32.P0.GenFast.fastNoFma"
  sound := lgFastFn_spec Mathri.Tgamma.F32.Cert.polyOK Mathri.Tgamma.F32.Cert.tinyOK
    Mathri.Tgamma.F32.Cert.endsOK (by norm_num [Log.F64.P26.Gen.p26NoFma])
    Log.F64.P26.Gen.p26NoFma.sound (logEval _) (fun _ => rfl) slow_spec _ _

end Mathri.Lgamma.F32.P0.GenFast
