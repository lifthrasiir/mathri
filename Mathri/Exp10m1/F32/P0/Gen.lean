/-
`mathri_exp10m1f_p0`: faithful in every rounding mode with no axiom (`Mathri.Exp10m1.F32.P0.Spec`),
with the words of `Mathri.Exp10m1.F32.Data` (checked in `Mathri.Exp10m1.F32.Cert`). The program
has no FMA: it serves both ladders.
-/
module

public import Mathri.Exp10m1.F32.Cert
public import Mathri.Exp10m1.F32.P0.Spec
public import Mathri.Exp10m1.Promise
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Exp10m1.F32.P0.Gen

open Mathri.Exp10m1 Mathri.Exp10m1.F32.Data Mathri.Exp10m1.F32.Cert Mathri.F64 FloatLib.Floats

set_option maxRecDepth 100000 in
/-- `±0` give `±0` in every mode, by evaluation. -/
theorem zeros (m : Mathri.IR.Mode) :
    x1P0F m W (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0 ∧
      x1P0F m W (ExecFloat.Binary.ofNatBits 0x80000000) = ExecFloat.Binary.ofNatBits 0x80000000 := by
  cases m <;> float_decide [x1P0F, x1KerM, x1SmallM, x1TabM, x1CoreM, x1RedM, x1SB, x1Tab,
    hornerM, Mathri.F32.rndBF, Mathri.F32.rndWF, extM, add64M, mul64M, sub64M, f64w, W,
    wSmall, wXHI, wXLO]

theorem ok : X1P0OK W nLH cS nIH il Mathri.Exp2.F64.Data.W.T0l cQ := ⟨small, red, tab, zeros⟩

/-- `mathri_exp10m1f_p0`, with or without FMA. -/
def fn : Mathri.IR.Fn1 := x1P0Fn W "mathri_exp10m1f_p0"

/-- The faithful function, in round to nearest. -/
def certified : CertifiedExp10m1f where
  fn := fn
  p := 0
  theorem_ := "Mathri.Exp10m1.F32.P0.Gen.certified"
  sound := x1P0Fn_spec_rn ok _

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Exp10m1Spec32 (certified.fn.runM m) 0 :=
  x1P0Fn_spec ok _ m

end Mathri.Exp10m1.F32.P0.Gen
