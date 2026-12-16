/-
The short FMA-free `mathri_expf_p0` (`Mathri.Exp.F32.P0.NoFma.Fn`): the reduction words of
`Mathri.Exp.F32.Inst` and the core of the short FMA-free `exp2` (`Mathri.Exp2.F32.P0.NoFma.Data`),
faithful in every rounding mode with no axiom (`Mathri.Exp.F32.P0.NoFma.Spec`).
-/
module

public import Mathri.Exp.F32.Inst
public import Mathri.Exp.F32.P0.NoFma.Spec
public import Mathri.Exp.F32.P0.Spec
public import Mathri.Exp2.F32.P0.NoFma.Data

@[expose] public section

namespace Mathri.Exp.F32.P0.NoFma

open Mathri.Exp

/-- The words: `p0`'s reduction and the short core. -/
def E : EfnWords where
  E := Mathri.Exp.F32.Inst.E
  W := Mathri.Exp2.F32.P0.NoFma.Data.W

/-- The faithful function without FMA, in every rounding mode. -/
def certified : CertifiedExpf where
  fn := efnFn E "mathri_expf_p0"
  p := 0
  theorem_ := "Mathri.Exp.F32.P0.NoFma.certified"
  sound := expSpec32_rn (efnFn_faithful Mathri.Exp.F32.Inst.inst.red
    Mathri.Exp2.F32.P0.NoFma.Data.inst _ .nearest)

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : ExpSpec32 (certified.fn.runM m) 0 :=
  efnFn_faithful Mathri.Exp.F32.Inst.inst.red Mathri.Exp2.F32.P0.NoFma.Data.inst _ m

end Mathri.Exp.F32.P0.NoFma
