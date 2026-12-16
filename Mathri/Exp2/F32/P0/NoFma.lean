/-
The short FMA-free `mathri_exp2f_p0` (`Mathri.Exp2.F32.P0.NoFma.Fn`): a table of 128 entries and a
polynomial of degree 2, faithful in every rounding mode with no axiom
(`Mathri.Exp2.F32.P0.NoFma.Spec`), with the instance `Mathri.Exp2.F32.P0.NoFma.Data`.
-/
module

public import Mathri.Exp2.F32.P0.NoFma.Data
public import Mathri.Exp2.F32.P0.NoFma.Spec
public import Mathri.Exp2.F32.P0.Spec

@[expose] public section

namespace Mathri.Exp2.F32.P0.NoFma

open Mathri.Exp2

/-- The faithful function without FMA, in every rounding mode. -/
def certified : CertifiedExp2f where
  fn := e2nFn Data.W "mathri_exp2f_p0"
  p := 0
  theorem_ := "Mathri.Exp2.F32.P0.NoFma.certified"
  sound := exp2Spec32_rn (e2nFn_faithful Data.inst _ .nearest)

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Exp2Spec32 (certified.fn.runM m) 0 :=
  e2nFn_faithful Data.inst _ m

end Mathri.Exp2.F32.P0.NoFma
