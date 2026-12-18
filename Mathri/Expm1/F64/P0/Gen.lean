/-
`mathri_expm1_p0`: faithful with no axiom, with FMA (`certified`) and without (`noFma`), around
the kernels of `mathri_exp_p0` (`Mathri.Exp.F64.Inst`; docs/expm1.md).
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Exp.F64.Inst
public import Mathri.Expm1.F64.P0.Spec

@[expose] public section

namespace Mathri.Expm1.F64.P0.Gen

open Mathri.Expm1 Mathri.Exp Mathri.Exp.F64.Inst

/-- The faithful function with FMA. -/
def certified : CertifiedExpm1 where
  fn := em64Fn (efKer64FIR E) (fun {_} => emEstIR) (fun {_} => fmaLoIR) "mathri_expm1_p0"
  p := 0
  theorem_ := "Mathri.Expm1.F64.P0.Gen.certified"
  sound := em64Fn_spec (efKer64FIR_Eval E) (fun _ hx hl hhi => efKer64F_spec inst hx hl hhi) _

/-- The FMA-free faithful function. -/
def noFma : CertifiedExpm1 where
  fn := em64Fn (efnKer64IR En) (fun {_} => emEstNIR) (fun {_} => dkLoIR) "mathri_expm1_p0"
  p := 0
  theorem_ := "Mathri.Expm1.F64.P0.Gen.noFma"
  sound := em64nFn_spec (efnKer64IR_Eval En) (fun _ hx hl hhi => efnKer64_spec inst instN hx hl hhi) _

end Mathri.Expm1.F64.P0.Gen
