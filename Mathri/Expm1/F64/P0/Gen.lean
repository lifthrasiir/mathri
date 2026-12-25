/-
`mathri_expm1_p0`: faithful with no axiom, with FMA (`certified`) and without (`noFma`; docs/expm1.md).
With FMA it is the kernel of `mathri_expm1_cr`'s first stage without its rounding test
(`Mathri.Expm1.kerE`, `Mathri.Expm1.m1WPFn`), and `full` outside its range; without, the same on
`Mathri.Expm1.kerNE` (`Mathri.Expm1.m1WPFn`) and `fullNoFma`. `full` and `fullNoFma` are around the kernels of the older `mathri_exp_p0` (`Mathri.Exp.F64.Inst`).
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Exp.F64.Inst
public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Expm1.F64.P0.Spec
public import Mathri.Expm1.F64.Ker
public import Mathri.Expm1.F64.NoFma.Ker
public import Mathri.Expm1.F64.Quick

@[expose] public section

namespace Mathri.Expm1.F64.P0.Gen

open Mathri.Expm1 Mathri.Exp Mathri.Exp.F64.Inst

/-- The faithful function on the whole range, with FMA: the slow path. -/
def full : CertifiedExpm1 where
  fn := em64Fn (efKer64FIR E) (fun {_} => emEstIR) (fun {_} => fmaLoIR) "mathri_expm1_p0_full"
  p := 0
  theorem_ := "Mathri.Expm1.F64.P0.Gen.full"
  sound := em64Fn_spec (efKer64FIR_Eval E) (fun _ hx hl hhi => efKer64F_spec inst hx hl hhi) _

/-- The faithful function with FMA. -/
def certified : CertifiedExpm1 where
  fn := m1WPFn true (kerE Mathri.Exp2.F64.CR.QuickHData.H512) quickMLoP0 quickMHiW quickMHpW
    (m1NegFn quickMwn full.fn)
    "mathri_expm1_p0"
  p := 0
  theorem_ := "Mathri.Expm1.F64.P0.Gen.certified"
  sound := quickMP0_spec true (fun _ => kerE_okW Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK)
    (by unfold macβ; norm_num) full.sound _

/-- The slow path without FMA: the program over the whole range. -/
def fullNoFma : CertifiedExpm1 where
  fn := em64Fn (efnKer64IR En) (fun {_} => emEstNIR) (fun {_} => dkLoIR) "mathri_expm1_p0_full"
  p := 0
  theorem_ := "Mathri.Expm1.F64.P0.Gen.fullNoFma"
  sound := em64nFn_spec (efnKer64IR_Eval En) (fun _ hx hl hhi => efnKer64_spec inst instN hx hl hhi) _

/-- The faithful function without FMA. -/
def noFma : CertifiedExpm1 where
  fn := m1WPFn false (kerNE Mathri.Exp2.F64.CR.QuickHData.H512) quickMLoP0 quickMHiW quickMHpW
    (m1NegFn quickMwn fullNoFma.fn)
    "mathri_expm1_p0"
  p := 0
  theorem_ := "Mathri.Expm1.F64.P0.Gen.noFma"
  sound := quickMP0_spec false (fun _ => kerNE_ok Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK)
    (by unfold macβ; norm_num) fullNoFma.sound _

end Mathri.Expm1.F64.P0.Gen
