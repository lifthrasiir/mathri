/-
`mathri_cotf_in` outside round-to-nearest (docs/cotf.md, "Interval version"): the programs of
`Mathri.Special.Cot.anyFn` and `anyNfFn` in the caller's mode, whose ends are right in every mode or NaN;
there the
program of round-to-nearest takes the arguments (`Mathri.TryIn`).
-/
module

public import Mathri.Special.Cot.F32.IN.AnyTry
public import Mathri.Promise.TryIn
public import Mathri.Special.Cot.Promise
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Special.Cot.F32.IN.AnyMode

open Mathri.IR Mathri.Special.Cot FloatLib.Floats

/-- The `TryIn` of `mathri_cotf_in` with FMA. -/
def tryIn : TryIn where
  F := Cot.cotfIn
  onRun := PoleSpec32In Real.cot
  promise_iff f := by
    change PoleSpec32In Real.cot f.run ↔ PoleSpec32In Real.cot (f.runM .nearest)
    rw [Fn1I.runM_nearest]
  fn := anyFn .cot "mathri_cotf_in"
  anyMode m f hf := by
    change PoleSpec32In Real.cot (fun x =>
      if ExecFloat.Binary.isNaN ((anyFn .cot "mathri_cotf_in").runM m x).1 then f x
      else (anyFn .cot "mathri_cotf_in").runM m x)
    have h : ∀ x, F32.NaNOr (· ≠ 0) Real.cot x ((anyFn .cot "mathri_cotf_in").runM m x) := by
      intro x
      have e : Kind.F .cot = Real.cot := funext fun v => (Real.cot_eq_cos_div_sin v).symm
      exact e ▸ anyFn_ok .cot _ m x
    exact pole_orElse h hf
  theorem_ := "Mathri.Special.Cot.F32.IN.AnyMode.tryIn"

/-- The `TryIn` of `mathri_cotf_in` without FMA. -/
def tryInNoFma : TryIn where
  F := Cot.cotfIn
  onRun := PoleSpec32In Real.cot
  promise_iff f := by
    change PoleSpec32In Real.cot f.run ↔ PoleSpec32In Real.cot (f.runM .nearest)
    rw [Fn1I.runM_nearest]
  fn := anyNfFn .cot "mathri_cotf_in"
  anyMode m f hf := by
    change PoleSpec32In Real.cot (fun x =>
      if ExecFloat.Binary.isNaN ((anyNfFn .cot "mathri_cotf_in").runM m x).1 then f x
      else (anyNfFn .cot "mathri_cotf_in").runM m x)
    have h : ∀ x, F32.NaNOr (· ≠ 0) Real.cot x ((anyNfFn .cot "mathri_cotf_in").runM m x) := by
      intro x
      have e : Kind.F .cot = Real.cot := funext fun v => (Real.cot_eq_cos_div_sin v).symm
      exact e ▸ anyNfFn_ok .cot _ m x
    exact pole_orElse h hf
  theorem_ := "Mathri.Special.Cot.F32.IN.AnyMode.tryInNoFma"

end Mathri.Special.Cot.F32.IN.AnyMode
