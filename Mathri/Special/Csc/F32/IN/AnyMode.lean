/-
`mathri_cscf_in` outside round-to-nearest (docs/cscf.md, "Interval version"): the programs of
`Mathri.Special.Cot.anyFn` and `anyNfFn` in the caller's mode, whose ends are right in every mode or NaN;
there the
program of round-to-nearest takes the arguments (`Mathri.TryIn`).
-/
module

public import Mathri.Special.Cot.F32.IN.AnyTry
public import Mathri.Promise.TryIn
public import Mathri.Special.Csc.Promise
import Mathri.Special.Csc.F32.CR.Gen
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Special.Csc.F32.IN.AnyMode

open Mathri.IR Mathri.Special.Cot FloatLib.Floats
open Mathri.Special.Csc (cscR)

/-- The `TryIn` of `mathri_cscf_in` with FMA. -/
def tryIn : TryIn where
  F := Csc.cscfIn
  onRun := PoleSpec32In cscR
  promise_iff f := by
    change PoleSpec32In cscR f.run ↔ PoleSpec32In cscR (f.runM .nearest)
    rw [Fn1I.runM_nearest]
  fn := anyFn .csc "mathri_cscf_in"
  anyMode m f hf := by
    change PoleSpec32In cscR (fun x =>
      if ExecFloat.Binary.isNaN ((anyFn .csc "mathri_cscf_in").runM m x).1 then f x
      else (anyFn .csc "mathri_cscf_in").runM m x)
    have h : ∀ x, F32.NaNOr (· ≠ 0) cscR x ((anyFn .csc "mathri_cscf_in").runM m x) := by
      intro x
      have e : Kind.F .csc = cscR := CR.Gen.hF
      exact e ▸ anyFn_ok .csc _ m x
    exact pole_orElse h hf
  theorem_ := "Mathri.Special.Csc.F32.IN.AnyMode.tryIn"

/-- The `TryIn` of `mathri_cscf_in` without FMA. -/
def tryInNoFma : TryIn where
  F := Csc.cscfIn
  onRun := PoleSpec32In cscR
  promise_iff f := by
    change PoleSpec32In cscR f.run ↔ PoleSpec32In cscR (f.runM .nearest)
    rw [Fn1I.runM_nearest]
  fn := anyNfFn .csc "mathri_cscf_in"
  anyMode m f hf := by
    change PoleSpec32In cscR (fun x =>
      if ExecFloat.Binary.isNaN ((anyNfFn .csc "mathri_cscf_in").runM m x).1 then f x
      else (anyNfFn .csc "mathri_cscf_in").runM m x)
    have h : ∀ x, F32.NaNOr (· ≠ 0) cscR x ((anyNfFn .csc "mathri_cscf_in").runM m x) := by
      intro x
      have e : Kind.F .csc = cscR := CR.Gen.hF
      exact e ▸ anyNfFn_ok .csc _ m x
    exact pole_orElse h hf
  theorem_ := "Mathri.Special.Csc.F32.IN.AnyMode.tryInNoFma"

end Mathri.Special.Csc.F32.IN.AnyMode
