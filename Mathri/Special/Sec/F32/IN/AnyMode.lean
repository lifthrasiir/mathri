/-
`mathri_secf_in` outside round-to-nearest (docs/secf.md, "Interval version"): the programs of
`Mathri.Special.Cot.anyFn` and `anyNfFn` in the caller's mode, whose ends are right in every mode or NaN;
there the
program of round-to-nearest takes the arguments (`Mathri.TryIn`).
-/
module

public import Mathri.Special.Cot.F32.IN.AnyTry
public import Mathri.Promise.TryIn
public import Mathri.Special.Sec.Promise
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Special.Sec.F32.IN.AnyMode

open Mathri.IR Mathri.Special.Cot FloatLib.Floats

/-- The `TryIn` of `mathri_secf_in` with FMA. -/
def tryIn : TryIn where
  F := Sec.secfIn
  onRun := SecSpec32In
  promise_iff f := by
    change SecSpec32In f.run ↔ SecSpec32In (f.runM .nearest)
    rw [Fn1I.runM_nearest]
  fn := anyFn .sec "mathri_secf_in"
  anyMode m f hf := by
    change SecSpec32In (fun x =>
      if ExecFloat.Binary.isNaN ((anyFn .sec "mathri_secf_in").runM m x).1 then f x
      else (anyFn .sec "mathri_secf_in").runM m x)
    have h : ∀ x, F32.NaNOr (· ≠ 0) Mathri.Special.Sec.secR x ((anyFn .sec "mathri_secf_in").runM m x) := by
      intro x
      have e : Kind.F .sec = Mathri.Special.Sec.secR := rfl
      exact e ▸ anyFn_ok .sec _ m x
    exact sec_orElse h hf
  theorem_ := "Mathri.Special.Sec.F32.IN.AnyMode.tryIn"

/-- The `TryIn` of `mathri_secf_in` without FMA. -/
def tryInNoFma : TryIn where
  F := Sec.secfIn
  onRun := SecSpec32In
  promise_iff f := by
    change SecSpec32In f.run ↔ SecSpec32In (f.runM .nearest)
    rw [Fn1I.runM_nearest]
  fn := anyNfFn .sec "mathri_secf_in"
  anyMode m f hf := by
    change SecSpec32In (fun x =>
      if ExecFloat.Binary.isNaN ((anyNfFn .sec "mathri_secf_in").runM m x).1 then f x
      else (anyNfFn .sec "mathri_secf_in").runM m x)
    have h : ∀ x, F32.NaNOr (· ≠ 0) Mathri.Special.Sec.secR x ((anyNfFn .sec "mathri_secf_in").runM m x) := by
      intro x
      have e : Kind.F .sec = Mathri.Special.Sec.secR := rfl
      exact e ▸ anyNfFn_ok .sec _ m x
    exact sec_orElse h hf
  theorem_ := "Mathri.Special.Sec.F32.IN.AnyMode.tryInNoFma"

end Mathri.Special.Sec.F32.IN.AnyMode
