/-
`mathri_powm1_p0_any` (`anyFn`): the binary64 `powm1` with FMA within an ulp in the directed rounding modes, or NaN, which
`mathri_powm1_p0` runs first outside round-to-nearest (`Mathri.Special.Powm1.F64.Any`); `try_spec`, what it then keeps.
-/
module

public import Mathri.Special.Powm1.Promise
public import Mathri.Special.Powm1.F64.P0.Gen
public import Mathri.Special.Powm1.F64.AnyFn
public import Mathri.Promise.Try
import Mathri.Special.Powm1.F64.AnySpec

@[expose] public section

namespace Mathri.Special.Powm1.F64.P0.Any

open Mathri.IR Mathri.F64 Mathri.Pow FloatLib.Floats
open Mathri.Pow.F64.AnyMode (T0 E256)

def anyFn : Fn2D := F64.Any.anyFn T0 E256 "mathri_powm1_p0_any"

/-- **What `mathri_powm1_p0` keeps** when it tries `anyFn` outside round-to-nearest. -/
theorem try_spec {c : CertifiedPowm1} (h : c.p = 0) (m : Mode) (hm : m.InC) :
    Powm1Spec64 (fun x y => Kind.runTry .f64x2 c.fn anyFn m (x, y)) c.p := by
  have s := c.sound
  rw [h] at s ⊢
  have key : ∀ x y, Kind.runTry .f64x2 c.fn anyFn m (x, y) = c.fn.run x y ∨
      (PowDom64 x y ∧ Close64 (Kind.runTry .f64x2 c.fn anyFn m (x, y)) (powm1R (val x) (val y)) 0) := by
    intro x y
    unfold Kind.runTry
    split_ifs with h
    · right
      have hm' : m = .down ∨ m = .up ∨ m = .towardZero := by
        rcases hm with h0 | h0
        · exact absurd h0 h.1
        · exact h0
      refine (F64.Any.anyFn_spec "mathri_powm1_p0_any" hm' x y).resolve_left fun k => ?_
      have n : ExecFloat.Binary.isNaN (anyFn.runM m x y) = false := h.2
      rw [show anyFn = F64.Any.anyFn T0 E256 "mathri_powm1_p0_any" from rfl, k] at n
      exact absurd n (by decide)
    · exact .inl rfl
  obtain ⟨s1, g, hg, s2⟩ := s
  refine ⟨fun x y hd => ?_, g, hg, fun x y hd => ?_⟩
  · beta_reduce
    rcases key x y with e | e
    · rw [e]; exact s1 x y hd
    · exact e.2
  · beta_reduce
    rw [(key x y).resolve_right fun e => hd e.1]
    exact s2 x y hd

/-- What `mathri_powm1_p0` runs outside round-to-nearest. -/
def alt : TryMode where
  F := powm1
  onRun f _ a := match a with
    | .cr => False
    | .p n => Powm1Spec64 (fun x y => f (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPowm1 Gen.p0
  alt := anyFn
  anyMode m hm := try_spec rfl m hm
  theorem_ := "Mathri.Special.Powm1.F64.P0.Any.try_spec"

end Mathri.Special.Powm1.F64.P0.Any
