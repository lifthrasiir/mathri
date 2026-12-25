/-
The faithful binary64 `erf` (`p0`) with FMA on the rows of `erf_cr`'s first stage (docs/erf.md),
without its rounding test:

    if 2^-30 ≤ |x| < 95.5/16:  s, l  with s + l within 2^-56·erf |x| of erf |x|;  s + l with the sign of x
    else                         `Mathri.Erf.erfTail`

No axiom.
-/
module

public import Mathri.Erf.F64.Row.Head
public import Mathri.Erf.F64.Row.Spec
public import Mathri.Erf.F64.Row.Tail
public import Mathri.Erf.Spec
import Mathri.Erf.F64.CR.Row.Spec

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats
/-- The Lean model. -/
def erfRowP0F (f : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  if (absW x - BitVec.ofNat 64 erLo).toNat < erN then
    a64Sgn (ztY (erfRowK f T (f64w (absW x).toNat)).1 (erfRowK f T (f64w (absW x).toNat)).2) x
  else erfTail x

/-- The program. -/
def erfRowP0Fn (f : Bool) (T : List (BitVec 64)) (name : String) : Fn1D :=
  ⟨name, erfHeadIR f T
    -- [l, s, …], then [y, l, s, z, z, r, r, S, a, ax, ux, x]
    (.note (.rem "\nerf |x| ~ s + l, with the sign of x.") <| .let_ "y" (.add64 (v# 1) (v# 0)) (rowSgnIR .zero (v# 10))) erfTailIR⟩

theorem erfRowP0Fn_run (f : Bool) (T : List (BitVec 64)) (name : String) (x : Binary64) :
    (erfRowP0Fn f T name).run x = erfRowP0F f T x := by
  refine erfHeadIR_eval f T ?_ (erfTailIR_eval x)
  rw [note_eval, let_eval]
  exact rowSgnIR_eval _ rfl

/-- **The program is faithful.** -/
theorem erfRowP0Fn_spec (f : Bool) {T : List (BitVec 64)} (hT : ErfRowOK T) (name : String) :
    ErfSpec64 (erfRowP0Fn f T name).run 0 := by
  rw [show (erfRowP0Fn f T name).run = erfRowP0F f T from funext (erfRowP0Fn_run f T name)]
  refine erfSpec64_tail (p := 0) (fun x hr => ite_eq_right hr) fun x hr => ?_
  obtain ⟨hx, -, hv⟩ := erfRow_val f hT hr
  obtain ⟨k1, k2⟩ := hv.faithful
  unfold erfRowP0F
  rw [ite_eq_left hr]
  exact ⟨hx, sgn_erf hx k1 (by rw [Nat.cast_zero, zpow_zero, one_mul]; exact k2)⟩

end Mathri.Erf
