/-
The faithful binary64 `erf` (`p0`) with FMA on the rows of `erf_cr`'s first stage (docs/erf.md),
without its rounding test:

    if 2^-30 ≤ |x| < 95.5/16:  s, l  with s + l within 2^-56·erf |x| of erf |x|;  s + l with the sign of x
    else slow(x)

`slow` is a whole faithful `erf`, a function of its own: the tiny inputs, `±1`, the special inputs. No
axiom.
-/
module

public import Mathri.Erf.F64.Row.Head
public import Mathri.Erf.F64.Row.Spec
public import Mathri.Erf.F64.CR.Row.Dir
public import Mathri.Erf.Spec
import Mathri.Erf.F64.CR.Row.Spec
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats
open FloatLib.Numerics (erf erf_neg)

/-- The Lean model. -/
def erfRowP0F (T : List (BitVec 64)) (g : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x - BitVec.ofNat 64 erLo).toNat < erN then
    a64Sgn (ztY (erfRowK T (f64w (absW x).toNat)).1 (erfRowK T (f64w (absW x).toNat)).2) x
  else g x

/-- The program. -/
def erfRowP0Fn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, erfHeadIR T
    -- [l, s, …], then [y, l, s, z, z, r, r, S, a, ax, ux, x]
    (.let_ (.add64 (v# 1) (v# 0)) (rowSgnIR .zero (v# 10)))
    (dirCall slow slowName (v# 2))⟩

theorem erfRowP0Fn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String)
    (x : Binary64) : (erfRowP0Fn T slow slowName name).run x = erfRowP0F T slow.run x := by
  refine erfHeadIR_eval T ?_ rfl
  rw [let_eval]
  exact rowSgnIR_eval _ rfl

/-- **The program is faithful**, given a faithful slow path. -/
theorem erfRowP0Fn_spec {T : List (BitVec 64)} (hT : ErfRowOK T) {slow : Fn1D}
    (hS : ErfSpec64 slow.run 0) (slowName name : String) :
    ErfSpec64 (erfRowP0Fn T slow slowName name).run 0 := by
  rw [show (erfRowP0Fn T slow slowName name).run = erfRowP0F T slow.run from
    funext (erfRowP0Fn_run T slow slowName name)]
  obtain ⟨g1, g2, g3, g4, g5⟩ := hS
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → erfRowP0F T slow.run x = slow.run x :=
    fun x hx => ite_eq_right fun hr => hx ⟨(erfRow_val hT hr).1, (erfRow_val hT hr).2.1⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · unfold erfRowP0F
    split_ifs with hr
    swap
    · exact g1 x hx
    obtain ⟨-, -, hv⟩ := erfRow_val hT hr
    obtain ⟨k1, k2⟩ := hv.faithful
    generalize ztY (erfRowK T (f64w (absW x).toNat)).1 (erfRowK T (f64w (absW x).toNat)).2 = y at *
    obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
    rw [sp64_sgn, zpow_zero, one_mul]
    split_ifs with hs
    · rw [abs_of_nonneg (s1 hs)] at k2
      exact ⟨k1, k2⟩
    · rw [abs_of_nonpos (s2 (by omega)), erf_neg, ulp_neg] at k2
      refine ⟨neg_fin k1, ?_⟩
      rw [val_neg k1, show -val y - erf (val x) = -(val y - -erf (val x)) by ring, abs_neg]
      exact k2
  · rw [off x fun h => nan_not_fin hx h.1]; exact g2 x hx
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g3
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g4
  · rw [off x fun h => h.2 h0]; exact g5 x hx h0

end Mathri.Erf
