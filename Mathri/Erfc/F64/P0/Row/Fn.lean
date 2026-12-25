/-
The faithful binary64 `erfc` (`p0`) with FMA on the rows of `erfc_cr`'s first stage (docs/erfc.md),
without its rounding test:

    if 2^-60 ≤ |x| and -95.5/16 < x < 32.5/16:  s, l  with s + l within 2^-56·erfc x of erfc x;  s + l
    else slow(x)

`slow` is a whole faithful `erfc`, a function of its own: `x` from about `2.03`, the results `1` and `2`,
the special inputs. No axiom.
-/
module

public import Mathri.Erfc.F64.Row.Head
public import Mathri.Erfc.F64.Row.Spec
public import Mathri.Erf.F64.CR.Row.Dir
public import Mathri.Erfc.Spec
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats
open FloatLib.Numerics (erfc)

/-- The Lean model. -/
def erfcRowP0F (T : List (BitVec 64)) (g : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x - BitVec.ofNat 64 rcLo).toNat < (BitVec.ofNat 64 rcP + (rcM x &&& BitVec.ofNat 64 rcD)).toNat then
    ztY (erfcRowK T x (f64w (absW x).toNat)).1 (erfcRowK T x (f64w (absW x).toNat)).2
  else g x

/-- The program. -/
def erfcRowP0Fn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, erfcHeadIR T (.add64 (v# 1) (v# 0)) (dirCall slow slowName (v# 3))⟩

theorem erfcRowP0Fn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String)
    (x : Binary64) : (erfcRowP0Fn T slow slowName name).run x = erfcRowP0F T slow.run x :=
  erfcHeadIR_eval T rfl rfl

/-- **The program is faithful**, given a faithful slow path. -/
theorem erfcRowP0Fn_spec {T : List (BitVec 64)} (hT : ErfcRowOK T) {slow : Fn1D}
    (hS : ErfcSpec64 slow.run 0) (slowName name : String) :
    ErfcSpec64 (erfcRowP0Fn T slow slowName name).run 0 := by
  rw [show (erfcRowP0Fn T slow slowName name).run = erfcRowP0F T slow.run from
    funext (erfcRowP0Fn_run T slow slowName name)]
  obtain ⟨g1, g2, g3, g4, g5⟩ := hS
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → erfcRowP0F T slow.run x = slow.run x :=
    fun x hx => ite_eq_right fun hr => hx ⟨(erfcRow_val hT hr).1, (erfcRow_val hT hr).2.1⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · unfold erfcRowP0F
    split_ifs with hr
    swap
    · exact g1 x hx
    obtain ⟨k1, k2⟩ := (erfcRow_val hT hr).2.2.faithful
    rw [zpow_zero, one_mul]
    exact ⟨k1, k2⟩
  · rw [off x fun h => nan_not_fin hx h.1]; exact g2 x hx
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g3
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g4
  · rw [off x fun h => h.2 h0]; exact g5 x hx h0

end Mathri.Erfc
