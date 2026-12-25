/-
The binary64 `erfc_in` with FMA with a fast path (docs/erfc.md): the rows of `erfc_cr`'s first stage
and the neighbour test (`Mathri.Erf.rowNbr`).

    if 2^-60 ≤ |x| and -95.5/16 < x < 32.5/16
      s, l                                        s + l near erfc x (`Mathri.Erfc.erfcRow_val`)
      lo = s + (l - w);  hi = s + (l + w)         w a little less than half a unit of s
      [lo, hi] if they are adjacent in one binade, else slow(x)
    else slow(x)

`slow` is a whole `erfc_in`, called cold. The fast path needs no axiom.
-/
module

public import Mathri.Erfc.F64.Row.Head
public import Mathri.Erfc.F64.Row.Spec
public import Mathri.Erf.F64.Row.Nbr
public import Mathri.Erfc.Spec
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats
open FloatLib.Numerics (erfc)

/-- The word of the constant of the row's test. -/
def rcC (T : List (BitVec 64)) (x : Binary64) : BitVec 64 :=
  T.getD ((rcR x (rwJ (f64w (absW x).toNat) <<< 4) + 12#32).toNat % T.length) 0

/-- The Lean model. -/
def erfcRowInF (T : List (BitVec 64)) (g : Binary64 → Binary64 × Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  if (absW x - BitVec.ofNat 64 rcLo).toNat < (BitVec.ofNat 64 rcP + (rcM x &&& BitVec.ofNat 64 rcD)).toNat then
    nbrSelS (rowNbr (erfcRowK T x (f64w (absW x).toNat)) (rcC T x)) (g x)
  else g x

/-- The program. -/
def erfcRowInFn (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, erfcHeadIR T
    -- [l, s, zs, z, r', …], then [wc, l, s, …], [w, wc, l, s, …], [lo, w, …], [hi, lo, w, …, x]
    (.let_ (.table T (.iadd (v# 4) (.word 12#32))) <|
     .let_ (rowNwIR (v# 2) .zero) <|
     .let_ (.add64 (v# 3) (.sub64 (v# 2) (v# 0))) <|
     .let_ (.add64 (v# 4) (.add64 (v# 3) (v# 1))) <|
     nbrEndSIR (slow.cold slowName (v# 15)))
    (slow.cold slowName (v# 3))⟩

theorem erfcRowInFn_run (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String)
    (x : Binary64) : (erfcRowInFn T slow slowName name).run x = erfcRowInF T slow.run x := by
  have h := erfcHeadIR_eval T (x := x)
    (body := .let_ (.table T (.iadd (v# 4) (.word 12#32))) <|
      .let_ (rowNwIR (v# 2) .zero) <|
      .let_ (.add64 (v# 3) (.sub64 (v# 2) (v# 0))) <|
      .let_ (.add64 (v# 4) (.add64 (v# 3) (v# 1))) <|
      nbrEndSIR (slow.cold slowName (v# 15)))
    (out := slow.cold slowName (v# 3))
    (A := ((nbrSelS (rowNbr (erfcRowK T x (f64w (absW x).toNat)) (rcC T x)) (slow.run x)).1,
      (nbrSelS (rowNbr (erfcRowK T x (f64w (absW x).toNat)) (rcC T x)) (slow.run x)).2, ()))
    (B := ((slow.run x).1, (slow.run x).2, ())) ?_ rfl
  · refine (congrArg (fun r : Ty.denoteL [.f64, .f64] => ((r.1, r.2.1) : Binary64 × Binary64)) h).trans ?_
    unfold erfcRowInF
    split_ifs <;> rfl
  · rw [let_eval, let_eval, let_eval, let_eval]
    exact nbrEndSIR_eval _ _ _ (z := slow.run x) rfl

/-- **`erfc_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem erfcRowInFn_spec {T : List (BitVec 64)} (hT : ErfcRowOK T) {slow : Fn1DI}
    (hS : ErfcSpec64In slow.run) (slowName name : String) :
    ErfcSpec64In (erfcRowInFn T slow slowName name).run := by
  rw [show (erfcRowInFn T slow slowName name).run = erfcRowInF T slow.run from
    funext (erfcRowInFn_run T slow slowName name)]
  obtain ⟨g1, g2, g3, g4, g5⟩ := hS
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → erfcRowInF T slow.run x = slow.run x :=
    fun x hx => ite_eq_right fun hr => hx ⟨(erfcRow_val hT hr).1, (erfcRow_val hT hr).2.1⟩
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold erfcRowInF
    split_ifs with hr
    · exact nbrSelS_enclX (erfcRow_val hT hr).2.2.nbr (g1 x hx)
    · exact g1 x hx
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g2
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g3
  · rw [off x fun h => nan_not_fin hx h.1]; exact g4 x hx
  · rw [off x fun h => h.2 h0]; exact g5 x hx h0

end Mathri.Erfc
