/-
The binary64 `erf_in` with FMA with a fast path (docs/erf.md): the rows of `erf_cr`'s first stage and
the neighbour test (`Mathri.Erf.rowNbr`).

    if 2^-30 ≤ |x| < 95.5/16
      s, l                                        s + l near erf |x| (`Mathri.Erf.erfRow_val`)
      lo = s + (l - w);  hi = s + (l + w)         w a little less than half a unit of s
      [lo, hi], or [-hi, -lo] for x < 0, if they are adjacent in one binade, else slow(x)
    else slow(x)

`slow` is a whole `erf_in`, called cold. The fast path needs no axiom.
-/
module

public import Mathri.Erf.F64.Row.Head
public import Mathri.Erf.F64.Row.Spec
public import Mathri.Erf.F64.Row.Nbr
public import Mathri.Erf.Spec
import Mathri.F64.Class
import Mathri.F64.EnclNeg
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats
open FloatLib.Numerics (erf erf_neg)

/-- The word of the constant of the row's test. -/
def rwC (T : List (BitVec 64)) (x : Binary64) : BitVec 64 :=
  T.getD ((rwJ (f64w (absW x).toNat) <<< 4 + 12#32).toNat % T.length) 0

/-- The ends of an odd function from those at `|x|`. -/
def oddEnds (x : Binary64) (p : Binary64 × Binary64) : Binary64 × Binary64 :=
  (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then p.1 else -p.2,
    if ExecFloat.Binary.toNatBits x < 2 ^ 63 then p.2 else -p.1)

/-- The Lean model. -/
def erfRowInF (T : List (BitVec 64)) (g : Binary64 → Binary64 × Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  if (absW x - BitVec.ofNat 64 erLo).toNat < erN then
    if nbrOKS (rowNbr (erfRowK T (f64w (absW x).toNat)) (rwC T x)).1
        (rowNbr (erfRowK T (f64w (absW x).toNat)) (rwC T x)).2 then
      oddEnds x (rowNbr (erfRowK T (f64w (absW x).toNat)) (rwC T x))
    else g x
  else g x

/-- The test on `hi` (variable 0) and `lo` (variable 1). -/
def nbrTestIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .bool :=
  .eq (.or (.and (.iadd (.isub (.bits64 (v# 0)) (.bits64 (v# 1))) (.word 1#64))
      (.word 0xfffffffffffffffd#64))
      (.shr (.xor (.bits64 (v# 1)) (.bits64 (v# 0))) 52)) (.word 0#64)

/-- One end for the sign of the word `ux`: `a`, or `-b`. -/
def oddEndIR {Γ : List Ty} (a b : Var Γ .f64) (ux : Exp Γ .u64) : Exp Γ .f64 :=
  .ite (.ult ux (.word 0x8000000000000000#64)) (.var a) (.neg64 (.var b))

theorem oddEndIR_eval {Γ : List Ty} (a b : Var Γ .f64) {ux : Exp Γ .u64} {ρ : Env Γ}
    {x : Binary64} (hu : ux.evalP rwPool ρ = bits64 x) :
    (oddEndIR a b ux).evalP rwPool ρ =
      if ExecFloat.Binary.toNatBits x < 2 ^ 63 then ρ.get a else -ρ.get b := by
  refine ite_eval ?_ rfl rfl
  show decide ((ux.evalP rwPool ρ).toNat < _) = _
  rw [hu, sp64_bits]; rfl

/-- The part of the program on the rows. -/
def erfRowInIR (T : List (BitVec 64)) (slow : Fn1DI) (slowName : String) :
    Exp [.f64, .f64, .f64, .f64, .u32, .u32, .f64, .f64, .u64, .u64, .f64] (.tup [.f64, .f64]) :=
  -- [l, s, z, z, r, …], then [wc, l, s, …], [w, wc, l, s, …], [lo, w, …], [hi, lo, w, …, ux, x]
  .let_ (.table T (.iadd (v# 4) (.word 12#32))) <|
  .let_ (rowNwIR (v# 2) .zero) <|
  .let_ (.add64 (v# 3) (.sub64 (v# 2) (v# 0))) <|
  .let_ (.add64 (v# 4) (.add64 (v# 3) (v# 1))) <|
  .ite nbrTestIR
    (.tcons (oddEndIR (.succ .zero) .zero (v# 13)) (.tcons (oddEndIR .zero (.succ .zero) (v# 13)) .tnil))
    (slow.cold slowName (v# 14))

/-- The program. -/
def erfRowInFn (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, erfHeadIR T (erfRowInIR T slow slowName) (slow.cold slowName (v# 2))⟩

theorem erfRowInFn_run (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String)
    (x : Binary64) : (erfRowInFn T slow slowName name).run x = erfRowInF T slow.run x := by
  have h := erfHeadIR_eval T (x := x) (body := erfRowInIR T slow slowName)
    (out := slow.cold slowName (v# 2))
    (A := if nbrOKS (rowNbr (erfRowK T (f64w (absW x).toNat)) (rwC T x)).1
        (rowNbr (erfRowK T (f64w (absW x).toNat)) (rwC T x)).2 then
      ((oddEnds x (rowNbr (erfRowK T (f64w (absW x).toNat)) (rwC T x))).1,
        (oddEnds x (rowNbr (erfRowK T (f64w (absW x).toNat)) (rwC T x))).2, ())
      else ((slow.run x).1, (slow.run x).2, ()))
    (B := ((slow.run x).1, (slow.run x).2, ())) ?_ rfl
  · refine (congrArg (fun r : Ty.denoteL [.f64, .f64] => ((r.1, r.2.1) : Binary64 × Binary64)) h).trans ?_
    unfold erfRowInF
    split_ifs <;> rfl
  · unfold erfRowInIR
    rw [let_eval, let_eval, let_eval, let_eval]
    refine ite_eval rfl ?_ rfl
    exact Prod.ext (oddEndIR_eval _ _ rfl)
      (Prod.ext (oddEndIR_eval _ _ rfl) rfl)

/-- **`erf_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem erfRowInFn_spec {T : List (BitVec 64)} (hT : ErfRowOK T) {slow : Fn1DI}
    (hS : ErfSpec64In slow.run) (slowName name : String) :
    ErfSpec64In (erfRowInFn T slow slowName name).run := by
  rw [show (erfRowInFn T slow slowName name).run = erfRowInF T slow.run from
    funext (erfRowInFn_run T slow slowName name)]
  obtain ⟨g1, g2, g3, g4, g5⟩ := hS
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → erfRowInF T slow.run x = slow.run x :=
    fun x hx => ite_eq_right fun hr => hx ⟨(erfRow_val hT hr).1, (erfRow_val hT hr).2.1⟩
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold erfRowInF
    split_ifs with hr hn
    · have he := (erfRow_val hT hr).2.2.nbr hn
      obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
      unfold oddEnds
      split_ifs with hs
      · rwa [abs_of_nonneg (s1 hs)] at he
      · rw [abs_of_nonpos (s2 (by omega)), erf_neg] at he
        have := enclX_neg he
        rwa [neg_neg] at this
    · exact g1 x hx
    · exact g1 x hx
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g2
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g3
  · rw [off x fun h => nan_not_fin hx h.1]; exact g4 x hx
  · rw [off x fun h => h.2 h0]; exact g5 x hx h0

end Mathri.Erf
