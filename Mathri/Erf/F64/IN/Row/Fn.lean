/-
The binary64 `erf_in` with FMA with a fast path (docs/erf.md): the rows of `erf_cr`'s first stage and
the neighbour test (`Mathri.Erf.rowNbr`).

    if 2^-30 ≤ |x| < 95.5/16
      s, l                                        s + l near erf |x| (`Mathri.Erf.erfRow_val`)
      lo = s + (l - w);  hi = s + (l + w)         w a little less than half a unit of s
      [lo, hi], or [-hi, -lo] for x < 0, if they are adjacent in one binade, else slow(x)
    if 95.5/16 ≤ |x|, finite                      [1 - 2^-53, 1], or [-1, -(1 - 2^-53)]
    else slow(x)

`slow` is a whole `erf_in`, a function of its own that the SPMD versions run on all lanes. The fast
path needs no axiom.
-/
module

public import Mathri.Erf.F64.Fn
public import Mathri.Erf.F64.Row.Head
public import Mathri.Erf.F64.Row.Spec
public import Mathri.Erf.F64.Row.Nbr
public import Mathri.Erf.Spec
import Mathri.Erf.F64.IN.Spec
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

/-- The words of the ends next to `1`: `1 - 2^-53`, and `-(1 - 2^-53)`. -/
def erP1 : ℕ := 0x3fefffffffffffff
def erM1 : ℕ := 0xbfefffffffffffff

/-- The ends outside the rows: next to `±1` from `95.5/16` on, elsewhere `g`'s. -/
def erfInOut (g : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if (absW x - BitVec.ofNat 64 0x4017e00000000000).toNat < 0x7ff0000000000000 - 0x4017e00000000000 then
    if ExecFloat.Binary.toNatBits x < 0x8000000000000000 then (f64w erP1, f64w eOne64)
    else (f64w eMOne64, f64w erM1)
  else g x

/-- The same on `[ax, ux, x]`. -/
def erfInOutIR (g : Fn1DI) (slow : String) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "95.5/16 <= |x|, finite: [1 - 2^-53, 1] with the sign of x") <|
  .ite (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 0x4017e00000000000)))
      (.word (BitVec.ofNat 64 (0x7ff0000000000000 - 0x4017e00000000000))))
    (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.tcons (.f64 erP1) (.tcons (.f64 eOne64) .tnil))
      (.tcons (.f64 eMOne64) (.tcons (.f64 erM1) .tnil)))
    (dirCallDI g slow (v# 2))

/-- The Lean model. -/
def erfRowInF (f : Bool) (T : List (BitVec 64)) (g : Binary64 → Binary64 × Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  if (absW x - BitVec.ofNat 64 erLo).toNat < erN then
    if nbrOKS (rowNbr (erfRowK f T (f64w (absW x).toNat)) (rwC T x)).1
        (rowNbr (erfRowK f T (f64w (absW x).toNat)) (rwC T x)).2 then
      oddEnds x (rowNbr (erfRowK f T (f64w (absW x).toNat)) (rwC T x))
    else g x
  else erfInOut g x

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
  .note (.rem "\nw is a little less than half a unit of s. erf|x| lies between the roundings of s + \
          (l - w) and s + (l + w): the ends if they are neighbours in one binade, else the \
          slow program.") <|
  .let_ "wc" (.table "" T (.iadd (v# 4) (.word 12#32))) <|
  .let_ "w" (rowNwIR (v# 2) .zero) <|
  .let_ "lo" (.add64 (v# 3) (.sub64 (v# 2) (v# 0))) <|
  .let_ "hi" (.add64 (v# 4) (.add64 (v# 3) (v# 1))) <|
  .ite nbrTestIR
    (.tcons (oddEndIR (.succ .zero) .zero (v# 13)) (.tcons (oddEndIR .zero (.succ .zero) (v# 13)) .tnil))
    (dirCallDI slow slowName (v# 14))

/-- The program. -/
def erfRowInFn (f : Bool) (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, erfHeadIR f T (erfRowInIR T slow slowName) (erfInOutIR slow slowName)⟩

theorem erfRowInFn_run (f : Bool) (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String)
    (x : Binary64) : (erfRowInFn f T slow slowName name).run x = erfRowInF f T slow.run x := by
  have h := erfHeadIR_eval f T (x := x) (body := erfRowInIR T slow slowName)
    (out := erfInOutIR slow slowName)
    (A := if nbrOKS (rowNbr (erfRowK f T (f64w (absW x).toNat)) (rwC T x)).1
        (rowNbr (erfRowK f T (f64w (absW x).toNat)) (rwC T x)).2 then
      ((oddEnds x (rowNbr (erfRowK f T (f64w (absW x).toNat)) (rwC T x))).1,
        (oddEnds x (rowNbr (erfRowK f T (f64w (absW x).toNat)) (rwC T x))).2, ())
      else ((slow.run x).1, (slow.run x).2, ()))
    (B := ((erfInOut slow.run x).1, (erfInOut slow.run x).2, ())) ?_ ?_
  · refine (congrArg (fun r : Ty.denoteL [.f64, .f64] => ((r.1, r.2.1) : Binary64 × Binary64)) h).trans ?_
    unfold erfRowInF
    split_ifs <;> rfl
  · unfold erfRowInIR
    rw [note_eval, let_eval, let_eval, let_eval, let_eval]
    refine ite_eval rfl ?_ rfl
    exact Prod.ext (oddEndIR_eval _ _ rfl)
      (Prod.ext (oddEndIR_eval _ _ rfl) rfl)
  · unfold erfInOutIR erfInOut
    rw [note_eval]
    refine (ite_eval rfl (ite_eval (A := (f64w erP1, f64w eOne64, ())) (B := (f64w eMOne64, f64w erM1, ()))
      (P := ExecFloat.Binary.toNatBits x < 0x8000000000000000) ?_ rfl rfl)
        (B := ((slow.run x).1, (slow.run x).2, ())) rfl).trans ?_
    · show decide ((bits64 x).toNat < _) = _
      rw [sp64_bits]; rfl
    · split_ifs <;> first | rfl | contradiction

private theorem one_ends : cellEndsF (sgw false) (BitVec.ofNat 64 nOneW) = (f64w erP1, f64w eOne64) := by
  decide +kernel

private theorem mone_ends : cellEndsF (sgw true) (BitVec.ofNat 64 nOneW) = (f64w eMOne64, f64w erM1) := by
  decide +kernel

/-- The ends outside the rows keep the promise. -/
theorem erfInOut_spec {g : Binary64 → Binary64 × Binary64} (hS : ErfSpec64In g) :
    ErfSpec64In (erfInOut g) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hS
  have cs : ∀ x, erfInOut g x = g x ∨ (Fin64 x ∧ val x ≠ 0 ∧
      EnclX (erfInOut g x).1 (erfInOut g x).2 (erf (val x))) := by
    intro x
    by_cases hr : (absW x - BitVec.ofNat 64 0x4017e00000000000).toNat <
        0x7ff0000000000000 - 0x4017e00000000000
    swap
    · exact .inl (ite_eq_right hr)
    have hw := sp64_absW x
    have h3 := ExecFloat.Binary.toNatBits x |>.mod_lt (show 0 < 2 ^ 63 by norm_num)
    have hr' : 0x4017e00000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
      rw [BitVec.toNat_sub, hw, BitVec.toNat_ofNat] at hr; omega
    have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
    have h0 : val x ≠ 0 := (val_word_sign x hx).2.2.1 (by omega)
    refine .inr ⟨hx, h0, ?_⟩
    have hb := big_encl hx h0 (by unfold wBig64; omega)
    rw [sign_mask] at hb
    unfold erfInOut
    rw [ite_eq_left hr]
    split_ifs with hs
    · rwa [decide_eq_false (by omega), one_ends] at hb
    · rwa [decide_eq_true (by omega), mone_ends] at hb
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases cs x with e | e
    · rw [e]; exact g1 x hx
    · exact e.2.2
  · exact (cs _).elim (·.trans g2) fun e => absurd e.1 (by decide +kernel)
  · exact (cs _).elim (·.trans g3) fun e => absurd e.1 (by decide +kernel)
  · rcases cs x with e | e
    · rw [e]; exact g4 x hx
    · exact absurd e.1 (nan_not_fin hx)
  · exact (cs x).elim (·.trans (g5 x hx h0)) fun e => absurd h0 e.2.1

/-- **`erf_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem erfRowInFn_spec (f : Bool) {T : List (BitVec 64)} (hT : ErfRowOK T) {slow : Fn1DI}
    (hS : ErfSpec64In slow.run) (slowName name : String) :
    ErfSpec64In (erfRowInFn f T slow slowName name).run := by
  rw [show (erfRowInFn f T slow slowName name).run = erfRowInF f T slow.run from
    funext (erfRowInFn_run f T slow slowName name)]
  have g0 := hS.1
  obtain ⟨g1, g2, g3, g4, g5⟩ := erfInOut_spec hS
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → erfRowInF f T slow.run x = erfInOut slow.run x :=
    fun x hx => ite_eq_right fun hr => hx ⟨(erfRow_val f hT hr).1, (erfRow_val f hT hr).2.1⟩
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold erfRowInF
    split_ifs with hr hn
    · have he := (erfRow_val f hT hr).2.2.nbr hn
      obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
      unfold oddEnds
      split_ifs with hs
      · rwa [abs_of_nonneg (s1 hs)] at he
      · rw [abs_of_nonpos (s2 (by omega)), erf_neg] at he
        have := enclX_neg he
        rwa [neg_neg] at this
    · exact g0 x hx
    · exact g1 x hx
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g2
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g3
  · rw [off x fun h => nan_not_fin hx h.1]; exact g4 x hx
  · rw [off x fun h => h.2 h0]; exact g5 x hx h0

end Mathri.Erf
