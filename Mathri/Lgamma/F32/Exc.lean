/-
The exceptions of the binary32 `lgamma` (`Mathri.Lgamma.lgCRF`, `Mathri.Lgamma.lgP0F`) and what
both programs' proofs share: the check of the exceptions against the axiom's list (`lgExcOK`), the
words that are no key (`cpExc_nokey`, `cpExc_unlisted`), a real close to `l` in the cell of `l`
(`cell_of_close`), and the ends (`excEnds`).
-/
module

public import Mathri.Lgamma.F32.Model
public import Mathri.Lgamma.F32.CR.TMD
public import Mathri.F32.CellPoly
public import Mathri.F32.CellSign
public import Mathri.F32.Directed
import Mathri.Lgamma.F32.Ends
import Mathri.Tgamma.F32.Ends
import Mathri.Pow.F32.Word
import Mathri.F32.Word
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.F32 (inf32 ninf32 zero32)
open Mathri.Pow (yIntW)
open Mathri.Tgamma (nzero32)
open Mathri.TMD (lgB)

/-! ## The checks -/

/-- An exception's key is a word of the axiom's domain: finite, nonzero, below `x₀`, no pole,
neither `1` nor `2`. -/
def keyOK (w : ℕ) : Bool :=
  decide (0 < w % 2 ^ 31) && decide (w % 2 ^ 31 < 0x7f800000) &&
    !(decide (2 ^ 31 ≤ w) && yIntW (BitVec.ofNat 32 w &&& 0x7fffffff#32)) &&
    !(decide (w < 2 ^ 31) && decide (wX0 ≤ w)) && w != 0x3f800000 && w != 0x40000000

/-- Every exception `(w, z)`: `w` is listed in `near` with a cell `n` that holds `|z|` and the sign
of `z`. -/
def lgExcOK (X : List (ℕ × ℕ)) (near : List (ℕ × ℕ × Bool)) : Bool :=
  X.all fun p => decide (p.1 < 2 ^ 32) && keyOK p.1 &&
    match near.lookup p.1 with
    | some (n, s) => cpInCellS s n (f64w p.2)
    | none => false

/-- The check of a concatenation is the checks of its parts (for checks split into modules). -/
theorem lgExcOK_append (A B : List (ℕ × ℕ)) (near : List (ℕ × ℕ × Bool)) :
    lgExcOK (A ++ B) near = (lgExcOK A near && lgExcOK B near) := by
  unfold lgExcOK; rw [List.all_append]

/-! ## Lemmas -/

theorem isRound_zero (m : Mode) : F32.IsRound m 0 (ExecFloat.Binary.ofNatBits 0) := by
  obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  have h0 : Model.roundAt F32.fmt (0 : ℝ) m = 0 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num, by norm_num⟩) _
  unfold F32.IsRound
  rw [h0, abs_zero, ite_eq_left (by rw [F32.maxR, F32.posMax_eq]; positivity)]
  refine ⟨hzf, by rw [hzv]; simp, fun _ => ?_⟩
  simp only [lt_irrefl, iff_false]
  decide

theorem lookup_mem {l : List (ℕ × ℕ × Bool)} {a : ℕ} {v : ℕ × Bool}
    (h : l.lookup a = some v) : (a, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨p1, p2⟩ := p
    by_cases hp : a = p1
    · subst hp
      simp only [List.lookup, beq_self_eq_true] at h
      cases h; exact List.mem_cons_self
    · simp only [List.lookup, show (a == p1) = false from beq_false_of_ne hp] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_none {l : List (ℕ × ℕ × Bool)} {a : ℕ} (h : l.lookup a = none) :
    ∀ p ∈ l, p.1 ≠ a := by
  intro p hp hpa
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    obtain ⟨q1, q2⟩ := q
    by_cases hq : a = q1
    · subst hq; simp [List.lookup] at h
    · simp only [List.lookup, show (a == q1) = false from beq_false_of_ne hq] at h
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact hq hpa.symm
      · exact ih h hp'

/-- The exceptions leave alone a word that is no key. -/
theorem cpExc_nokey {X : List (ℕ × ℕ)} {near : List (ℕ × ℕ × Bool)}
    (hX : lgExcOK X near = true) (m : Mode) (ux : BitVec 32) (hk : keyOK ux.toNat = false)
    (r : Binary32) : cpExc m X ux r = r := by
  rcases cpExc_cases m X ux r with ⟨h, -⟩ | ⟨p, hp, hpu, -⟩
  · exact h
  · exfalso
    have := List.all_eq_true.1 hX p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨hp32, hko⟩, -⟩ := this
    have hux : ux.toNat = p.1 := by rw [hpu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32]
    rw [hux] at hk
    rw [hk] at hko
    exact Bool.false_ne_true hko

/-- The exceptions leave alone a word not listed in `near`. -/
theorem cpExc_unlisted {X : List (ℕ × ℕ)} {near : List (ℕ × ℕ × Bool)}
    (hX : lgExcOK X near = true) (m : Mode) {x : Binary32}
    (hl : near.lookup (ExecFloat.Binary.toNatBits x) = none) (r : Binary32) :
    cpExc m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) r = r := by
  have hw := F32.bits32_lt x
  rcases cpExc_cases m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) r
    with ⟨h, -⟩ | ⟨p, hp, hpu, -⟩
  · exact h
  · exfalso
    have := List.all_eq_true.1 hX p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨hp32, -⟩, hc⟩ := this
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
        Nat.mod_eq_of_lt hp32] at this
    rw [← hpx, hl] at hc
    exact Bool.false_ne_true hc

/-- A real within `b` of `l`, whose `b`-ball lies in the cell `n`: in that cell, of the sign
of `l`. -/
theorem cell_of_close {n : ℕ} {y l b : ℝ}
    (h1 : F32.g25 n < |l| - b) (h2 : |l| + b < F32.g25 (n + 1)) (e : |y - l| ≤ b) :
    F32.g25 n < |y| ∧ |y| < F32.g25 (n + 1) ∧ y ≠ 0 ∧ (y < 0 ↔ l < 0) := by
  have hg := g25_nonneg n
  have hlb : b < |l| := by linarith only [h1, hg]
  have a1 := abs_sub_abs_le_abs_sub l y
  have a2 := abs_sub_abs_le_abs_sub y l
  have a3 : |l - y| = |y - l| := abs_sub_comm _ _
  obtain ⟨e1, e2⟩ := abs_le.1 e
  refine ⟨by linarith only [a1, a3, e, h1], by linarith only [a2, e, h2], ?_, ?_⟩
  · intro hy; rw [hy, zero_sub, abs_neg] at e; linarith only [e, hlb]
  · rcases le_or_gt 0 l with hl | hl
    · rw [abs_of_nonneg hl] at hlb
      constructor
      · intro hy; linarith only [hy, e1, hlb]
      · intro h; linarith only [h, hl]
    · rw [abs_of_neg hl] at hlb
      exact ⟨fun _ => hl, fun _ => by linarith only [e2, hlb]⟩

theorem lgB_nonneg (x l : ℝ) : 0 ≤ lgB x l := by
  unfold lgB
  have := abs_nonneg l
  split_ifs <;> positivity

/-- **The ends** of a program with the exceptions `X` around `endsF`: NaN, `±0`, `±∞`, `1`, `2` and the negative integers. -/
theorem excEnds {X : List (ℕ × ℕ)} {near : List (ℕ × ℕ × Bool)} (hX : lgExcOK X near = true)
    (m : Mode) (k : BitVec 32 → Binary32) :
    LgammaEnds32 (fun x => cpExc m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (k (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))) := by
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx n hn hv => ?_⟩
  · dsimp only
    rw [cpExc_nokey hX m _ (by
      have hn := F32.nan_ax hx
      rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
      rw [F32.word32_toNat]; unfold keyOK
      simp only [show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 by omega,
        decide_false, Bool.and_false, Bool.false_and])]
    exact endsF_nan hx _
  · dsimp only
    rw [cpExc_nokey hX m _ (by decide)]; exact endsF_const.1 _
  · dsimp only
    rw [cpExc_nokey hX m _ (by decide)]; exact endsF_const.2.1 _
  · dsimp only
    rw [cpExc_nokey hX m _ (by decide)]; exact endsF_const.2.2.1 _
  · dsimp only
    rw [cpExc_nokey hX m _ (by decide)]; exact endsF_const.2.2.2.1 _
  · dsimp only
    rw [cpExc_nokey hX m _ (by decide)]; exact endsF_const.2.2.2.2.1 _
  · dsimp only
    rw [cpExc_nokey hX m _ (by decide)]; exact endsF_const.2.2.2.2.2 _
  · obtain ⟨hs, hi⟩ := Mathri.Tgamma.pole_word hx hn hv
    dsimp only
    rw [cpExc_nokey hX m _ (by
      rw [F32.word32_toNat] at hs ⊢
      have ha := F32.word_abs_toNat _ (F32.bits32_lt x)
      unfold keyOK
      rw [show decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) = true from decide_eq_true hs, hi]
      simp only [Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_and])]
    exact endsF_pole hx hn hv _

end Mathri.Lgamma
