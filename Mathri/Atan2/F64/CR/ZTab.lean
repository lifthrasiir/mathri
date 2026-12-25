/-
The check of the rows of the two-stage binary64 `atan2`: rows of four words, `t`, `Th`, `Tl` and `0`.
For `j < 225`, `t` is `2^(-j/32)` rounded to a multiple of `2^-24` (`t^32·2^j` within `2^-13` of `1`;
products by `t` are exact on split operands) and `Th + Tl` is within `2^-100·arctan t` of `arctan t`,
against FloatLib's enclosure; from row 225 on the words are `0`. All in rational arithmetic, for the
kernel (`z2Slot`, `z2Row_of`).
-/
module

public import Mathri.Atan.F64.CR.FastTable
public import Mathri.F64.Split
import Mathri.Atan.F64.XTab

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 Mathri.Atan FloatLib.Floats

set_option exponentiation.threshold 2000

/-- What row `j` gives, for the angles over `1/κ`. -/
def Z2Row (T : List (BitVec 64)) (κ : ℝ) (j : ℕ) : Prop :=
  Fin64 (d64 (T.getD (4 * j) 0).toNat) ∧ Fin64 (d64 (T.getD (4 * j + 1) 0).toNat) ∧
    Fin64 (d64 (T.getD (4 * j + 2) 0).toNat) ∧
    ∃ t h l : ℝ, val (d64 (T.getD (4 * j) 0).toNat) = t ∧ val (d64 (T.getD (4 * j + 1) 0).toNat) = h ∧
      val (d64 (T.getD (4 * j + 2) 0).toNat) = l ∧ Mathri.NoFma.IsMul (-24) t ∧
      ((j < 225 ∧ 0 < t ∧ t ≤ 1 ∧ 1 - 1 / 2 ^ 13 ≤ t ^ 32 * 2 ^ j ∧ t ^ 32 * 2 ^ j ≤ 1 + 1 / 2 ^ 13 ∧
          0 < h ∧ |l| ≤ h / 2 ^ 52 ∧ |h + l - κ * Real.arctan t| ≤ Real.arctan t / 2 ^ 99) ∨
        (225 ≤ j ∧ t = 0 ∧ h = 0 ∧ l = 0))

/-- The check of row `j < 225` on its words. -/
def z2Slot (d j : ℕ) (wt wh wl : BitVec 64) : Bool :=
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits wt.toNat : Binary64),
    ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits wh.toNat : Binary64),
    ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits wl.toNat : Binary64) with
  | some t, some h, some l =>
    let E := FloatLib.Numerics.Enclosure.atan t d
    decide (0 < t) && decide (t ≤ 1) && decide (1 - 1 / 2 ^ 13 ≤ t ^ 32 * 2 ^ j) &&
      decide (t ^ 32 * 2 ^ j ≤ 1 + 1 / 2 ^ 13) && decide (0 < h) && decide (|l| ≤ h / 2 ^ 52) &&
      decide (|h + l - E.lo| ≤ E.lo / 2 ^ 100) && decide (|h + l - E.hi| ≤ E.lo / 2 ^ 100) &&
      decide (((t * 2 ^ 24).num : ℚ) = t * 2 ^ 24)
  | _, _, _ => false

/-- The checks of rows `s, …, s + n - 1`. -/
def z2Win (d : ℕ) (T : List (BitVec 64)) (s n : ℕ) : Bool :=
  let W := (T.drop (4 * s)).take (4 * n)
  (List.range n).all fun i =>
    z2Slot d (s + i) (W.getD (4 * i) 0) (W.getD (4 * i + 1) 0) (W.getD (4 * i + 2) 0)

theorem z2_getD_win {T : List (BitVec 64)} {s n i k : ℕ} (hi : i < n) (hk : k < 4) :
    ((T.drop (4 * s)).take (4 * n)).getD (4 * i + k) 0 = T.getD (4 * (s + i) + k) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
    show 4 * s + (4 * i + k) = 4 * (s + i) + k by ring, ← List.getD_eq_getElem?_getD]

theorem z2Win_slot {d s n j : ℕ} {T : List (BitVec 64)} (h : z2Win d T s n = true) (h0 : s ≤ j)
    (h1 : j < s + n) : z2Slot d j (T.getD (4 * j) 0) (T.getD (4 * j + 1) 0) (T.getD (4 * j + 2) 0) = true := by
  have := (List.all_eq_true.1 h) (j - s) (List.mem_range.2 (by omega))
  have e0 := z2_getD_win (T := T) (s := s) (n := n) (i := j - s) (k := 0) (by omega) (by omega)
  rw [add_zero, add_zero] at e0
  rw [e0, z2_getD_win (by omega) (by omega), z2_getD_win (by omega) (by omega),
    show s + (j - s) = j by omega] at this
  exact this

private theorem z2_mul24 {t : ℚ} (h : ((t * 2 ^ 24).num : ℚ) = t * 2 ^ 24) :
    Mathri.NoFma.IsMul (-24) (t : ℝ) := by
  refine ⟨(t * 2 ^ 24).num, ?_⟩
  have := congrArg (Rat.cast (K := ℝ)) h
  push_cast at this
  rw [this, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; ring

/-- **A row** that passes the check. -/
theorem z2Row_of {T : List (BitVec 64)} {d j : ℕ} (hj : j < 225)
    (hS : z2Slot d j (T.getD (4 * j) 0) (T.getD (4 * j + 1) 0) (T.getD (4 * j + 2) 0) = true) :
    Z2Row T 1 j := by
  unfold Z2Row
  generalize T.getD (4 * j) 0 = wt at *
  generalize T.getD (4 * j + 1) 0 = wh at *
  generalize T.getD (4 * j + 2) 0 = wl at *
  unfold z2Slot at hS
  cases ha : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits wt.toNat : Binary64) with
  | none => rw [ha] at hS; exact absurd hS (by simp)
  | some t =>
  cases hb : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits wh.toNat : Binary64) with
  | none => rw [ha, hb] at hS; exact absurd hS (by simp)
  | some h =>
  cases hc : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits wl.toNat : Binary64) with
  | none => rw [ha, hb, hc] at hS; exact absurd hS (by simp)
  | some l =>
  rw [ha, hb, hc] at hS
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hS
  obtain ⟨ft, vt⟩ := of_toRat? ha
  obtain ⟨fh, vh⟩ := of_toRat? hb
  obtain ⟨fl, vl⟩ := of_toRat? hc
  refine ⟨ft, fh, fl, t, h, l, vt, vh, vl, z2_mul24 h9, Or.inl ⟨hj, by exact_mod_cast h1, by exact_mod_cast h2,
    by have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this,
    by have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this, by exact_mod_cast h5, by exact_mod_cast h6, ?_⟩⟩
  obtain ⟨c1, c2⟩ := FloatLib.Numerics.Enclosure.contains_atan t d
  have h7' : |((h + l : ℚ) : ℝ) - (FloatLib.Numerics.Enclosure.atan t d).lo| ≤
      ((FloatLib.Numerics.Enclosure.atan t d).lo : ℝ) / 2 ^ 100 := by exact_mod_cast h7
  have h8' : |((h + l : ℚ) : ℝ) - (FloatLib.Numerics.Enclosure.atan t d).hi| ≤
      ((FloatLib.Numerics.Enclosure.atan t d).lo : ℝ) / 2 ^ 100 := by exact_mod_cast h8
  push_cast at h7' h8'
  have := a64_close_of_encl c1 c2 h7' h8'
  rw [one_mul]
  have h0 : 0 ≤ Real.arctan (t : ℝ) := Real.arctan_nonneg.2 (by exact_mod_cast h1.le)
  linarith only [this, h0]

/-- The rows from 225 on. -/
theorem z2Row_zero {T : List (BitVec 64)} {κ : ℝ} {j : ℕ} (hj : 225 ≤ j)
    (h0 : T.getD (4 * j) 0 = 0) (h1 : T.getD (4 * j + 1) 0 = 0) (h2 : T.getD (4 * j + 2) 0 = 0) :
    Z2Row T κ j := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [Rat.cast_zero] at v
  unfold Z2Row
  rw [h0, h1, h2]
  exact ⟨f, f, f, 0, 0, 0, v, v, v, ⟨0, by simp⟩, Or.inr ⟨hj, rfl, rfl, rfl⟩⟩

end Mathri.Atan2
