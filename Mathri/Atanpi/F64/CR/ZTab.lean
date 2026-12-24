/-
The check of a double-double table of `arctan(t)/π` on the points `t = a64T2 k`, `k < 1024`, against
the table of `arctan t` (`Mathri.Atan.F64.XData`): `Th + Tl` within `2^-102` of `(th + tl)·piQ`, `piQ`
a rational within `2^-127` of `1/π`, all in rational arithmetic (`piWin`, for the kernel). It gives
`Th + Tl` within `2^-100·arctan t` of `arctan(t)/π` (`piSlot_spec`).
-/
module

public import Mathri.Atan.F64.XTab
import Mathri.Real.PiBounds
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `1/π` to `2^-128`. -/
def piQ : ℚ := 108315241484954818046902227470560947936 / 2 ^ 128

theorem piQ_near : |(piQ : ℝ) - 1 / Real.pi| ≤ 1 / 2 ^ 120 := by
  have h1 := Mathri.Real.piLo270_lt
  have h2 := Mathri.Real.lt_piHi270
  have hp := Real.pi_pos
  have k1 : (1 : ℚ) - Mathri.Real.piLo270 / 2 ^ 120 ≤ piQ * Mathri.Real.piLo270 := by decide +kernel
  have k2 : piQ * Mathri.Real.piHi270 ≤ (1 : ℚ) + Mathri.Real.piLo270 / 2 ^ 120 := by decide +kernel
  have k1' : (1 : ℝ) - Mathri.Real.piLo270 / 2 ^ 120 ≤ piQ * Mathri.Real.piLo270 := by exact_mod_cast k1
  have k2' : (piQ : ℝ) * Mathri.Real.piHi270 ≤ 1 + Mathri.Real.piLo270 / 2 ^ 120 := by exact_mod_cast k2
  have hq : (0 : ℝ) < piQ := by unfold piQ; norm_num
  have m1 := mul_lt_mul_of_pos_left h1 hq
  have m2 := mul_lt_mul_of_pos_left h2 hq
  rw [show (piQ : ℝ) - 1 / Real.pi = (piQ * Real.pi - 1) / Real.pi by field_simp, abs_div,
    abs_of_pos hp, div_le_iff₀ hp, abs_le]
  constructor <;> linarith only [k1', k2', m1, m2, h1]

/-- The words `RN(1/π)`, `RN(1/π - RN(1/π))`: their sum within `2^-100` of `1/π`. -/
theorem ipz_close : |(5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107 : ℝ) - 1 / Real.pi| ≤
    1 / 2 ^ 100 := by
  have h : |(5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107 : ℚ) - piQ| ≤ 1 / 2 ^ 101 := by
    decide +kernel
  have h' : |(5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107 : ℝ) - piQ| ≤ 1 / 2 ^ 101 := by
    have := (Rat.cast_le (K := ℝ)).2 h
    push_cast at this
    exact this
  have := abs_sub_le (5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107 : ℝ) piQ (1 / Real.pi)
  linarith only [this, h', piQ_near]

/-- The check of one slot: words `h`, `l` of `arctan t`, `h'`, `l'` of `arctan(t)/π`. -/
def piSlot (h l h' l' : BitVec 64) : Bool :=
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits h.toNat : Binary64),
    ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits l.toNat : Binary64),
    ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits h'.toNat : Binary64),
    ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits l'.toNat : Binary64) with
  | some a, some b, some c, some d =>
    decide (0 < c) && decide (|d| ≤ c / 2 ^ 52) &&
      decide (|c + d - (a + b) * piQ| ≤ (a + b) / 2 ^ 102)
  | _, _, _, _ => false

/-- The check of slot `k` of the tables. -/
def piSlotAt (Th Tl : List (BitVec 64)) (k : ℕ) : Bool :=
  piSlot (Mathri.Atan.F64.XData.Th.getD k 0) (Mathri.Atan.F64.XData.Tl.getD k 0)
    (Th.getD k 0) (Tl.getD k 0)

/-- The checks of the slots `s, …, s + n - 1`. -/
def piWin (Th Tl : List (BitVec 64)) (s n : ℕ) : Bool :=
  let A := (Mathri.Atan.F64.XData.Th.drop s).take n
  let B := (Mathri.Atan.F64.XData.Tl.drop s).take n
  let C := (Th.drop s).take n
  let D := (Tl.drop s).take n
  (List.range n).all fun i => piSlot (A.getD i 0) (B.getD i 0) (C.getD i 0) (D.getD i 0)

private theorem getD_win {L : List (BitVec 64)} {s n k : ℕ} (h0 : s ≤ k) (h1 : k < s + n) :
    ((L.drop s).take n).getD (k - s) 0 = L.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
    show s + (k - s) = k by omega, ← List.getD_eq_getElem?_getD]

theorem piWin_slot {Th Tl : List (BitVec 64)} {s n k : ℕ} (h : piWin Th Tl s n = true)
    (h0 : s ≤ k) (h1 : k < s + n) : piSlotAt Th Tl k = true := by
  have := (List.all_eq_true.1 h) (k - s) (List.mem_range.2 (by omega))
  rw [getD_win h0 h1, getD_win h0 h1, getD_win h0 h1, getD_win h0 h1] at this
  exact this

/-- **A slot** that passes the check, on words `h`, `l` of any angle `θ`: `θ/π` within `2^-100·θ`. -/
theorem piSlot_real {h l h' l' : BitVec 64} {θ : ℝ}
    (hT : |val (d64 h.toNat) + val (d64 l.toNat) - θ| ≤ θ / 2 ^ 99) (hS : piSlot h l h' l' = true) :
    Fin64 (d64 h'.toNat) ∧ Fin64 (d64 l'.toNat) ∧ 0 < val (d64 h'.toNat) ∧
      |val (d64 l'.toNat)| ≤ val (d64 h'.toNat) / 2 ^ 52 ∧
      |val (d64 h'.toNat) + val (d64 l'.toNat) - θ * (1 / Real.pi)| ≤ θ / 2 ^ 100 := by
  unfold piSlot at hS
  cases ha : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits h.toNat : Binary64) with
  | none => rw [ha] at hS; exact absurd hS (by simp)
  | some a =>
  cases hb : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits l.toNat : Binary64) with
  | none => rw [ha, hb] at hS; exact absurd hS (by simp)
  | some b =>
  cases hc : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits h'.toNat : Binary64) with
  | none => rw [ha, hb, hc] at hS; exact absurd hS (by simp)
  | some c =>
  cases hd : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits l'.toNat : Binary64) with
  | none => rw [ha, hb, hc, hd] at hS; exact absurd hS (by simp)
  | some d =>
  rw [ha, hb, hc, hd] at hS
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨h1, h2⟩, h3⟩ := hS
  obtain ⟨-, va⟩ := of_toRat? ha
  obtain ⟨-, vb⟩ := of_toRat? hb
  obtain ⟨fc, vc⟩ := of_toRat? hc
  obtain ⟨fd, vd⟩ := of_toRat? hd
  rw [va, vb] at hT
  refine ⟨fc, fd, by rw [vc]; exact_mod_cast h1, by rw [vc, vd]; exact_mod_cast h2, ?_⟩
  rw [vc, vd]
  have h3' : |(c : ℝ) + d - (a + b) * piQ| ≤ (a + b) / 2 ^ 102 := by exact_mod_cast h3
  have hq := piQ_near
  have hp3 := Real.pi_gt_three
  have hi : 1 / Real.pi ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hp3.le
  have hi0 : 0 < 1 / Real.pi := by positivity
  have hθ0 : 0 ≤ θ := by
    have := abs_nonneg ((a : ℝ) + b - θ); linarith only [this, hT]
  have k1 : |((a : ℝ) + b - θ) * (1 / Real.pi)| ≤ θ / 2 ^ 99 * (1 / 3) := by
    rw [abs_mul, abs_of_pos hi0]; exact mul_le_mul hT hi hi0.le (by positivity)
  have hab : |(a : ℝ) + b| ≤ θ * (1 + 1 / 2 ^ 99) := by
    have := abs_add_le ((a : ℝ) + b - θ) θ
    rw [sub_add_cancel, abs_of_nonneg hθ0] at this; linarith only [this, hT]
  have k2 : |((a : ℝ) + b) * (piQ - 1 / Real.pi)| ≤ θ * (1 + 1 / 2 ^ 99) * (1 / 2 ^ 120) := by
    rw [abs_mul]; exact mul_le_mul hab hq (abs_nonneg _) (by positivity)
  rw [show (c : ℝ) + d - θ * (1 / Real.pi) = (c + d - (a + b) * piQ) +
    (a + b) * (piQ - 1 / Real.pi) + (a + b - θ) * (1 / Real.pi) by ring]
  have t1 := abs_add_le ((c : ℝ) + d - (a + b) * piQ + (a + b) * (piQ - 1 / Real.pi))
    ((a + b - θ) * (1 / Real.pi))
  have t2 := abs_add_le ((c : ℝ) + d - (a + b) * piQ) ((a + b) * (piQ - 1 / Real.pi))
  have t3 := le_abs_self ((a : ℝ) + b)
  linarith only [t1, t2, t3, h3', k1, k2, hab, hθ0]

/-- **A slot** that passes the check: `arctan(t)/π` within `2^-100·arctan t`. -/
theorem piSlot_spec {Th Tl : List (BitVec 64)} {k : ℕ} (hk : k < 1024)
    (hS : piSlotAt Th Tl k = true) :
    Fin64 (d64 (Th.getD k 0).toNat) ∧ Fin64 (d64 (Tl.getD k 0).toNat) ∧
      0 < val (d64 (Th.getD k 0).toNat) ∧
      |val (d64 (Tl.getD k 0).toNat)| ≤ val (d64 (Th.getD k 0).toNat) / 2 ^ 52 ∧
      |val (d64 (Th.getD k 0).toNat) + val (d64 (Tl.getD k 0).toNat) -
          Real.arctan (a64T2 k) * (1 / Real.pi)| ≤ Real.arctan (a64T2 k) / 2 ^ 100 := by
  obtain ⟨-, -, -, -, hT⟩ := a64X_tab hk
  have h0 : 0 ≤ Real.arctan (a64T2 k) := by
    have := (abs_nonneg _).trans hT; linarith only [this]
  exact piSlot_real (hT.trans (by linarith only [h0])) hS

end Mathri.Atanpi
