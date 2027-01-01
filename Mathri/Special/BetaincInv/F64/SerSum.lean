/-
The series of the logarithmic form (`serA_ok`, `serB_ok`) and its error in three ranges of `b` (`serT_ok`).
-/
module

public import Mathri.Special.BetaincInv.F64.SerLog
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc.F64 Mathri.Special.BetaincReg

variable {a b x H : Binary64} {S η c : ℝ} {N : ℕ}

/-- **The terms 30 to 57.** -/
theorem serA_ok (f : Bool) (O : SrOk a b x S η c) (h : St a b x S η c N 58 H) : St a b x S η c N 30 (serAT f a b x H) := by
  unfold serAT
  refine nx (k := 56) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 54) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 52) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 50) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 48) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 46) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 44) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 42) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 40) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 38) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 36) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 34) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 32) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 30) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  exact h

/-- **The terms 4 to 29.** -/
theorem serB_ok (f : Bool) (O : SrOk a b x S η c) (h : St a b x S η c N 30 H) : St a b x S η c N 4 (serBT f a b x H) := by
  unfold serBT
  refine nx (k := 28) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 26) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 24) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 22) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 20) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 18) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 16) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 14) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 12) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 10) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 8) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 6) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  refine nx (k := 4) O h ?_ (by norm_num) (by norm_num) fun _ h => ?_
  · exact ks_ok (by decide +kernel)
  exact h

/-- No terms. -/
theorem st_zero (O : SrOk a b x S η c) {z : Binary64} (fz : Fin64 z) (hz : val z = 0) (N : ℕ) : St a b x S η c N N z := by
  have h1 := O.η0
  have h2 := O.c0
  exact ⟨fz, 0, by rw [abs_zero]; positivity, by rw [hz, sub_zero, abs_zero]; positivity, fun _ _ => le_rfl, by rw [mul_zero, add_zero]⟩

/-- The error of the series, in `2^-53`: of its terms from the second on, over `(1 - b) x`. -/
noncomputable def sE (b : ℝ) : ℝ := if b ≤ 1 then 23 / 10 else 4 / 5

theorem sE_le {b : ℝ} (h : b ≤ 1) : sE b = 23 / 10 := by unfold sE; split_ifs; rfl
theorem sE_gt {b : ℝ} (h : 1 < b) : sE b = 4 / 5 := by unfold sE; split_ifs with c; exacts [absurd c (not_le.2 h), rfl]

/-- What the program sums in double precision: `Y` completes the terms before it to `N`. -/
def SerT (a b x : ℝ) (T : Binary64) : Prop :=
  Fin64 T ∧ ∃ Y : ℝ, |Y| ≤ 1 / 4 ∧ |val T - Y| ≤ 3 / 2 ^ 53 ∧ |(2 - b) * x| * |val T - Y| ≤ sE b / 2 ^ 53 ∧
    ∃ N, (N = 58 ∨ N = 30 ∧ x ≤ 1 / 4) ∧ 1 / a + (1 - b) * x * (1 / (a + 1) + (2 - b) * x * (1 / (4 + 2 * a) + Y)) = ib a b x N

private theorem one_st (f : Bool) {H' : Binary64} (O : SrOk a b x S η c) (h : St a b x S η c N 4 H')
    {S' R A : ℝ} (hR : |(3 - val b) * val x / 6| ≤ R) (R1 : R ≤ 1 / 4)
    (hS : |(2 - val b) * val x| ≤ S') (hA : ∀ Y : ℝ, |Y| ≤ η / 4 → (S ≤ 26 / 100 → 4 ≤ val b → Y ≤ 0) → |1 / (val a + 3) + Y| ≤ A) (A1 : A ≤ 1)
    (hE : S' * (c / 4 * R + R * (1 / 3 + 702 / 100 * A + 102 / 100 * (η / 4)) + 1 / 2 ^ 25) ≤ sE (val b))
    (hE2 : c / 4 * R + R * (1 / 3 + 702 / 100 * A + 102 / 100 * (η / 4)) + 1 / 2 ^ 25 ≤ 3) (hN : N = 58 ∨ N = 30 ∧ val x ≤ 1 / 4) :
    SerT (val a) (val b) (val x) ((ma f H' (a + d64 0x4008000000000000) (d64 0x3ff0000000000000) * (((d64 0x4008000000000000 - b) * x) * d64 0x3fc5555555555555)) /
      (a + d64 0x4008000000000000)) := by
  obtain ⟨fH, Y, h1, h2, h3', h4⟩ := h
  push_cast at h1 h2 h3'
  obtain ⟨k1, k2⟩ : Fin64 (d64 0x4008000000000000) ∧ val (d64 0x4008000000000000) = 3 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x4008000000000000) (q := 3) (by decide +kernel)
    exact ⟨f, by push_cast at v; exact v⟩
  obtain ⟨c1, c2⟩ : Fin64 (d64 0x3fc5555555555555) ∧ |val (d64 0x3fc5555555555555) - 1 / 6| ≤ 1 / 6 / 2 ^ 53 := by
    have := near_ok (w := 0x3fc5555555555555) (k := 6) (by norm_num) (by decide +kernel)
    push_cast at this; exact this
  obtain ⟨g1, g2⟩ := tp_ok f O.fa O.fb O.fx k1 c1 fH O.a0 O.a1 O.b0 O.b1 O.x0 O.x1 k2 hR (by linarith only [R1]) c2 h1 (by linarith only [O.η1]) h2
    (by have := O.c0; positivity) (by linarith only [O.c1]) (hA Y h1 h3') (by linarith only [A1])
  have a0 := O.a0
  refine ⟨g1, _, ?_, g2.trans (div_le_div_of_nonneg_right hE2 (by positivity)), ?_, N, hN, ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (hR.trans R1) ((hA Y h1 h3').trans A1) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · refine (mul_le_mul hS g2 (abs_nonneg _) ((abs_nonneg _).trans hS)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hE (by positivity)
  · rw [← h4]
    have := ib_two (a := val a) (b := val b) (x := val x) (Y := Y) (k := 2) (by norm_num)
    push_cast at this
    norm_num at this
    rw [show ib (val a) (val b) (val x) 4 + cb (val b) (4 - 1) * val x ^ (4 - 1) * Y = ib (val a) (val b) (val x) 4 + cb (val b) 3 * val x ^ 3 * Y from rfl, ← this]
    unfold stR
    rw [show 1 / (4 + 2 * val a) = 1 / 2 * (1 / (val a + 2)) by field_simp; ring, show val a + 2 + 1 = val a + 3 by ring]
    simp only [ib, cb]
    push_cast
    ring

/-- `|(k - b) x/m|` for small `k x`, `b x`. -/
private theorem co_le {k m b x t : ℝ} (m0 : 0 < m) (k0 : 0 < k) (x0 : 0 < x) (h1 : (k - b) * x ≤ t * m) (h2 : b * x ≤ t * m) : |(k - b) * x / m| ≤ t := by
  rw [abs_div, abs_of_pos m0, div_le_iff₀ m0]
  exact abs_le.2 ⟨by linarith only [h2, mul_pos k0 x0], h1⟩

private theorem if_t (x y : Binary64) : (if true = true then x else y) = x := rfl
private theorem if_f (x y : Binary64) : (if false = true then x else y) = y := rfl

/-- **The series.** -/
theorem serT_ok (f : Bool) (fa : Fin64 a) (fb : Fin64 b) (fx : Fin64 x) (a0 : 0 < val a) (a1 : val a ≤ 1) (b0 : 0 < val b) (b1 : val b ≤ 2 ^ 300) (x0 : 0 < val x)
    (x1 : val x ≤ 1 / 2) (hr : val x * (val a + val b) ≤ 1 + 1 / 2 ^ 30) :
    SerT (val a) (val b) (val x) ((ma f (serBT f a b x (if decide (d64 0x3fd0000000000000 < x) = true then serAT f a b x (d64 0) else d64 0))
      (a + d64 0x4008000000000000) (d64 0x3ff0000000000000) * (((d64 0x4008000000000000 - b) * x) * d64 0x3fc5555555555555)) / (a + d64 0x4008000000000000)) := by
  have bx : val b * val x ≤ 1 + 1 / 2 ^ 30 := by linarith only [hr, mul_pos a0 x0]
  have bx0 := mul_pos b0 x0
  obtain ⟨z1, z2⟩ : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨f, by push_cast at v; exact v⟩
  obtain ⟨q1, q2⟩ : Fin64 (d64 0x3fd0000000000000) ∧ val (d64 0x3fd0000000000000) = 1 / 4 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3fd0000000000000) (q := 1 / 4) (by decide +kernel)
    exact ⟨f, by push_cast at v; exact v⟩
  -- the chain for any range
  have go : ∀ {S η c : ℝ}, SrOk a b x S η c → ∃ N, (N = 58 ∨ N = 30 ∧ val x ≤ 1 / 4) ∧ St a b x S η c N 4
      (serBT f a b x (if decide (d64 0x3fd0000000000000 < x) = true then serAT f a b x (d64 0) else d64 0)) := fun O => by
    cases c : decide (d64 0x3fd0000000000000 < x) with
    | true =>
      have h := serB_ok f O (serA_ok f O (st_zero O z1 z2 58))
      refine ⟨58, .inl rfl, ?_⟩
      rw [if_t]; exact h
    | false =>
      have := of_decide_eq_false c
      rw [lt_iff q1 fx, q2, not_lt] at this
      have h := serB_ok f O (st_zero O z1 z2 30)
      refine ⟨30, .inr ⟨rfl, this⟩, ?_⟩
      rw [if_f]; exact h
  have i3 : 1 / 4 ≤ 1 / (val a + 3) ∧ 1 / (val a + 3) ≤ 1 / 3 := ⟨one_div_le_one_div_of_le (by linarith only [a0]) (by linarith only [a1]),
    one_div_le_one_div_of_le (by norm_num) (by linarith only [a0])⟩
  rcases le_or_gt 4 (val b) with b4 | b4
  · have x4 : val x ≤ 2505 / 10000 := by have := mul_le_mul_of_nonneg_right b4 x0.le; linarith only [this, bx]
    have O : SrOk a b x (2505 / 10000) (34 / 100) 4 :=
      { fa := fa, fb := fb, fx := fx, a0 := a0, a1 := a1, b0 := b0, b1 := b1, x0 := x0, x1 := by linarith only [x1]
        hS := fun k hk => by
          have kr : (4 : ℝ) ≤ k := by exact_mod_cast hk
          have := mul_le_mul_of_nonneg_left x4 (by linarith only [kr] : (0 : ℝ) ≤ k)
          exact co_le (by linarith only [kr]) (by linarith only [kr]) x0 (by linarith only [this, bx0]) (by linarith only [bx, kr])
        S1 := by norm_num, η0 := by norm_num, η1 := by norm_num, c0 := by norm_num, c1 := by norm_num, hη := by norm_num, hc := by norm_num }
    obtain ⟨N, hN, h1⟩ := go O
    have hA : ∀ Y : ℝ, |Y| ≤ 34 / 100 / 4 → ((2505 / 10000 : ℝ) ≤ 26 / 100 → 4 ≤ val b → Y ≤ 0) → |1 / (val a + 3) + Y| ≤ 334 / 1000 :=
      fun Y h g => abs_le.2 ⟨by linarith only [(abs_le.1 h).1, i3.1], by linarith only [g (by norm_num) b4, i3.2]⟩
    refine one_st f O h1 (S' := 1 + 1 / 2 ^ 20) (R := 167 / 1000) (A := 334 / 1000) (co_le (by norm_num) (by norm_num) x0 (by linarith only [x4, bx0]) (by linarith only [bx])) (by norm_num)
      (abs_le.2 ⟨by linarith only [bx, x0], by linarith only [x4, bx0]⟩) hA (by norm_num) ?_ (by norm_num) hN
    rw [sE_gt (by linarith only [b4])]; norm_num
  · have O : SrOk a b x (5001 / 10000) (102 / 100) 17 :=
      { fa := fa, fb := fb, fx := fx, a0 := a0, a1 := a1, b0 := b0, b1 := b1, x0 := x0, x1 := by linarith only [x1]
        hS := fun k hk => by
          have kr : (4 : ℝ) ≤ k := by exact_mod_cast hk
          have := mul_le_mul_of_nonneg_left x1 (by linarith only [kr] : (0 : ℝ) ≤ k)
          exact co_le (by linarith only [kr]) (by linarith only [kr]) x0 (by linarith only [this, bx0, kr]) (by linarith only [bx, kr])
        S1 := by norm_num, η0 := by norm_num, η1 := by norm_num, c0 := by norm_num, c1 := by norm_num, hη := by norm_num, hc := by norm_num }
    obtain ⟨N, hN, h1⟩ := go O
    have hA : ∀ Y : ℝ, |Y| ≤ 102 / 100 / 4 → |1 / (val a + 3) + Y| ≤ 6 / 10 := fun Y h =>
      abs_le.2 ⟨by linarith only [(abs_le.1 h).1, i3.1], by linarith only [(abs_le.1 h).2, i3.2]⟩
    rcases le_or_gt (val b) 1 with b2 | b2
    · refine one_st f O h1 (S' := 1) (R := 1 / 4) (A := 6 / 10) (co_le (by norm_num) (by norm_num) x0 (by linarith only [x1, bx0]) (by linarith only [bx])) (by norm_num)
        (abs_le.2 ⟨by linarith only [bx, x0, mul_nonneg (by linarith only [b2] : 0 ≤ 1 - val b) x0.le], by linarith only [x1, bx0]⟩) (fun Y h _ => hA Y h)
        (by norm_num) ?_ (by norm_num) hN
      rw [sE_le b2]; norm_num
    · have m1 := mul_pos (by linarith only [b2] : 0 < val b - 1) x0
      have m2 := mul_nonneg (by linarith only [b4] : 0 ≤ 4 - val b) x0.le
      refine one_st f O h1 (S' := 501 / 1000) (R := 168 / 1000) (A := 6 / 10) (co_le (by norm_num) (by norm_num) x0 (by linarith only [x1, m1]) (by linarith only [bx])) (by norm_num)
        (abs_le.2 ⟨by linarith only [m2, bx], by linarith only [m1, x1]⟩) (fun Y h _ => hA Y h) (by norm_num) ?_ (by norm_num) hN
      rw [sE_gt b2]; norm_num

end Mathri.Special.BetaincInv.F64
