/-
The terms of the exponent of the density on either side of the mean, from the exponent's size (`size_big`, `size_mix`), for `x ≤ 1/2`.
-/
module

public import Mathri.Special.BetaincReg.Expo
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv

open Mathri.Special.BetaincReg

variable {a b x N : ℝ} {c d e : Bool}

/-- Below 0. -/
theorem log_neg2 {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : Real.log (1 - u) ≤ -u - u ^ 2 / 2 := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := u) (by rwa [abs_of_nonneg h0])
  have := h.summable.sum_le_tsum (Finset.range 2) (fun i _ => by positivity)
  rw [h.tsum_eq] at this
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  norm_num at this ⊢; linarith only [this]

/-- Above 0. -/
theorem log_up2 {u : ℝ} (h0 : 0 ≤ u) : Real.log (1 + u) ≤ u - u ^ 2 / (2 * (1 + u)) := by
  have p : 0 < 1 + u := by linarith only [h0]
  have v1 : u / (1 + u) < 1 := by rw [div_lt_one p]; linarith only
  have v0 : 0 ≤ u / (1 + u) := by positivity
  have s : 0 < √(1 + u) := Real.sqrt_pos.2 p
  have k : Real.log (1 + u) ≤ √(1 + u) - 1 / √(1 + u) := by
    have q := Real.sq_sqrt p.le
    have s1 : 1 ≤ √(1 + u) := Real.one_le_sqrt.2 (by linarith only [h0])
    have l : Real.log (1 + u) = 2 * Real.log √(1 + u) := by rw [Real.log_sqrt p.le]; ring
    have m0 := Real.log_nonneg s1
    have := Real.self_le_sinh_iff.2 m0
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log s] at this
    rw [l]; rw [one_div]; linarith only [this]
  refine k.trans ?_
  obtain ⟨t, ht⟩ : ∃ t, t = √(1 + u) := ⟨_, rfl⟩
  have q : t ^ 2 = 1 + u := by rw [ht]; exact Real.sq_sqrt p.le
  rw [← ht] at s ⊢
  have t1 : 1 ≤ t := by rw [ht]; exact Real.one_le_sqrt.2 (by linarith only [h0])
  have hu : u = t ^ 2 - 1 := by linarith only [q]
  rw [hu, show 2 * (1 + (t ^ 2 - 1)) = 2 * t ^ 2 by ring, ← sub_nonneg,
    show t ^ 2 - 1 - (t ^ 2 - 1) ^ 2 / (2 * t ^ 2) - (t - 1 / t) = (t - 1) ^ 3 * (t + 1) / (2 * t ^ 2) by field_simp; ring]
  have := sub_nonneg.2 t1
  positivity

/-- **Both large**, away from the mean. -/
theorem size_big (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1 / 2) (hm : b * x + a * (1 - x) ≤ 307 / 100 * |(a + b) * x - a|)
    (hN : -N ≤ tA true true a b x + tB true true a b x) :
    |(a + b) * x - a| ≤ 9 * N ∧ |tA true true a b x| + |tB true true a b x| ≤ 19 * N := by
  have y0 : 0 < 1 - x := by linarith only [hx]
  have r0 : 0 < a + b := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (a + b) * x - a := ⟨_, rfl⟩
  have zx : (a + b) * x = a + δ := by rw [hδ]; ring
  have zy : (a + b) * (1 - x) = b - δ := by rw [hδ]; ring
  have px : 0 < a + δ := zx ▸ mul_pos r0 h0
  have py : 0 < b - δ := zy ▸ mul_pos r0 y0
  have bx := mul_pos hb h0
  have ay : a / 2 ≤ a * (1 - x) := by linarith only [mul_le_mul_of_nonneg_left hx ha.le]
  have hd : δ = b * x - a * (1 - x) := by rw [hδ]; ring
  rw [← hδ] at hm ⊢
  have TA : tA true true a b x = a * Real.log (1 + δ / a) := by
    unfold tA hzz oz; simp only [ite_true]; rw [mul_comm x, zx, add_div, div_self ha.ne']
  have TB : tB true true a b x = b * Real.log (1 - δ / b) := by
    unfold tB hzz oz; simp only [ite_true]; rw [mul_comm (1 - x), zy, sub_div, div_self hb.ne']
  rw [TA, TB] at hN ⊢
  have u1 : a * Real.log (1 + δ / a) ≤ δ := by
    have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < 1 + δ / a by rw [← div_self ha.ne', ← add_div]; positivity)) ha.le
    rwa [show a * (1 + δ / a - 1) = δ by field_simp; ring] at this
  have u2 : b * Real.log (1 - δ / b) ≤ -δ := by
    have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < 1 - δ / b by rw [← div_self hb.ne', ← sub_div]; positivity)) hb.le
    rwa [show b * (1 - δ / b - 1) = -δ by field_simp; ring] at this
  have E : |δ| ≤ 9 * (-(a * Real.log (1 + δ / a)) + δ) := by
    rcases lt_or_ge δ 0 with s | s
    · rw [abs_of_neg s] at hm ⊢
      have a4 : a ≤ 9 / 2 * -δ := by linarith only [hm, ay, hd, bx]
      have v1 : -δ / a < 1 := by rw [div_lt_one ha]; linarith only [px]
      have k := mul_le_mul_of_nonneg_left (log_neg2 (div_nonneg (by linarith only [s]) ha.le) v1) ha.le
      rw [show 1 - -δ / a = 1 + δ / a by ring, show a * (-(-δ / a) - (-δ / a) ^ 2 / 2) = δ - δ ^ 2 / a / 2 by field_simp] at k
      have m : -δ / (9 / 2) ≤ δ ^ 2 / a := by
        rw [le_div_iff₀ ha]
        have := mul_le_mul_of_nonneg_left a4 (by linarith only [s] : 0 ≤ -δ); linarith only [this]
      linarith only [k, m]
    · rw [abs_of_nonneg s] at hm ⊢
      have a2 : a ≤ 21 / 10 * δ := by linarith only [hm, ay, hd, s]
      have d0 : 0 < δ := by linarith only [a2, ha]
      have k := mul_le_mul_of_nonneg_left (log_up2 (div_nonneg s ha.le)) ha.le
      rw [show a * (δ / a - (δ / a) ^ 2 / (2 * (1 + δ / a))) = δ - δ ^ 2 / (2 * (a + δ)) by field_simp] at k
      have m : δ / 9 ≤ δ ^ 2 / (2 * (a + δ)) := by
        rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left a2 s; linarith only [this, sq_nonneg δ]
      linarith only [k, m]
  have D1 := le_abs_self δ
  have D2 := neg_abs_le δ
  refine ⟨by linarith only [E, u2, hN], ?_⟩
  have A1 : |a * Real.log (1 + δ / a)| ≤ |δ| + (δ - a * Real.log (1 + δ / a)) := by rw [abs_le]; constructor <;> linarith only [u1, D1, D2]
  have A2 : |b * Real.log (1 - δ / b)| ≤ |δ| + (-δ - b * Real.log (1 - δ / b)) := by rw [abs_le]; constructor <;> linarith only [u2, D1, D2]
  linarith only [A1, A2, E, u2, hN]

private theorem log_lin' {z : ℝ} (h : 0 < z) : Real.log z ≤ z / 32 + 2.466 := by
  have k := Real.log_le_sub_one_of_pos (show 0 < z / 32 by positivity)
  rw [Real.log_div h.ne' (by norm_num), show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow] at k
  have := Real.log_two_lt_d9
  push_cast at k; linarith only [k, this]

/-- `p log z` for a small `p`. -/
private theorem mll {p z M : ℝ} (hp : 0 < p) (hp8 : p ≤ 8) (h : 0 < z) (hz : z ≤ M) (hM : 0 ≤ M) : p * Real.log z ≤ M / 4 + 20 := by
  have k : Real.log z ≤ M / 32 + 2.466 := (log_lin' h).trans (by linarith only [hz])
  refine ((mul_le_mul_of_nonneg_left k hp.le).trans (mul_le_mul_of_nonneg_right hp8 (by linarith only [hM]))).trans ?_
  linarith only []

/-- **One small parameter** at least. -/
theorem size_mix (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1 / 2) (hf : Flg c d e a b) (hs : ¬(8 ≤ a ∧ 8 ≤ b)) (N0 : 0 ≤ N) (hN : -N ≤ sE c d e a b x) :
    |(a + b) * x - a| ≤ 2 * N + 80 ∧ |tA c e a b x| + |tB d e a b x| ≤ 4 * N + 300 := by
  have y0 : 0 < 1 - x := by linarith only [hx]
  have r0 : 0 < a + b := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (a + b) * x - a := ⟨_, rfl⟩
  have zx : (a + b) * x = a + δ := by rw [hδ]; ring
  have zy : (a + b) * (1 - x) = b - δ := by rw [hδ]; ring
  have px : 0 < a + δ := zx ▸ mul_pos r0 h0
  have py : 0 < b - δ := zy ▸ mul_pos r0 y0
  have hh := mul_le_mul_of_nonneg_left hx r0.le
  have tiny : (1 : ℝ) / 2 ^ 40 ≤ 1 / 100 := by norm_num
  have a8 : c = false → a < 8 := fun h => by by_contra hh; rw [hf.c1.2 (not_lt.1 hh)] at h; exact absurd h (by decide)
  have b8 : d = false → b < 8 := fun h => by by_contra hh; rw [hf.d1.2 (not_lt.1 hh)] at h; exact absurd h (by decide)
  rw [← hδ]
  unfold sE tA tB hzz oz ez at hN
  unfold tA tB hzz oz
  have fin : ∀ {A B : ℝ}, |δ| ≤ 2 * N + 80 → -(2 * N + 150) ≤ A → A ≤ 2 * N + 150 → -(2 * N + 150) ≤ B → B ≤ 2 * N + 150 →
      |δ| ≤ 2 * N + 80 ∧ |A| + |B| ≤ 4 * N + 300 := fun {A B} h1 h2 h3 h4 h5 =>
    ⟨h1, by linarith only [abs_le.2 ⟨h2, h3⟩, abs_le.2 ⟨h4, h5⟩]⟩
  cases e with
  | false =>
    have hc : c = false := by cases c with | false => rfl | true => exact absurd (hf.ce rfl) (by decide)
    have hd : d = false := by cases d with | false => rfl | true => exact absurd (hf.de rfl) (by decide)
    subst hc hd
    have r8 := hf.e0 rfl
    simp only [Bool.false_eq_true, ite_false, mul_one, div_one, add_zero] at hN ⊢
    have l1 := mul_nonneg ha.le (neg_nonneg.2 (Real.log_nonpos h0.le (by linarith only [hx])))
    have l2 := mul_nonneg hb.le (neg_nonneg.2 (Real.log_nonpos y0.le (by linarith only [h0])))
    refine fin ?_ ?_ ?_ ?_ ?_
    · rw [abs_le]; constructor <;> linarith only [r8, tiny, ha, hb, px, py, N0]
    all_goals linarith only [l1, l2, hN, N0]
  | true =>
    simp only [ite_true] at hN ⊢
    rw [mul_comm x, mul_comm (1 - x), zx, zy] at hN ⊢
    have u1 : a * Real.log ((a + δ) / a) ≤ δ := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos px ha)) ha.le
      rwa [show a * ((a + δ) / a - 1) = δ by field_simp; ring] at this
    have u2 : b * Real.log ((b - δ) / b) ≤ -δ := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos py hb)) hb.le
      rwa [show b * ((b - δ) / b - 1) = -δ by field_simp; ring] at this
    have e8 := hf.e1 rfl
    have by4 : 1 ≤ b - δ := by linarith only [hh, zy, e8, hδ]
    have t2 := mul_nonneg hb.le (Real.log_nonneg by4)
    cases c with
    | false =>
      have a8 := a8 rfl
      cases d with
      | false =>
        have b8 := b8 rfl
        simp only [Bool.false_eq_true, ite_false, div_one] at hN ⊢
        have k1 := mll ha a8.le px (M := 16) (by linarith only [py, a8, b8]) (by norm_num)
        have k2 := mll hb b8.le py (M := 16) (by linarith only [px, a8, b8]) (by norm_num)
        refine fin ?_ ?_ ?_ ?_ ?_
        · rw [abs_le]; constructor <;> linarith only [px, py, a8, b8, N0]
        all_goals linarith only [k1, k2, t2, hN, N0, ha, hb]
      | true =>
        simp only [Bool.false_eq_true, ite_false, ite_true, div_one] at hN ⊢
        have k1 := mll ha a8.le px (M := 8 + max δ 0) (by linarith only [a8, le_max_left δ 0]) (by linarith only [le_max_right δ 0])
        have D : δ ≤ 3 / 2 * N + 40 := by
          rcases le_total δ 0 with s | s
          · linarith only [s, N0]
          · rw [max_eq_left s] at k1; linarith only [k1, u2, hN, ha, N0]
        have M1 : max δ 0 ≤ 3 / 2 * N + 40 := max_le D (by linarith only [N0])
        refine fin ?_ ?_ ?_ ?_ ?_
        · rw [abs_le]; constructor <;> linarith only [px, a8, D, N0]
        all_goals linarith only [k1, M1, u2, hN, N0, ha, px, a8, D]
    | true =>
      have a8' := hf.c1.1 rfl
      have b9 : b < 8 := by by_contra hh; exact hs ⟨a8', not_lt.1 hh⟩
      have hd : d = false := by
        cases d with
        | false => rfl
        | true => exact absurd (hf.d1.1 rfl) (not_le.2 b9)
      subst hd
      simp only [Bool.false_eq_true, ite_false, ite_true, div_one] at hN ⊢
      have k2 := mll hb b9.le py (M := 8 + max (-δ) 0) (by linarith only [b9, le_max_left (-δ) 0]) (by linarith only [le_max_right (-δ) 0])
      have D : -δ ≤ 3 / 2 * N + 40 := by
        rcases le_total (-δ) 0 with s | s
        · linarith only [s, N0]
        · rw [max_eq_left s] at k2; linarith only [k2, u1, hN, hb, N0]
      have M1 : max (-δ) 0 ≤ 3 / 2 * N + 40 := max_le D (by linarith only [N0])
      refine fin ?_ ?_ ?_ ?_ ?_
      · rw [abs_le]; constructor <;> linarith only [py, b9, D, N0]
      all_goals linarith only [k2, M1, u1, hN, N0, hb, py, b9, D, t2]

/-- **From above.** -/
theorem size_up (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (hf : Flg c d e a b) : sE c d e a b x ≤ 50 := by
  have y0 : 0 < 1 - x := by linarith only [h1]
  have r0 : 0 < a + b := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (a + b) * x - a := ⟨_, rfl⟩
  have zx : (a + b) * x = a + δ := by rw [hδ]; ring
  have zy : (a + b) * (1 - x) = b - δ := by rw [hδ]; ring
  have px : 0 < a + δ := zx ▸ mul_pos r0 h0
  have py : 0 < b - δ := zy ▸ mul_pos r0 y0
  have a8 : c = false → a < 8 := fun h => by by_contra hh; rw [hf.c1.2 (not_lt.1 hh)] at h; exact absurd h (by decide)
  have b8 : d = false → b < 8 := fun h => by by_contra hh; rw [hf.d1.2 (not_lt.1 hh)] at h; exact absurd h (by decide)
  unfold sE tA tB hzz oz ez
  cases e with
  | false =>
    have hc : c = false := by cases c with | false => rfl | true => exact absurd (hf.ce rfl) (by decide)
    have hd : d = false := by cases d with | false => rfl | true => exact absurd (hf.de rfl) (by decide)
    subst hc hd
    simp only [Bool.false_eq_true, ite_false, mul_one, div_one, add_zero]
    have l1 := mul_nonneg ha.le (neg_nonneg.2 (Real.log_nonpos h0.le h1.le))
    have l2 := mul_nonneg hb.le (neg_nonneg.2 (Real.log_nonpos y0.le (by linarith only [h0])))
    linarith only [l1, l2]
  | true =>
    simp only [ite_true]
    rw [mul_comm x, mul_comm (1 - x), zx, zy]
    have u1 : a * Real.log ((a + δ) / a) ≤ δ := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos px ha)) ha.le
      rwa [show a * ((a + δ) / a - 1) = δ by field_simp; ring] at this
    have u2 : b * Real.log ((b - δ) / b) ≤ -δ := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos py hb)) hb.le
      rwa [show b * ((b - δ) / b - 1) = -δ by field_simp; ring] at this
    cases c with
    | false =>
      have a8 := a8 rfl
      cases d with
      | false =>
        have b8 := b8 rfl
        simp only [Bool.false_eq_true, ite_false, div_one]
        have k1 := mll ha a8.le px (M := 16) (by linarith only [py, a8, b8]) (by norm_num)
        have k2 := mll hb b8.le py (M := 16) (by linarith only [px, a8, b8]) (by norm_num)
        linarith only [k1, k2, ha, hb]
      | true =>
        simp only [Bool.false_eq_true, ite_false, ite_true, div_one]
        have k1 := mll ha a8.le px (M := 8 + max δ 0) (by linarith only [a8, le_max_left δ 0]) (by linarith only [le_max_right δ 0])
        rcases le_total δ 0 with s | s
        · rw [max_eq_right s] at k1; linarith only [k1, u2, px]
        · rw [max_eq_left s] at k1; linarith only [k1, u2, ha, s]
    | true =>
      cases d with
      | false =>
        have b8 := b8 rfl
        simp only [Bool.false_eq_true, ite_false, ite_true, div_one]
        have k2 := mll hb b8.le py (M := 8 + max (-δ) 0) (by linarith only [b8, le_max_left (-δ) 0]) (by linarith only [le_max_right (-δ) 0])
        rcases le_total (-δ) 0 with s | s
        · rw [max_eq_right s] at k2; linarith only [k2, u1, py]
        · rw [max_eq_left s] at k2; linarith only [k2, u1, hb, s]
      | true =>
        simp only [ite_true]
        linarith only [u1, u2]

end Mathri.Special.BetaincInv
