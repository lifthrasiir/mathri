/-
Two small parameters: the real side of `scT_spec`. `Qr y T`: what is known of a root `y` with `log(y/(1-y)) ≈ -T`; `pick`: the logistic of `T` is
near it; `near_num`, `far_num`: the quotient of the numerator of `TnOk`.
-/
module

public import Mathri.Special.BetaincInv.TinyX
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.Special.BetaincInv

set_option exponentiation.threshold 2000

variable {y T T' z : ℝ}

/-- `log(y/(1-y))` is `-T`, nearly, or `y` is next to an end. -/
def Qr (y T : ℝ) : Prop :=
  |lgt y + T| ≤ 1 / 2 ^ 77 ∧ |lgt y| ≤ 770 ∨ y < 1 / 2 ^ 1100 ∧ 760 ≤ T ∨ 1 - y < 1 / 2 ^ 1100 ∧ T ≤ -760

theorem Qr.symm (h : Qr y T) : Qr (1 - y) (-T) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨by rwa [lgt_co, ← neg_add, abs_neg], by rwa [lgt_co, abs_neg]⟩
  · exact .inr (.inr ⟨by rwa [sub_sub_cancel], by linarith only [h2]⟩)
  · exact .inr (.inl ⟨h1, by linarith only [h2]⟩)

/-- Near `y`, the smaller side. -/
def Nr (z y : ℝ) : Prop := |z - y| ≤ 4 / 2 ^ 53 * y + 3 / 2 ^ 1074 ∧ y ≤ 51 / 100

theorem pick (y0 : 0 < y) (y1 : y < 1) (h : Qr y T) (T0 : 0 ≤ T') (hT : |T' - T| ≤ 1 / 2 ^ 78)
    (hz : |z - 1 / (1 + Real.exp T')| ≤ 7 / 2 / 2 ^ 53 * (1 / (1 + Real.exp T')) + 13 / 5 / 2 ^ 1074) : Nr z y := by
  have t := abs_le.1 hT
  have n78 : (1 : ℝ) / 2 ^ 78 ≤ 1 := by norm_num
  have e0 := Real.exp_pos T'
  rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have L : |lgt y - -T'| ≤ 1 / 2 ^ 76 := by
      have := (abs_add_le _ _).trans (add_le_add h1 hT)
      rw [show lgt y + T + (T' - T) = lgt y - -T' by ring] at this
      exact this.trans (by norm_num)
    have s := logistic_near y0 y1 L (by norm_num)
    rw [neg_neg] at s
    have s2 : 1 / (1 + Real.exp T') ≤ 1 / 2 := by
      rw [div_le_div_iff_of_pos_left one_pos (by positivity) two_pos]
      have := Real.add_one_le_exp T'
      linarith only [this, T0]
    generalize 1 / (1 + Real.exp T') = σ at *
    have s1 := abs_le.1 s
    have n1 : (2 : ℝ) * (1 / 2 ^ 76) ≤ 1 / 2 ^ 20 * (1 / 2 ^ 53) := by norm_num
    have n2 := mul_le_mul_of_nonneg_right n1 y0.le
    have n3 : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
    have := (abs_add_le _ _).trans (add_le_add hz s)
    rw [sub_add_sub_cancel] at this
    refine ⟨?_, ?_⟩
    · linarith only [this, s1.2, n2, n3, y0]
    · linarith only [s1.1, s2, n2, y1]
  · have s2 : 1 / (1 + Real.exp T') ≤ 1 / 2 ^ 1090 := by
      have k : (2 : ℝ) ^ 1090 ≤ Real.exp T' := by
        have := Real.log_two_lt_d9
        rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
        push_cast
        linarith only [this, h2, t.1, n78]
      rw [div_le_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
      linarith only [k]
    have s0 : 0 < 1 / (1 + Real.exp T') := by positivity
    generalize 1 / (1 + Real.exp T') = σ at *
    have hz := abs_le.1 hz
    have n : (2 : ℝ) * (1 / 2 ^ 1090) + 1 / 2 ^ 1100 ≤ 2 / 5 / 2 ^ 1074 := by norm_num
    refine ⟨?_, h1.le.trans (by norm_num)⟩
    rw [abs_le]; constructor <;> linarith only [hz.1, hz.2, s0, s2, n, h1, y0]
  · exact absurd (by linarith only [h2, t.2, n78] : T' < 0) (not_lt.2 T0)

theorem pick0 (y0 : 0 < y) (h : Qr y T) (hT : 1000 ≤ T) : Nr 0 y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a := abs_le.1 h1
    have b := abs_le.1 h2
    have n : (1 : ℝ) / 2 ^ 77 ≤ 1 := by norm_num
    exact absurd hT (not_le.2 (by linarith only [a.2, b.1, n]))
  · refine ⟨?_, h1.le.trans (by norm_num)⟩
    rw [zero_sub, abs_neg, abs_of_pos y0]
    have n : (1 : ℝ) / 2 ^ 1100 ≤ 3 / 2 ^ 1074 := by norm_num
    linarith only [n, h1, y0]
  · exact absurd hT (not_le.2 (by linarith only [h2]))

/-! ## The quotient -/

variable {A B p Z A1 M δ V m0 m1 : ℝ}

/-- What `TnOk` tells of a numerator that may be near 0, and `V = m₀ + m₁`. -/
structure Num (A B p A1 M δ V m0 : ℝ) : Prop where
  A0 : 1 / 2 ^ 1074 ≤ A
  B0 : 0 < B
  B1 : B ≤ 1 / 2 ^ 100
  p0 : 0 < p
  a0 : 1 ≤ A1
  a2 : A1 ≤ 2
  eV : |V - (M + δ)| ≤ 1 / 2 ^ 95 * |M + δ|
  hδ : |δ| ≤ 1 / 2 ^ 850
  hm : |V - m0| ≤ |m0| / 2 ^ 50
  alt : M = 0 ∧ δ = 0 ∨ 1 / 2 ^ 220 ≤ |M| ∨ A = B * p ∧ M = -(A1 * p)

/-- `|M|` and `|V|`. -/
private theorem MV (N : Num A B p A1 M δ V m0) : |M| ≤ 11 / 10 * |V| + 1 / 2 ^ 849 ∧ |V - M| ≤ 1 / 2 ^ 94 * |V| + 1 / 2 ^ 850 * (11 / 10) ∧
    |V| ≤ 11 / 10 * |M| + 1 / 2 ^ 849 := by
  have h1 := N.eV
  have h2 := N.hδ
  have h3 := abs_sub_abs_le_abs_sub (M + δ) V
  rw [abs_sub_comm] at h3
  have h4 := abs_sub_abs_le_abs_sub V (M + δ)
  have h5 := abs_sub_abs_le_abs_sub M (-δ)
  rw [abs_neg, sub_neg_eq_add] at h5
  have h6 := abs_add_le M δ
  have h7 := (abs_add_le (V - (M + δ)) δ)
  rw [show V - (M + δ) + δ = V - M by ring] at h7
  have v0 := abs_nonneg V
  have w0 := abs_nonneg (M + δ)
  have m := abs_nonneg M
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h1, h2, h3, h4, h5, h6, h7, v0, w0, m, (by norm_num : (1 : ℝ) / 2 ^ 849 = 2 * (1 / 2 ^ 850)), (by positivity : (0 : ℝ) < 1 / 2 ^ 850)]

/-- Where `V` is below `2^-840` it is 0 or `B ≥ 2^-240`. -/
private theorem small_V (N : Num A B p A1 M δ V m0) (V0 : V ≠ 0) (h : |V| ≤ 1 / 2 ^ 580) : p ≤ 1 / 2 ^ 578 ∧ A = B * p ∧ p ≤ |M| := by
  obtain ⟨h1, -, -⟩ := MV N
  have hM : |M| ≤ 1 / 2 ^ 578 := h1.trans (by
    have n : (11 : ℝ) / 10 * (1 / 2 ^ 580) + 1 / 2 ^ 849 ≤ 1 / 2 ^ 578 := by norm_num
    linarith only [h, n])
  rcases N.alt with ⟨a1, a2⟩ | a | ⟨a1, a2⟩
  · have := N.eV
    rw [a1, a2, add_zero, sub_zero, abs_zero, mul_zero] at this
    exact absurd (abs_nonpos_iff.1 this) V0
  · exact absurd (a.trans hM) (not_le.2 (by norm_num))
  · have : p ≤ |M| := by
      rw [a2, abs_neg, abs_of_pos (mul_pos (by linarith only [N.a0]) N.p0)]
      exact le_mul_of_one_le_left N.p0.le N.a0
    exact ⟨this.trans hM, a1, this⟩

/-- The quotient below about `1024`. -/
theorem near_num (N : Num A B p A1 M δ V m0) (V0 : V ≠ 0) (h : |m0| / A1 ≤ 2049 / 2 * B + 1 / 2 ^ 1000) :
    1 / 2 ^ 600 ≤ B ∧ |V| / (A1 * B) ≤ 1030 ∧ |V / (A1 * B) - M / (A1 * B)| ≤ 1 / 2 ^ 78 := by
  have a0 : 0 < A1 := by linarith only [N.a0]
  have B0 := N.B0
  have h' := (div_le_iff₀ a0).1 h
  have k := abs_sub_abs_le_abs_sub V m0
  have hV : |V| ≤ (1 + 1 / 2 ^ 50) * ((2049 / 2 * B + 1 / 2 ^ 1000) * A1) := by linarith only [k, N.hm, h', abs_nonneg m0]
  have t0 : 0 < 2049 / 2 * B + 1 / 2 ^ 1000 := by positivity
  have hB : 1 / 2 ^ 600 ≤ B := by
    by_contra c
    have c := not_le.1 c
    have : |V| ≤ 1 / 2 ^ 580 := by
      have h2 := mul_le_mul_of_nonneg_left N.a2 t0.le
      have n : (1 + 1 / 2 ^ 50) * ((2049 / 2 * (1 / 2 ^ 600) + 1 / 2 ^ 1000) * 2) ≤ (1 : ℝ) / 2 ^ 580 := by norm_num
      linarith only [hV, h2, n, c]
    obtain ⟨p1, p2, -⟩ := small_V N V0 this
    have := N.A0
    rw [p2] at this
    exact absurd (this.trans (mul_le_mul c.le p1 N.p0.le (by positivity))) (not_le.2 (by norm_num))
  have s0 : 0 < A1 * B := mul_pos a0 B0
  have e : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 * B := by
    have := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 400)
    exact le_trans (by norm_num) this
  have hV2 : |V| ≤ 1026 * (A1 * B) := by
    have h2 := mul_le_mul_of_nonneg_right (by linarith only [e, B0] : 2049 / 2 * B + 1 / 2 ^ 1000 ≤ 2050 / 2 * B) a0.le
    linarith only [hV, h2, s0]
  refine ⟨hB, by rw [div_le_iff₀ s0]; linarith only [hV2, s0], ?_⟩
  rw [← sub_div, abs_div, abs_of_pos s0, div_le_iff₀ s0]
  obtain ⟨-, g, -⟩ := MV N
  have e2 : (1 : ℝ) / 2 ^ 850 * (11 / 10) ≤ 1 / 2 ^ 200 * (A1 * B) := by
    have := mul_le_mul_of_nonneg_left (hB.trans (le_mul_of_one_le_left B0.le N.a0)) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200)
    exact le_trans (by norm_num) this
  have n : (1 : ℝ) / 2 ^ 94 * 1026 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 78 := by norm_num
  have n' := mul_le_mul_of_nonneg_right n s0.le
  linarith only [g, e2, hV2, n']

/-- The quotient above about `1024`: `M` has the sign of `V`, and is large. -/
theorem far_num (N : Num A B p A1 M δ V m0) (V0 : V ≠ 0) (h : 1022 * B ≤ |m0| / A1) :
    0 < V ∧ 1000 ≤ M / (A1 * B) ∨ V < 0 ∧ M / (A1 * B) ≤ -1000 := by
  have a0 : 0 < A1 := by linarith only [N.a0]
  have B0 := N.B0
  have s0 : 0 < A1 * B := mul_pos a0 B0
  have h' := (le_div_iff₀ a0).1 h
  have k := abs_sub_abs_le_abs_sub m0 V
  rw [abs_sub_comm] at k
  have hV : 1021 * (A1 * B) ≤ |V| := by linarith only [k, N.hm, h', abs_nonneg m0, s0]
  have big : 1 / 2 ^ 840 ≤ |V| := by
    by_contra c
    have c := not_le.1 c
    obtain ⟨-, p2, p3⟩ := small_V N V0 (c.le.trans (by norm_num))
    obtain ⟨h1, -, -⟩ := MV N
    have p4 : p ≤ 1 / 2 ^ 838 := by
      have n : (11 : ℝ) / 10 * (1 / 2 ^ 840) + 1 / 2 ^ 849 ≤ 1 / 2 ^ 838 := by norm_num
      linarith only [p3, h1, c, n]
    have b1 : B ≤ 1 / 2 ^ 840 := by
      have := le_mul_of_one_le_left B0.le N.a0
      linarith only [this, hV, c, B0]
    have := N.A0
    rw [p2] at this
    exact absurd (this.trans (mul_le_mul b1 p4 N.p0.le (by positivity))) (not_le.2 (by norm_num))
  obtain ⟨-, g, -⟩ := MV N
  have g' : |V - M| ≤ 1 / 100 * |V| := by
    have n : (1 : ℝ) / 2 ^ 850 * (11 / 10) ≤ 1 / 200 * (1 / 2 ^ 840) := by norm_num
    linarith only [g, n, big]
  have g2 := abs_le.1 g'
  rcases lt_or_gt_of_ne V0 with c | c
  · right
    rw [abs_of_neg c] at hV g2
    refine ⟨c, ?_⟩
    rw [div_le_iff₀ s0]; linarith only [hV, g2.1, s0]
  · left
    rw [abs_of_pos c] at hV g2
    refine ⟨c, ?_⟩
    rw [le_div_iff₀ s0]; linarith only [hV, g2.2, s0]

/-- The numerator 0. -/
theorem num_zero (N : Num A B p A1 M δ V m0) (V0 : V = 0) : |M / (A1 * B)| ≤ 1 / 2 ^ 78 := by
  have a0 : 0 < A1 := by linarith only [N.a0]
  have B0 := N.B0
  have s0 : 0 < A1 * B := mul_pos a0 B0
  obtain ⟨h1, -, -⟩ := MV N
  rw [V0, abs_zero, mul_zero, zero_add] at h1
  rcases N.alt with ⟨a1, -⟩ | a | ⟨a1, a2⟩
  · rw [a1, zero_div, abs_zero]; positivity
  · exact absurd (a.trans h1) (not_le.2 (by norm_num))
  · have ap := mul_pos a0 N.p0
    rw [a2, abs_neg, abs_of_pos ap] at h1
    have p1 : p ≤ 1 / 2 ^ 849 := (le_mul_of_one_le_left N.p0.le N.a0).trans h1
    have A0 := N.A0
    rw [a1] at A0
    have b1 : 1 / 2 ^ 226 ≤ B := by
      have := mul_le_mul_of_nonneg_left p1 B0.le
      by_contra c
      have c := mul_lt_mul_of_pos_right (not_le.1 c) (by positivity : (0 : ℝ) < 1 / 2 ^ 849)
      have n : (1 : ℝ) / 2 ^ 226 * (1 / 2 ^ 849) ≤ 1 / 2 ^ 1074 := by norm_num
      linarith only [this, c, n, A0]
    rw [a2, neg_div, abs_neg, abs_of_pos (by positivity), show A1 * p / (A1 * B) = p / B by field_simp, div_le_iff₀ B0]
    have := mul_le_mul_of_nonneg_left b1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 78)
    exact p1.trans (le_trans (by norm_num) this)

end Mathri.Special.BetaincInv.F64
