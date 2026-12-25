/-
The errors of `B^z - 1` below the overflow, over the reals. With `m = X - 1`, `X = e^a`,
`c = cos θ`, `s = sin θ` and `v = X·(c + is) - 1`,

    re v = m·c - s²/(1 + c) = X·c - 1,   im v = X·s,   ‖v‖² = m² + 2X(1 - c).

The first form, for `c ≥ 0`, cancels only where `m ≥ 0`, and there both terms are small against
`‖v‖`: `0.7·m·c + (1 - c) ≤ ‖v‖` (`mod_sum`). The second, for `c < 0`, does not cancel.

`k` is the relative error of the computed cosine and sine, `u = 2^-53`, and `h = 2^-1075` that of a
rounding among the subnormals.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathri.Complex.Sinh.Rel
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Expm1

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Half the least subnormal. -/
noncomputable def hh : ℝ := 2 ^ (-1075 : ℤ)

theorem hh_pos : 0 < hh := by unfold hh; positivity

theorem hh_le : hh ≤ 1 / 2 ^ 250 := by
  unfold hh
  rw [show (1 : ℝ) / 2 ^ 250 = 2 ^ (-250 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `w` is a rounding of `t`. -/
def Rnd (w t : ℝ) : Prop := |w - t| ≤ uu * |t| + hh

theorem rnd_roundAt (t : ℝ) : Rnd (Model.roundAt F64.fmt t) t := by
  have h := F64.round_err t
  have e1 : F64.u = uu := by unfold F64.u uu; norm_num
  have e2 : F64.η = hh := by unfold F64.η hh; norm_num
  rwa [e1, e2] at h

/-- An error in units of `N` and of half the least subnormal, in ulps of `N`. -/
theorem to_ulp {t N g B e : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B) (h : t ≤ g * uu * N + B * hh)
    (hg : 0 ≤ g) (he : g + B / 2 ≤ e) : t ≤ e * F64.ulp N := by
  have h1 := F64.ulp_ge N
  have h2 := ulp64_ge_sub N
  rw [abs_of_nonneg hN, show (2 : ℝ) ^ (-53 : ℤ) = uu by unfold uu; norm_num] at h1
  have e2 : hh = 2 ^ (-1074 : ℤ) / 2 := by
    unfold hh; rw [show (-1075 : ℤ) = -1074 - 1 by norm_num, zpow_sub_one₀ (by norm_num), div_eq_mul_inv]
  have h3 := mul_le_mul_of_nonneg_left h1 hg
  have h4 := mul_le_mul_of_nonneg_left h2 hB
  have h5 := mul_le_mul_of_nonneg_right he (ulp64_nonneg N)
  rw [e2, mul_assoc g] at h
  rw [add_mul] at h5
  generalize (2 : ℝ) ^ (-1074 : ℤ) = d at *
  generalize uu * N = z at *
  linarith only [h, h3, h4, h5]

/-- The error of a product. -/
theorem prod_abs {a b x y j k da db : ℝ} (hj : 0 ≤ j) (hda : 0 ≤ da) (ha : |a - x| ≤ j * |x| + da)
    (hb : |b - y| ≤ k * |y| + db) :
    |a * b - x * y| ≤ (j + k + j * k) * |x * y| + da * (1 + k) * |y| + db * (1 + j) * |x| + da * db := by
  have e : a * b - x * y = (a - x) * (b - y) + (a - x) * y + x * (b - y) := by ring
  have h1 : |(a - x) * (b - y)| ≤ (j * |x| + da) * (k * |y| + db) := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
  have h2 : |(a - x) * y| ≤ (j * |x| + da) * |y| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have h3 : |x * (b - y)| ≤ |x| * (k * |y| + db) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  rw [e, abs_mul x y]
  refine (abs_add_three _ _ _).trans ?_
  linarith only [h1, h2, h3]

/-- A rounded value and its error. -/
theorem Rnd.err {w t r e : ℝ} (hw : Rnd w t) (h : |t - r| ≤ e) :
    |w - r| ≤ uu * |r| + (1 + uu) * e + hh := by
  have h1 := abs_sub_le w t r
  have h2 := abs_sub_abs_le_abs_sub t r
  have h3 : uu * |t| ≤ uu * (|r| + e) :=
    mul_le_mul_of_nonneg_left (by linarith only [h, h2]) (by unfold uu; positivity)
  unfold Rnd at hw
  linarith only [hw, h1, h3, h]

section

variable {k : ℝ} (hk1 : uu ≤ k) (hk5 : k ≤ 5 * uu)
include hk1 hk5

/-- A factor `a` rounded, a factor `b` within `k`, and the product rounded. -/
theorem prod_rnd {a b w x y : ℝ} (ha : Rnd a x) (hb : |b - y| ≤ k * |y|) (hy : |y| ≤ 1)
    (hw : Rnd w (a * b)) :
    |w - x * y| ≤ (k + 201 / 100 * uu) * |x * y| + 201 / 100 * hh := by
  have hu := uu_eq
  have h0 := hh_pos
  have h1 := prod_abs (a := a) (x := x) (db := 0) (by rw [hu]; norm_num) h0.le ha
    (by rw [add_zero]; exact hb)
  have h2 := hw.err h1
  have hP := abs_nonneg (x * y)
  have h3 : hh * (1 + k) * |y| ≤ hh * (1 + k) * 1 :=
    mul_le_mul_of_nonneg_left hy (mul_nonneg h0.le (by rw [hu] at hk1; linarith only [hk1]))
  have h4 : hh * k ≤ hh * (5 * uu) := mul_le_mul_of_nonneg_left hk5 h0.le
  have h5 := mul_le_mul_of_nonneg_right hk5 hP
  generalize |x * y| = P at *
  rw [hu] at *
  linarith only [h2, h3, h4, h5, h0, hP]

/-- As `prod_rnd`, `b` with an absolute error too. -/
theorem prod_rnd' {a b w x y : ℝ} (ha : Rnd a x) (hb : |b - y| ≤ k * |y| + hh) (hy : |y| ≤ 1)
    (hw : Rnd w (a * b)) :
    |w - x * y| ≤ (k + 201 / 100 * uu) * |x * y| + 202 / 100 * hh + 101 / 100 * hh * |x| := by
  have hu := uu_eq
  have h0 := hh_pos
  have h1 := prod_abs (a := a) (x := x) (by rw [hu]; norm_num) h0.le ha hb
  have h2 := hw.err h1
  have hP := abs_nonneg (x * y)
  have h3 : hh * (1 + k) * |y| ≤ hh * (1 + k) * 1 :=
    mul_le_mul_of_nonneg_left hy (mul_nonneg h0.le (by rw [hu] at hk1; linarith only [hk1]))
  have h4 : hh * k ≤ hh * (5 * uu) := mul_le_mul_of_nonneg_left hk5 h0.le
  have h5 := mul_le_mul_of_nonneg_right hk5 hP
  have h6 : hh * hh ≤ hh * (1 / 2 ^ 250) := mul_le_mul_of_nonneg_left hh_le h0.le
  have h7 := mul_nonneg h0.le (abs_nonneg x)
  generalize |x * y| = P at *
  generalize |x| = Y at *
  rw [hu] at *
  linarith only [h2, h3, h4, h5, h6, h7, h0, hP]

/-- `s²`. -/
private theorem sq_rnd {S Q s : ℝ} (hS : |S - s| ≤ k * |s| + hh) (hQ : Rnd Q (S * S)) :
    |Q - s * s| ≤ (2 * k + 102 / 100 * uu) * (s * s) + 102 / 100 * hh := by
  have hu := uu_eq
  have h0 := hh_pos
  have h1 := prod_abs (by linarith only [hk1, show 0 ≤ uu by rw [hu]; norm_num]) h0.le hS hS
  have h2 := hQ.err h1
  rw [abs_mul_self s] at h2
  have hP := mul_self_nonneg s
  have h5 := mul_le_mul_of_nonneg_right hk5 hP
  have hk0 : 0 ≤ k := le_trans (by rw [hu]; norm_num) hk1
  have h6 : hh * hh ≤ hh * (1 / 2 ^ 250) := mul_le_mul_of_nonneg_left hh_le h0.le
  have h7 : k * k * (s * s) ≤ 5 * uu * (5 * uu) * (s * s) :=
    mul_le_mul_of_nonneg_right (mul_le_mul hk5 hk5 hk0 (by linarith only [hk0, hk5])) hP
  have h8 : hh * |s| ≤ uu / 1000 * (s * s) + 1 / 1000 * hh := by
    rcases le_total |s| (1 / 1000) with h | h
    · have := mul_le_mul_of_nonneg_left h h0.le
      have : 0 ≤ uu / 1000 * (s * s) := mul_nonneg (by rw [hu]; norm_num) hP
      linarith only [this, mul_le_mul_of_nonneg_left h h0.le]
    · have e : s * s = |s| * |s| := (abs_mul_abs_self s).symm
      have h9 : hh * |s| ≤ (uu / 1000 * |s|) * |s| :=
        mul_le_mul_of_nonneg_right (hh_le.trans (le_trans (by rw [hu]; norm_num)
          (mul_le_mul_of_nonneg_left h (by rw [hu]; norm_num)))) (abs_nonneg s)
      rw [e]; linarith only [h9, h0]
  have h9 : hh * k * |s| ≤ hh * |s| * (5 * uu) := by
    have := mul_le_mul_of_nonneg_left hk5 (mul_nonneg h0.le (abs_nonneg s)); linarith only [this]
  have h10 := mul_nonneg h0.le (abs_nonneg s)
  have e2 : (1 + uu) * ((k + k + k * k) * (s * s) + hh * (1 + k) * |s| + hh * (1 + k) * |s| +
      hh * hh) = (1 + uu) * (2 * (k * (s * s)) + k * k * (s * s) + 2 * (hh * |s| + hh * k * |s|) +
      hh * hh) := by ring
  rw [e2] at h2
  rw [add_mul, mul_assoc 2 k]
  generalize k * k * (s * s) = W at *
  generalize k * (s * s) = Y at *
  generalize s * s = P at *
  generalize hh * k * |s| = Z' at *
  generalize hh * |s| = Z at *
  generalize hh * hh = V at *
  rw [hu] at *
  linarith only [h2, h5, h6, h7, h8, h9, h10, h0, hP]

/-- `1 + c`. -/
private theorem one_rnd {C W c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hC : |C - c| ≤ k * |c|)
    (hW : Rnd W (1 + C)) : |W - (1 + c)| ≤ (k / 2 + 101 / 100 * uu) * (1 + c) := by
  have hu := uu_eq
  have h0 := hh_pos
  rw [abs_of_nonneg hc] at hC
  have h2 := hW.err (r := 1 + c) (e := k * c) (by rw [add_sub_add_left_eq_sub]; exact hC)
  rw [abs_of_nonneg (a := 1 + c) (by linarith only [hc])] at h2
  have hk0 : 0 ≤ k := le_trans (by rw [hu]; norm_num) hk1
  have h3 : k * c ≤ k / 2 * (1 + c) := by
    have := mul_nonneg hk0 (sub_nonneg.2 hc1); linarith only [this]
  have h4 := hh_le
  have h5 := mul_le_mul_of_nonneg_right hk5 hc
  rw [add_mul]
  generalize k * c = Y at *
  generalize k / 2 * (1 + c) = T at *
  rw [hu] at *
  norm_num at h4
  linarith only [h2, h3, h4, h5, hc, hc1, h0]

/-- `s²/(1 + c) = 1 - c`. -/
private theorem quot_rnd {Q W D c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hQ : |Q - d * (1 + c)| ≤ (2 * k + 102 / 100 * uu) * (d * (1 + c)) + 102 / 100 * hh)
    (hW : |W - (1 + c)| ≤ (k / 2 + 101 / 100 * uu) * (1 + c)) (hD : Rnd D (Q / W)) :
    0 < W ∧ |D - d| ≤ (5 / 2 * k + 305 / 100 * uu) * d + 204 / 100 * hh := by
  have hu := uu_eq
  have h0 := hh_pos
  have hw : 1 ≤ 1 + c := by linarith only [hc]
  have hk0 : 0 ≤ k := le_trans (by rw [hu]; norm_num) hk1
  have hk' : k ≤ 1 / 2 ^ 50 := hk5.trans (by rw [hu]; norm_num)
  generalize 1 + c = w at *
  have h1 : w * (1 - 4 * uu) ≤ W := by
    have h2 := (abs_le.1 hW).1
    have h3 : (k / 2 + 101 / 100 * uu) * w ≤ (4 * uu) * w :=
      mul_le_mul_of_nonneg_right (by rw [hu] at hk5 ⊢; linarith only [hk5])
        (by linarith only [hw])
    rw [hu] at h2 h3 ⊢
    linarith only [h2, h3]
  have hW0 : 0 < W := lt_of_lt_of_le (mul_pos (by linarith only [hw]) (by rw [hu]; norm_num)) h1
  refine ⟨hW0, ?_⟩
  have h2 : |Q / W - d| ≤ (5 / 2 * k + 204 / 100 * uu) * d + 103 / 100 * hh := by
    have e : Q / W - d = ((Q - d * w) - d * (W - w)) / W := by field_simp; ring
    rw [e, abs_div, abs_of_pos hW0, div_le_iff₀ hW0]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hd]
    have h3 := mul_le_mul_of_nonneg_left hW hd
    have hdw : 0 ≤ d * w := mul_nonneg hd (by linarith only [hw])
    have h4 : ((5 / 2 * k + 204 / 100 * uu) * d + 103 / 100 * hh) * (w * (1 - 4 * uu)) ≤
        ((5 / 2 * k + 204 / 100 * uu) * d + 103 / 100 * hh) * W :=
      mul_le_mul_of_nonneg_left h1 (add_nonneg (mul_nonneg (add_nonneg (by linarith only [hk0])
        (by rw [hu]; norm_num)) hd) (by linarith only [h0]))
    have h5 : hh * 1 ≤ hh * w := mul_le_mul_of_nonneg_left hw h0.le
    have h6 := mul_le_mul_of_nonneg_right hk5 hdw
    refine le_trans ?_ h4
    have e2 : ((5 / 2 * k + 204 / 100 * uu) * d + 103 / 100 * hh) * (w * (1 - 4 * uu)) =
      (1 - 4 * uu) * (5 / 2 * (k * (d * w)) + 204 / 100 * uu * (d * w) + 103 / 100 * (hh * w)) := by
      ring
    have e3 : d * ((k / 2 + 101 / 100 * uu) * w) =
      1 / 2 * (k * (d * w)) + 101 / 100 * uu * (d * w) := by ring
    rw [e3] at h3
    rw [e2]
    rw [add_mul, mul_assoc 2 k] at hQ
    generalize k * (d * w) = Y at *
    generalize d * w = P at *
    generalize hh * w = Z at *
    rw [hu] at *
    linarith only [hQ, h3, h5, h6, hdw, h0]
  have h3 := hD.err h2
  rw [abs_of_nonneg hd] at h3
  have h6 := mul_le_mul_of_nonneg_right hk5 hd
  refine h3.trans ?_
  rw [hu] at *
  linarith only [h6, hd, h0]

/-- **The first form**: `m·c - s²/(1 + c)`, `d = 1 - c`. -/
theorem first_form {M C S m c s A Q W D R : ℝ} (hc : 0 ≤ c) (hcs : s * s + c * c = 1)
    (hM : Rnd M m) (hC : |C - c| ≤ k * |c|) (hS : |S - s| ≤ k * |s| + hh)
    (hA : Rnd A (M * C)) (hQ : Rnd Q (S * S)) (hW : Rnd W (1 + C)) (hD : 0 < W → Rnd D (Q / W))
    (hR : Rnd R (A - D)) :
    |R - (m * c - (1 - c))| ≤ (k + 302 / 100 * uu) * (|m| * c) +
      (5 / 2 * k + 406 / 100 * uu) * (1 - c) + 506 / 100 * hh := by
  have hu := uu_eq
  have h0 := hh_pos
  have hc1 : c ≤ 1 := by
    by_contra h; have := mul_lt_mul'' (not_le.1 h) (not_le.1 h) (by norm_num) (by norm_num)
    linarith only [this, hcs, mul_self_nonneg s]
  have hd : 0 ≤ 1 - c := by linarith only [hc1]
  have h1 := prod_rnd hk1 hk5 hM hC (by rw [abs_of_nonneg hc]; exact hc1) hA
  have h2 := sq_rnd hk1 hk5 hS hQ
  have h3 := one_rnd hk1 hk5 hc hc1 hC hW
  have hW0 : 0 < W := by
    have : (k / 2 + 101 / 100 * uu) * (1 + c) ≤ 1 / 2 * (1 + c) :=
      mul_le_mul_of_nonneg_right (by rw [hu] at hk5 ⊢; linarith only [hk5]) (by linarith only [hc])
    linarith only [this, hc, (abs_le.1 h3).1]
  rw [show s * s = (1 - c) * (1 + c) by linarith only [hcs]] at h2
  obtain ⟨-, h4⟩ := quot_rnd hk1 hk5 hc hd h2 h3 (hD hW0)
  rw [abs_mul, abs_of_nonneg hc] at h1
  have hmc : 0 ≤ |m| * c := mul_nonneg (abs_nonneg _) hc
  have h5 : |A - D - (m * c - (1 - c))| ≤ (k + 201 / 100 * uu) * (|m| * c) + 201 / 100 * hh +
      ((5 / 2 * k + 305 / 100 * uu) * (1 - c) + 204 / 100 * hh) := by
    rw [show A - D - (m * c - (1 - c)) = (A - m * c) - (D - (1 - c)) by ring]
    exact (abs_sub _ _).trans (add_le_add h1 h4)
  have h6 := hR.err h5
  have h7 : |m * c - (1 - c)| ≤ |m| * c + (1 - c) := by
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
  have h8 := mul_le_mul_of_nonneg_right hk5 hmc
  have h9 := mul_le_mul_of_nonneg_right hk5 hd
  refine h6.trans ?_
  generalize 1 - c = d at *
  generalize |m| * c = P at *
  rw [hu] at *
  linarith only [h7, h8, h9, hmc, hd, h0]

/-- **The second form**: `X·c - 1` for `c ≤ 0`. -/
theorem second_form {E C X c P R N : ℝ} (hX : 0 ≤ X) (hc : c ≤ 0) (hc1 : -1 ≤ c)
    (hN : |X * c - 1| ≤ N) (hE : Rnd E X) (hC : |C - c| ≤ k * |c|)
    (hP : Rnd P (E * C)) (hR : Rnd R (P - 1)) :
    |R - (X * c - 1)| ≤ (k + 303 / 100 * uu) * N := by
  have hu := uu_eq
  have h0 := hh_pos
  have h1 := prod_rnd hk1 hk5 hE hC (by rw [abs_of_nonpos hc]; linarith only [hc1]) hP
  have hXc : X * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hX hc
  rw [abs_of_nonpos hXc] at h1
  have h6 := hR.err (r := X * c - 1) (e := (k + 201 / 100 * uu) * -(X * c) + 201 / 100 * hh) (by rw [sub_sub_sub_cancel_right]; exact h1)
  have h7 := hh_le
  have hu0 : 0 ≤ uu := by rw [hu]; norm_num
  have h8 : (k + 201 / 100 * uu) * -(X * c) ≤ (k + 201 / 100 * uu) * N :=
    mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos (by linarith only [hXc])] at hN
                                  linarith only [hN]) (by linarith only [hk1, hu0])
  have hN1 : 1 ≤ N := by
    rw [abs_of_nonpos (by linarith only [hXc])] at hN; linarith only [hN, hXc]
  have h9 := mul_le_mul_of_nonneg_right hk5 (by linarith only [hN1] : 0 ≤ N)
  refine h6.trans ?_
  generalize (k + 201 / 100 * uu) * -(X * c) = Y at *
  norm_num at h7
  rw [hu] at *
  linarith only [h8, h9, hN, hN1, h7, h0]

end

/-- The two terms of the first form against the modulus. -/
theorem mod_sum {m c N : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hN : 0 ≤ N)
    (h : N * N = m * m + 2 * (1 + m) * (1 - c)) (hr : |m * c - (1 - c)| ≤ N) :
    7 / 10 * (|m| * c) + (1 - c) ≤ N := by
  have hd : 0 ≤ 1 - c := by linarith only [hc1]
  rcases le_total 0 m with h0 | h0
  · rw [abs_of_nonneg h0]
    have h1 : m * c ≤ m * 1 := mul_le_mul_of_nonneg_left hc1 h0
    refine le_trans (b := 7 / 10 * m + (1 - c)) (by linarith only [h1]) ?_
    refine abs_le_of_sq_le_sq' ?_ hN |>.2
    have h2 : (1 - c) * (1 - c) ≤ 1 * (1 - c) := mul_le_mul_of_nonneg_right (by linarith only [hc]) hd
    have h3 := mul_nonneg h0 hd
    have h4 := sq_nonneg (7 / 10 * m - (1 - c))
    have h5 := mul_self_nonneg m
    rw [sq N, h]
    linarith only [h2, h3, h4, h5]
  · have h1 : m * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hc
    rw [abs_of_nonpos (by linarith only [h1, hd])] at hr
    rw [abs_of_nonpos h0]
    linarith only [hr, h1]

/-- The real part, in ulps of the modulus, by the first form. -/
theorem first_ulp {t m c N κ : ℝ} (hκ : 1 ≤ κ) (hκ5 : κ ≤ 5) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hN : 0 ≤ N)
    (hmN : |m| ≤ N) (h : N * N = m * m + 2 * (1 + m) * (1 - c)) (hr : |m * c - (1 - c)| ≤ N)
    (ht : t ≤ (κ * uu + 302 / 100 * uu) * (|m| * c) +
      (5 / 2 * (κ * uu) + 406 / 100 * uu) * (1 - c) + 506 / 100 * hh) :
    t ≤ (5 / 2 * κ + 49 / 10) * F64.ulp N := by
  have hu : 0 < uu := by unfold uu; positivity
  have hd : 0 ≤ 1 - c := by linarith only [hc1]
  have hmc : 0 ≤ |m| * c := mul_nonneg (abs_nonneg _) hc
  have h0 := hh_pos
  rcases le_total N (1 / 2 ^ 100) with hs | hs
  · refine to_ulp (g := κ + 305 / 100) (B := 506 / 100) hN (by norm_num) (ht.trans ?_)
      (by linarith only [hκ]) (by linarith only [hκ])
    have h1 : |m| * c ≤ N := (mul_le_of_le_one_right (abs_nonneg m) hc1).trans hmN
    have h2 : 1 - c ≤ N * N := by
      have h3 : -(1 / 2) ≤ m := by
        have := (abs_le.1 (hmN.trans hs)).1; norm_num at this ⊢; linarith only [this]
      have := mul_nonneg (by linarith only [h3] : 0 ≤ 1 + 2 * m) hd
      linarith only [this, h, mul_self_nonneg m]
    have h3 : N * N ≤ 1 / 2 ^ 100 * N := mul_le_mul_of_nonneg_right hs hN
    have h4 := mul_le_mul_of_nonneg_left h1 (by linarith only [hκ] : 0 ≤ κ + 302 / 100)
    have h5 : (5 / 2 * κ + 406 / 100) * (1 - c) ≤ 17 * (1 - c) :=
      mul_le_mul_of_nonneg_right (by linarith only [hκ5]) hd
    norm_num at h3
    have h6 : (κ + 302 / 100) * (|m| * c) + (5 / 2 * κ + 406 / 100) * (1 - c) ≤
        (κ + 305 / 100) * N := by linarith only [h4, h5, h2, h3, hN]
    have h7 := mul_le_mul_of_nonneg_left h6 hu.le
    generalize |m| * c = P at *
    linarith only [h7]
  · refine to_ulp (g := 5 / 2 * κ + 41 / 10) (B := 0) hN le_rfl (ht.trans ?_)
      (by linarith only [hκ]) (by linarith only [hκ])
    have h1 := mod_sum hc hc1 hN h hr
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hκ] : 0 ≤ 5 / 2 * κ + 406 / 100)
    have h3 : (κ + 302 / 100) * (|m| * c) ≤ 7 / 10 * (5 / 2 * κ + 406 / 100) * (|m| * c) :=
      mul_le_mul_of_nonneg_right (by linarith only [hκ]) hmc
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h3 h2) hu.le
    have h5 : 506 / 100 * hh ≤ 4 / 100 * uu * N := by
      refine (mul_le_mul_of_nonneg_left hh_le (by norm_num)).trans (le_trans ?_
        (mul_le_mul_of_nonneg_left hs (by linarith only [hu])))
      rw [uu_eq]; norm_num
    generalize |m| * c = P at *
    linarith only [h4, h5]

end Mathri.Complex.Expm1
