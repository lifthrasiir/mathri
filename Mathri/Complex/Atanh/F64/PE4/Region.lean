/-
The three regions of `mathri_catanh_pe4` (`Mathri.Complex.Atanh.F64.PE4.Core`): the parts of `atanhC` in
the far one and next to the poles, the comparisons that tell them apart, and the terms.
-/
module

public import Mathri.Complex.Atanh.Final
public import Mathri.Log.Spec
public import Mathri.Hypot.Spec
import Mathri.Complex.Atanh.Spec
import Mathri.F64.Exact
import Mathri.F64.Result

@[expose] public section

namespace Mathri.Complex.Atanh.F64.PE4

open FloatLib.Floats
open Mathri.F64 (Fin64 val d64)

/-! ## Real facts -/

/-- Far from the origin `log1p (4a / ((1-a)² + y²)) / 4` is `a / (a² + y²)`. -/
theorem far_re {a y : ℝ} (ha : 0 ≤ a) (h : (2 : ℝ) ^ 200 ≤ a ∨ (2 : ℝ) ^ 200 ≤ |y|) :
    |Real.log (1 + 4 * a / ((1 - a) ^ 2 + y ^ 2)) / 4 - a / (a ^ 2 + y ^ 2)| ≤
      1 / 2 ^ 60 * (a / (a ^ 2 + y ^ 2)) := by
  have hT : (0 : ℝ) < 2 ^ 200 := by positivity
  have hT1 : (2 : ℝ) ^ 100 ≤ 2 ^ 200 := by norm_num
  have h100 : (2 : ℝ) ^ 100 = 1267650600228229401496703205376 := by norm_num
  -- `2^100 a` and `2^100` are at most `a² + y²`
  have h2 : (2 : ℝ) ^ 200 * a ≤ a ^ 2 + y ^ 2 ∧ (2 : ℝ) ^ 200 * 2 ^ 200 ≤ a ^ 2 + y ^ 2 := by
    rcases h with h | h
    · have h3 := mul_le_mul_of_nonneg_right h ha
      have h4 := mul_le_mul_of_nonneg_left h hT.le
      have h5 := sq_nonneg y
      exact ⟨by linarith only [h3, h5], by linarith only [h3, h4, h5]⟩
    · have h3 := mul_le_mul h h hT.le (abs_nonneg y)
      rw [abs_mul_abs_self] at h3
      have h5 := sq_nonneg a
      refine ⟨?_, by linarith only [h3, h5]⟩
      rcases le_total a (2 ^ 200) with h6 | h6
      · have := mul_le_mul_of_nonneg_left h6 hT.le
        linarith only [this, h3, h5]
      · have := mul_le_mul_of_nonneg_right h6 ha
        have h7 := sq_nonneg y
        linarith only [this, h7]
  obtain ⟨h3, h4⟩ := h2
  generalize (2 : ℝ) ^ 200 = T at *
  set S := a ^ 2 + y ^ 2 with hS
  rw [h100] at hT1
  have hS0 : 0 < S := lt_of_lt_of_le (mul_pos hT hT) h4
  have h5 : 1267650600228229401496703205376 * a ≤ S :=
    (mul_le_mul_of_nonneg_right hT1 ha).trans h3
  have h6 : (1267650600228229401496703205376 : ℝ) ≤ S := by
    have := mul_le_mul_of_nonneg_left (le_trans (by norm_num) hT1 : (1 : ℝ) ≤ T) hT.le
    linarith only [this, hT1, h4]
  set D := (1 - a) ^ 2 + y ^ 2 with hD
  have eD : D = S + 1 - 2 * a := by rw [hD, hS]; ring
  have d1 : (1 - 1 / 2 ^ 90) * S ≤ D := by
    rw [eD]
    have : 1 / (2 : ℝ) ^ 90 * S = S / 2 ^ 90 := by ring
    norm_num at this ⊢
    linarith only [h5, ha]
  have d2 : D ≤ (1 + 1 / 2 ^ 90) * S := by rw [eD]; norm_num; linarith only [h6, ha]
  have hD0 : 0 < D := lt_of_lt_of_le (mul_pos (by norm_num) hS0) d1
  set Q := a / S with hQ
  have hQ0 : 0 ≤ Q := div_nonneg ha hS0.le
  have hQa : a = Q * S := by rw [hQ]; field_simp
  set q := 4 * a / D with hq
  have hq0 : 0 ≤ q := by positivity
  have q1 : q ≤ 4 * (1 + 1 / 2 ^ 80) * Q := by
    rw [hq, div_le_iff₀ hD0, hQa]
    have h7 := mul_le_mul_of_nonneg_left d1 (mul_nonneg (show (0 : ℝ) ≤ 4 * (1 + 1 / 2 ^ 80) by
      norm_num) hQ0)
    have h8 : 0 ≤ Q * S := mul_nonneg hQ0 hS0.le
    norm_num at h7 ⊢
    linarith only [h7, h8]
  have q2 : 4 * (1 - 1 / 2 ^ 80) * Q ≤ q := by
    rw [hq, le_div_iff₀ hD0, hQa]
    have h7 := mul_le_mul_of_nonneg_left d2 (mul_nonneg (show (0 : ℝ) ≤ 4 * (1 - 1 / 2 ^ 80) by
      norm_num) hQ0)
    have h8 : 0 ≤ Q * S := mul_nonneg hQ0 hS0.le
    norm_num at h7 ⊢
    linarith only [h7, h8]
  have q3 : Q ≤ 1 / 2 ^ 90 := by
    rw [hQ, div_le_iff₀ hS0]; norm_num; linarith only [h5, ha]
  have hp : 0 < 1 + q := by linarith only [hq0]
  have l1 : Real.log (1 + q) ≤ q := by
    have := Real.log_le_sub_one_of_pos hp; linarith only [this]
  have l2 : q - q ^ 2 ≤ Real.log (1 + q) := by
    have := Real.one_sub_inv_le_log_of_pos hp
    refine le_trans ?_ this
    rw [inv_eq_one_div, one_sub_div hp.ne', le_div_iff₀ hp]
    have := pow_nonneg hq0 3
    linarith only [this]
  have l3 : q ^ 2 ≤ 1 / 2 ^ 80 * q := by
    rw [pow_two]; refine mul_le_mul_of_nonneg_right ?_ hq0
    norm_num at q1 q3 ⊢
    linarith only [q1, q3, hQ0]
  rw [abs_le]
  norm_num at q1 q2 l3 ⊢
  constructor <;> linarith only [q1, q2, l1, l2, l3, hQ0]

/-- Far from the origin the angle is `π`. -/
theorem far_ang {a y : ℝ} (ha : 0 ≤ a) (hy : y ≠ 0)
    (h : (2 : ℝ) ^ 200 ≤ a ∨ (2 : ℝ) ^ 200 ≤ |y|) :
    |ang ((1 - a) * (1 + a) - y ^ 2) (2 * |y|) - Real.pi| ≤ 1 / 2 ^ 60 := by
  have hy0 := abs_pos.2 hy
  have hT : (2 : ℝ) ^ 100 ≤ 2 ^ 200 := by norm_num
  have h1 : (2 : ℝ) ^ 100 ≤ a ^ 2 + |y| ^ 2 ∧ 2 ^ 100 * |y| ≤ a ^ 2 + |y| ^ 2 := by
    have h100 : (1 : ℝ) ≤ 2 ^ 100 := by norm_num
    generalize (2 : ℝ) ^ 200 = T at *
    generalize (2 : ℝ) ^ 100 = U at *
    have ha2 := sq_nonneg a
    have hy2 := sq_nonneg |y|
    rcases h with h | h
    · have h2 : U ≤ a := hT.trans h
      have h3 := mul_le_mul h2 h2 (by linarith only [h100]) ha
      have h4 := mul_le_mul_of_nonneg_left h100 (show 0 ≤ U by linarith only [h100])
      refine ⟨by linarith only [h3, h4, hy2], ?_⟩
      rcases le_total |y| U with h5 | h5
      · have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ U by linarith only [h100])
        linarith only [this, h3, hy2]
      · have := mul_le_mul_of_nonneg_right h5 hy0.le
        linarith only [this, ha2]
    · have h2 : U ≤ |y| := hT.trans h
      have h3 := mul_le_mul_of_nonneg_right h2 hy0.le
      have h4 := mul_le_mul h100 h2 (by linarith only [h100]) (show 0 ≤ U by linarith only [h100])
      exact ⟨by linarith only [h3, h4, ha2,
        mul_le_mul_of_nonneg_left h2 (show 0 ≤ U by linarith only [h100])], by
        linarith only [h3, ha2]⟩
  obtain ⟨h2, h3⟩ := h1
  set N := (1 - a) * (1 + a) - y ^ 2 with hN
  have eN : N = 1 - (a ^ 2 + |y| ^ 2) := by rw [hN, sq_abs]; ring
  have hN0 : N < 0 := by
    have := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2 ^ 100) h2
    rw [eN]; linarith only [this]
  have hw : 0 < 2 * |y| := by linarith only [hy0]
  have e : N / (2 * |y|) = ((2 * |y|) / N)⁻¹ := (inv_div _ _).symm
  have hneg : 2 * |y| / N < 0 := div_neg_of_pos_of_neg hw hN0
  have hp : 0 < 2 * |y| / -N := div_pos hw (by linarith only [hN0])
  have e2 : ang N (2 * |y|) - Real.pi = -Real.arctan (2 * |y| / -N) := by
    rw [ang, e, Real.arctan_inv_of_neg hneg, div_neg, Real.arctan_neg]; ring
  have h4 := Real.arctan_pos.2 hp
  have h5 : Real.arctan (2 * |y| / -N) ≤ 2 * |y| / -N := Real.arctan_le_self hp.le
  rw [e2, abs_neg, abs_of_pos h4]
  refine h5.trans ?_
  rw [div_le_iff₀ (by linarith only [hN0]), eN]
  clear_value N
  generalize a ^ 2 + |y| ^ 2 = S at *
  norm_num at h2 h3 ⊢
  linarith only [h2, h3, hy0]

/-- Near the pole the logarithm is `2 (log 2 - log |y|)`. -/
theorem near_re {y : ℝ} (h0 : y ≠ 0) (h : |y| ≤ 1 / 2 ^ 100) :
    |Real.log (1 + 4 * 1 / ((1 - 1) ^ 2 + y ^ 2)) / 4 - (Real.log 2 - Real.log |y|) / 2| ≤
      1 / 2 ^ 100 := by
  have hy := abs_pos.2 h0
  have hy2 : 0 < y ^ 2 := by positivity
  have e : 1 + 4 * 1 / ((1 - 1) ^ 2 + y ^ 2) = (1 + y ^ 2 / 4) * (2 ^ 2 / |y| ^ 2) := by
    rw [sq_abs]; field_simp; ring
  have hp : 0 < 1 + y ^ 2 / 4 := by positivity
  rw [e, Real.log_mul hp.ne' (by positivity), Real.log_div (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos hp
  have h2 : 0 ≤ Real.log (1 + y ^ 2 / 4) := Real.log_nonneg (by linarith only [hy2])
  have h3 : y ^ 2 ≤ 1 / 2 ^ 100 := by
    rw [← sq_abs, pow_two]
    exact (mul_le_mul h (h.trans (by norm_num)) hy.le (by positivity)).trans (mul_one _).le
  have e2 : (Real.log (1 + y ^ 2 / 4) + (((2 : ℕ) : ℝ) * Real.log 2 - ((2 : ℕ) : ℝ) * Real.log |y|)) / 4 -
      (Real.log 2 - Real.log |y|) / 2 = Real.log (1 + y ^ 2 / 4) / 4 := by push_cast; ring
  rw [e2, abs_of_nonneg (by linarith only [h2])]
  linarith only [h1, h3, hy2]

/-- Near the pole the angle is `π/2`. -/
theorem near_ang {y : ℝ} (h0 : y ≠ 0) (h : |y| ≤ 1 / 2 ^ 100) :
    |ang ((1 - 1) * (1 + 1) - y ^ 2) (2 * |y|) - Real.pi / 2| ≤ 1 / 2 ^ 100 := by
  have hy := abs_pos.2 h0
  have e : ((1 - 1) * (1 + 1) - y ^ 2) / (2 * |y|) = -(|y| / 2) := by
    rw [← sq_abs]; field_simp; ring
  have hp : 0 < |y| / 2 := by linarith only [hy]
  rw [ang, e, Real.arctan_neg, sub_neg_eq_add, add_sub_cancel_left,
    abs_of_pos (Real.arctan_pos.2 hp)]
  exact (Real.arctan_le_self hp.le).trans (by linarith only [h, hy])

/-! ## Steps -/

theorem p_le {m n : ℤ} (h : m ≤ n) : (2 : ℝ) ^ m ≤ 2 ^ n :=
  zpow_le_zpow_right₀ (by norm_num) h

/-- A division by a large `σ`, whose operands carry errors: the absolute one all but vanishes. -/
theorem div_step {X H : Binary64} {n σ k κ j : ℝ} (hX : Fin64 X)
    (h1 : |val X - n| ≤ k * |n| + j) (hH : Rel H σ κ) (hσ : 200 ≤ |σ|) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 1 / 1000) (hk0 : 0 ≤ k) (hk : k ≤ 1 / 1000) (hj0 : 0 ≤ j) (hj : j ≤ 1)
    (hn : |n / σ| ≤ 1) :
    Fin64 (X / H) ∧ |val (X / H) - n / σ| ≤
      (101 / 100 * (k + κ) + 11 / 10 * 2 ^ (-53 : ℤ)) * |n / σ| +
        (1 / 50 * j + 2 ^ (-1074 : ℤ)) := by
  have hσ0 : σ ≠ 0 := abs_pos.1 (by linarith only [hσ])
  obtain ⟨hH0, e1⟩ := div_rel (a := n) (x := n) (j := 0) hσ0 (by linarith only [hκ])
    (by simp) hH.2
  have hv0 := abs_nonneg (n / σ)
  have e2 : |n / val H - n / σ| ≤ 1002 / 1000 * κ * |n / σ| := by
    refine e1.trans (mul_le_mul_of_nonneg_right ?_ hv0)
    rw [zero_add, div_le_iff₀ (by linarith only [hκ])]
    have := mul_le_mul_of_nonneg_left hκ hκ0
    linarith only [this, hκ0]
  have hHb : 100 ≤ |val H| := by
    have h3 := abs_sub_abs_le_abs_sub σ (val H)
    rw [abs_sub_comm] at h3
    have h4 := hH.2.trans (mul_le_mul_of_nonneg_right hκ (abs_nonneg _))
    linarith only [h3, h4, hσ]
  have hHp : 0 < |val H| := by linarith only [hHb]
  have b1 : |n / val H| ≤ 1002 / 1000 * |n / σ| := by
    have h3 := abs_sub_abs_le_abs_sub (n / val H) (n / σ)
    have h4 := mul_le_mul_of_nonneg_right hκ hv0
    linarith only [h3, h4, e2, hv0]
  have e3 : |val X / val H - n / val H| ≤ k * |n / val H| + 1 / 100 * j := by
    rw [← sub_div, abs_div, div_le_iff₀ hHp, abs_div]
    have h3 : k * (|n| / |val H|) * |val H| = k * |n| := by field_simp
    have h4 := mul_le_mul_of_nonneg_left hHb hj0
    rw [add_mul, h3]
    linarith only [h1, h4]
  have e4 : |val X / val H - n / σ| ≤ 1002 / 1000 * (k + κ) * |n / σ| + 1 / 100 * j := by
    have h3 := abs_add_le (val X / val H - n / val H) (n / val H - n / σ)
    rw [sub_add_sub_cancel] at h3
    have h4 := mul_le_mul_of_nonneg_left b1 hk0
    linarith only [h3, h4, e2, e3]
  have b2 : |val X / val H| ≤ 101 / 100 * |n / σ| + 1 / 100 * j := by
    have h3 := abs_sub_abs_le_abs_sub (val X / val H) (n / σ)
    have h4 := mul_le_mul_of_nonneg_right (add_le_add hk hκ) hv0
    linarith only [h3, h4, e4, hv0]
  have hf := F64.div_fin hX hH.1 hH0 (b2.trans (le_trans (by linarith only [hn, hj] : _ ≤ (2 : ℝ))
    (le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ)) (p_le (by norm_num)))))
  refine ⟨hf, ?_⟩
  have h5 := rn_abs_err ⟨hf, F64.div_val hH.1 hf⟩
  have h6 := abs_add_le (val (X / H) - val X / val H) (val X / val H - n / σ)
  rw [sub_add_sub_cancel] at h6
  have hu0 : (0 : ℝ) ≤ 2 ^ (-53 : ℤ) := by positivity
  have hu : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 := by norm_num
  have h7 := mul_le_mul_of_nonneg_left b2 hu0
  have h8 := mul_le_mul_of_nonneg_right hu hj0
  have h9 := mul_nonneg (add_nonneg hk0 hκ0) hv0
  have h10 := mul_nonneg hu0 hv0
  zlin [e4, h5, h6, h7, h8, h9, h10]

/-! ## The regions -/

/-- A part from `2^200` up; `|x| = 1` and `|y| < 2^-300`; on `a = |x|`, `b = |y|`. -/
def far (a b : Binary64) : Bool :=
  if decide (a < d64 0x4c70000000000000) = true then
    if decide (b < d64 0x4c70000000000000) = true then false else true
  else true
def near (a b : Binary64) : Bool :=
  if decide (a < d64 0x3ff0000000000000) = true then false
  else if decide (d64 0x3ff0000000000000 < a) = true then false
  else decide (b < d64 0x2d30000000000000)

/-- `|x|`, up to the sign of a zero. -/
def aF (x : Binary64) : Binary64 := if decide (x < (d64 0 : Binary64)) = true then -x else x

/-- One of two constants by the sign of `x`. -/
def sgnW (m p : ℕ) (x : Binary64) : Binary64 :=
  if decide (x < (d64 0 : Binary64)) = true then d64 m else d64 p

def farRe (h : Binary64 → Binary64 → Binary64) (x y : Binary64) : Binary64 :=
  x * d64 0x3fd0000000000000 / h (x * d64 0x3fe0000000000000) (y * d64 0x3fe0000000000000) /
    h (x * d64 0x3fe0000000000000) (y * d64 0x3fe0000000000000)
def nearRe (lg : Binary64 → Binary64) (x y : Binary64) : Binary64 :=
  (d64 0x3fe62e42fefa39ef - lg (aF y)) * sgnW 0xbfe0000000000000 0x3fe0000000000000 x

def reR (l lg : Binary64 → Binary64) (h : Binary64 → Binary64 → Binary64) (x y : Binary64) :
    Binary64 :=
  if far (aF x) (aF y) = true then farRe h x y
  else if near (aF x) (aF y) = true then nearRe lg x y
  else reF l (aF x) y * sgnW 0xbfd0000000000000 0x3fd0000000000000 x
def imR (t : Binary64 → Binary64 → Binary64) (x y : Binary64) : Binary64 :=
  if far (aF x) (aF y) = true then sgnW 0xbff921fb54442d18 0x3ff921fb54442d18 y
  else if near (aF x) (aF y) = true then sgnW 0xbfe921fb54442d18 0x3fe921fb54442d18 y
  else angF t (aF x) y * d64 0x3fe0000000000000

theorem spec {w : ℕ} {q : ℚ} (h : F64.decodes w q = true) {r : ℝ} (hr : (q : ℝ) = r) :
    Fin64 (d64 w) ∧ val (d64 w) = r := ⟨(F64.of_decodes h).1, (F64.of_decodes h).2.trans hr⟩

theorem zero_spec : Fin64 (d64 0) ∧ val (d64 0) = 0 :=
  spec (q := 0) (by decide +kernel) (by norm_num)

theorem one_spec : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 :=
  spec (q := 1) (by decide +kernel) (by norm_num)

theorem t200 : Fin64 (d64 0x4c70000000000000) ∧ val (d64 0x4c70000000000000) = 2 ^ 200 :=
  spec (q := 2 ^ 200) (by decide +kernel) (by push_cast; rfl)

set_option exponentiation.threshold 400 in
theorem t300 : Fin64 (d64 0x2d30000000000000) ∧
    val (d64 0x2d30000000000000) = 2 ^ (-300 : ℤ) :=
  spec (q := 2 ^ (-300 : ℤ)) (by decide +kernel) (by push_cast; rfl)

section
variable {x y : Binary64}

theorem aF_spec (hx : Fin64 x) : Fin64 (aF x) ∧ val (aF x) = |val x| := by
  unfold aF
  by_cases h : val x < 0
  · rw [ite_eq_left (decide_eq_true ((F64.lt_iff hx zero_spec.1).2 (by rwa [zero_spec.2])))]
    exact ⟨F64.neg_fin hx, by rw [F64.val_neg hx, abs_of_neg h]⟩
  · rw [ite_eq_right (fun h' => h (by
      have := (F64.lt_iff hx zero_spec.1).1 (of_decide_eq_true h'); rwa [zero_spec.2] at this))]
    exact ⟨hx, (abs_of_nonneg (not_lt.1 h)).symm⟩

theorem dlt {a b : Binary64} {r s : ℝ} (ha : Fin64 a ∧ val a = r) (hb : Fin64 b ∧ val b = s) :
    decide (a < b) = true ↔ r < s := by
  rw [decide_eq_true_iff, F64.lt_iff ha.1 hb.1, ha.2, hb.2]

theorem lt_one_iff (hx : Fin64 x) :
    decide (aF x < d64 0x3ff0000000000000) = true ↔ |val x| < 1 := dlt (aF_spec hx) one_spec
theorem gt_one_iff (hx : Fin64 x) :
    decide (d64 0x3ff0000000000000 < aF x) = true ↔ 1 < |val x| := dlt one_spec (aF_spec hx)

theorem far_iff (hx : Fin64 x) (hy : Fin64 y) :
    far (aF x) (aF y) = true ↔ (2 : ℝ) ^ 200 ≤ |val x| ∨ (2 : ℝ) ^ 200 ≤ |val y| := by
  have h1 := dlt (aF_spec hx) t200
  have h2 := dlt (aF_spec hy) t200
  unfold far
  by_cases a : |val x| < 2 ^ 200
  · rw [ite_eq_left (h1.2 a)]
    by_cases b : |val y| < 2 ^ 200
    · rw [ite_eq_left (h2.2 b)]
      exact ⟨fun h => absurd h (by simp), fun h => (h.elim (not_le.2 a) (not_le.2 b)).elim⟩
    · rw [ite_eq_right (fun h => b (h2.1 h))]
      exact ⟨fun _ => .inr (not_lt.1 b), fun _ => rfl⟩
  · rw [ite_eq_right (fun h => a (h1.1 h))]
    exact ⟨fun _ => .inl (not_lt.1 a), fun _ => rfl⟩

theorem near_iff (hx : Fin64 x) (hy : Fin64 y) :
    near (aF x) (aF y) = true ↔ |val x| = 1 ∧ |val y| < 2 ^ (-300 : ℤ) := by
  unfold near
  by_cases a : |val x| < 1
  · rw [ite_eq_left ((lt_one_iff hx).2 a)]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h.1 a.ne⟩
  · rw [ite_eq_right (fun h => a ((lt_one_iff hx).1 h))]
    by_cases b : 1 < |val x|
    · rw [ite_eq_left ((gt_one_iff hx).2 b)]
      exact ⟨fun h => absurd h (by simp), fun h => absurd h.1 b.ne'⟩
    · rw [ite_eq_right (fun h => b ((gt_one_iff hx).1 h)), dlt (aF_spec hy) t300]
      exact ⟨fun h => ⟨le_antisymm (not_lt.1 b) (not_lt.1 a), h⟩, fun h => h.2⟩

theorem sgnW_spec {m p : ℕ} {r : ℝ} (hx : Fin64 x) (hm : Fin64 (d64 m) ∧ val (d64 m) = -r)
    (hp : Fin64 (d64 p) ∧ val (d64 p) = r) :
    Fin64 (sgnW m p x) ∧ val (sgnW m p x) = (if val x < 0 then -1 else 1) * r := by
  unfold sgnW
  by_cases h : val x < 0
  · rw [ite_eq_left ((dlt ⟨hx, rfl⟩ zero_spec).2 h), ite_eq_left h]
    exact ⟨hm.1, by rw [hm.2]; ring⟩
  · rw [ite_eq_right (fun h' => h ((dlt ⟨hx, rfl⟩ zero_spec).1 h')), ite_eq_right h]
    exact ⟨hp.1, by rw [hp.2]; ring⟩

theorem abs_sgn (x v : ℝ) : |(if x < 0 then (-1 : ℝ) else 1) * v| = |v| := by
  split_ifs
  · rw [neg_one_mul, abs_neg]
  · rw [one_mul]

/-- Outside the far and near regions the terms of `Core` apply. -/
theorem dom (hx : Fin64 x) (hy : Fin64 y) (h1 : ¬ far (aF x) (aF y) = true)
    (h2 : ¬ near (aF x) (aF y) = true) : Dom (aF x) y := by
  rw [far_iff hx hy, not_or] at h1
  rw [near_iff hx hy] at h2
  have e : (2 : ℝ) ^ (200 : ℤ) = 2 ^ 200 := by norm_cast
  obtain ⟨fa, va⟩ := aF_spec hx
  refine ⟨fa, hy, va ▸ abs_nonneg _, by rw [va, e]; exact (not_le.1 h1.1).le,
    by rw [e]; exact (not_le.1 h1.2).le, ?_⟩
  rw [va]
  by_cases h : |val x| = 1
  · exact .inr (not_lt.1 fun h' => h2 ⟨h, h'⟩)
  · exact .inl h

/-- `k` units of `2^-53`, relatively, and `j` of the least subnormal, with `k + j ≤ 12.5`. -/
def Near (w : Binary64) (v : ℝ) : Prop := ∃ k j : ℝ, 0 ≤ k ∧ k ≤ 10 ∧ 0 ≤ j ∧ k + j ≤ 25 / 2 ∧
  Fin64 w ∧ |val w - v| ≤ k * 2 ^ (-53 : ℤ) * |v| + j * 2 ^ (-1074 : ℤ)

theorem close_of {w : Binary64} {v k j : ℝ} (hw : Fin64 w)
    (h : |val w - v| ≤ k * 2 ^ (-53 : ℤ) * |v| + j * 2 ^ (-1074 : ℤ)) (hk : 0 ≤ k) (hj : 0 ≤ j)
    (hs : k + j ≤ 16) : F64.Close64 w v 4 := by
  refine close64_of_rel hw (by positivity) hj h ?_
  have e : k * 2 ^ (-53 : ℤ) * 2 ^ (53 : ℤ) = k := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num
  rw [e]; exact hs.trans (by norm_num)

theorem near_of {w : Binary64} {v k j : ℝ} (hw : Fin64 w)
    (h : |val w - v| ≤ k * 2 ^ (-53 : ℤ) * |v| + j * 2 ^ (-1074 : ℤ)) (hk : 0 ≤ k) (hj : 0 ≤ j)
    (hs : k + j ≤ 25 / 2) (hk1 : k ≤ 10 := by norm_num) : Near w v := ⟨k, j, hk, hk1, hj, hs, hw, h⟩

theorem Near.close {w : Binary64} {v : ℝ} (h : Near w v) : F64.Close64 w v 4 := by
  obtain ⟨k, j, hk, -, hj, hs, hw, h⟩ := h
  exact close_of hw h hk hj (hs.trans (by norm_num))

end

end Mathri.Complex.Atanh.F64.PE4
