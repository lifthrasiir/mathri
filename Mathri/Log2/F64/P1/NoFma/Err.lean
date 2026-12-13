/-
The error of the FMA-free binary64 `p1` kernel (`Mathri.Log2.F64.P1.NoFma.Fn`) on real numbers, with
`u = 2^-53`:

* `two_step`: a product rounded before its sum, against the exact `X + c`;
* `lq64n_tail_real`: the tail, with `w·C0` split into an exact `p` and `pe ≈ w·C0 - p`, within
  `u·|V| + 16u·w² + 4u·|lo| + 2^-71·|w| + 2^-185` of `V = w·(C0 + w·Q) + lo`;
* `lq64n_gen_real`, `lq64n_one_real`: as `lq64_gen_real` and `lq64_one_real`, with that tail, a `w`
  within `u·|w*| + 2^-71` of `w*`, and a `lo` of two roundings.
-/
module

public import Mathri.Log2.F64.P1.Err

@[expose] public section

namespace Mathri.Log2

set_option exponentiation.threshold 2000

/-- **A product rounded before its sum**: `mp = RN(X)`, `a = RN(mp + c)`. -/
theorem two_step {u η X c mp a : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1) (hη : 0 ≤ η)
    (hmp : |mp - X| ≤ u * |X| + η) (ha : |a - (mp + c)| ≤ u * |mp + c| + η) :
    |a - (X + c)| ≤ u * |X + c| + (2 * u * |X| + 3 * η) := by
  have e : mp + c - (X + c) = mp - X := by ring
  have h1 : |mp + c| ≤ |X + c| + (u * |X| + η) := by
    have := abs_sub_abs_le_abs_sub (mp + c) (X + c)
    rw [e] at this; linarith only [this, hmp]
  have h2 : u * |mp + c| ≤ u * |X + c| + u * (u * |X| + η) := by
    have := mul_le_mul_of_nonneg_left h1 hu0; linarith only [this]
  have h3 : u * (u * |X| + η) ≤ u * |X| + η := by
    have hX : 0 ≤ u * |X| + η := by positivity
    have := mul_le_mul_of_nonneg_right hu hX; linarith only [this]
  have := abs_sub_le a (mp + c) (X + c)
  rw [e] at this
  linarith only [this, ha, hmp, h2, h3]

set_option maxHeartbeats 1000000 in
/-- **The tail** `t = RN(p + n)`, `n = RN(pe + m)`, `m = RN(mp + lo)`, `mp = RN(w2·q)`, with `p` within
`2^-23·|C0·w|` of `C0·w` and `pe` within `2^-73·|C0·w| + 2^-190` of `C0·w - p`. -/
theorem lq64n_tail_real {w w2 q Q lo mp m p pe n t C0 : ℝ} (hQ : |Q| ≤ 1)
    (hC0 : |C0| ≤ 3 / 2)
    (h2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + 1 / 2 ^ 1075) (hq : |q - Q| ≤ 3 / 2 ^ 53)
    (hmp : |mp - w2 * q| ≤ 1 / 2 ^ 53 * |w2 * q| + 1 / 2 ^ 1075)
    (hm : |m - (mp + lo)| ≤ 1 / 2 ^ 53 * |mp + lo| + 1 / 2 ^ 1075)
    (hp : |C0 * w - p| ≤ 1 / 2 ^ 23 * (|C0| * |w|))
    (hpe : |pe - (C0 * w - p)| ≤ 1 / 2 ^ 73 * (|C0| * |w|) + 1 / 2 ^ 190)
    (hn : |n - (pe + m)| ≤ 1 / 2 ^ 53 * |pe + m| + 1 / 2 ^ 1075)
    (ht : |t - (p + n)| ≤ 1 / 2 ^ 53 * |p + n| + 1 / 2 ^ 1075) :
    |t - (w * (C0 + w * Q) + lo)| ≤ 1 / 2 ^ 53 * |w * (C0 + w * Q) + lo| + 16 / 2 ^ 53 * (w * w) +
      4 / 2 ^ 53 * |lo| + |w| / 2 ^ 71 + 1 / 2 ^ 185 := by
  have hww : 0 ≤ w * w := mul_self_nonneg w
  rw [abs_of_nonneg hww] at h2
  have hw0 := abs_nonneg w
  have hlo0 := abs_nonneg lo
  have hq1 : |q| ≤ 2 := by have := abs_sub_abs_le_abs_sub q Q; linarith only [this, hq, hQ]
  -- `w2·q` against `w²·Q`
  have e3 : |w2 * q - w * w * Q| ≤ 5 / 2 ^ 53 * (w * w) + 2 / 2 ^ 1075 := by
    have e : w2 * q - w * w * Q = (w2 - w * w) * q + w * w * (q - Q) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hww]
    have a1 := mul_le_mul h2 hq1 (abs_nonneg _) (by positivity)
    have a2 := mul_le_mul_of_nonneg_left hq hww
    linarith only [a1, a2]
  have hwQ : |w * w * Q| ≤ w * w := by
    rw [abs_mul, abs_of_nonneg hww]; exact mul_le_of_le_one_right hww hQ
  have hwq : |w2 * q| ≤ 2 * (w * w) + 2 / 2 ^ 1075 := by
    have := abs_sub_abs_le_abs_sub (w2 * q) (w * w * Q); linarith only [this, e3, hwQ, hww]
  -- `mp`, `m`
  have emp : |mp - w2 * q| ≤ 2 / 2 ^ 53 * (w * w) + 2 / 2 ^ 1075 := by
    have := mul_le_mul_of_nonneg_left hwq (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hmp, this]
  have hmpl : |mp + lo| ≤ 3 * (w * w) + |lo| + 4 / 2 ^ 1075 := by
    have e : mp + lo = (mp - w2 * q) + w2 * q + lo := by ring
    rw [e]
    have a1 := abs_add_le ((mp - w2 * q) + w2 * q) lo
    have a2 := abs_add_le (mp - w2 * q) (w2 * q)
    linarith only [a1, a2, emp, hwq, hww]
  have em : |m - (mp + lo)| ≤ 3 / 2 ^ 53 * (w * w) + 1 / 2 ^ 53 * |lo| + 2 / 2 ^ 1075 := by
    have := mul_le_mul_of_nonneg_left hmpl (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hm, this]
  have EM : |m - (w * w * Q + lo)| ≤ 10 / 2 ^ 53 * (w * w) + 1 / 2 ^ 53 * |lo| + 6 / 2 ^ 1075 := by
    have e : m - (w * w * Q + lo) = (m - (mp + lo)) + (mp - w2 * q) + (w2 * q - w * w * Q) := by ring
    rw [e]
    have a1 := abs_add_le ((m - (mp + lo)) + (mp - w2 * q)) (w2 * q - w * w * Q)
    have a2 := abs_add_le (m - (mp + lo)) (mp - w2 * q)
    linarith only [a1, a2, em, emp, e3]
  have hm1 : |m| ≤ 2 * (w * w) + 2 * |lo| + 6 / 2 ^ 1075 := by
    have a1 := abs_sub_abs_le_abs_sub m (w * w * Q + lo)
    have a2 := abs_add_le (w * w * Q) lo
    have : 1 / 2 ^ 53 * |lo| ≤ |lo| := by linarith only [hlo0]
    linarith only [a1, a2, EM, hwQ, hww, this]
  -- `pe`, `n`
  have hCw : |C0| * |w| ≤ 3 / 2 * |w| := mul_le_mul_of_nonneg_right hC0 hw0
  have Epe : |pe - (C0 * w - p)| ≤ 3 / 2 ^ 74 * |w| + 1 / 2 ^ 190 := by linarith only [hpe, hCw]
  have hpe1 : |pe + m| ≤ |w| / 2 ^ 21 + 1 / 2 ^ 190 + 2 * (w * w) + 2 * |lo| + 6 / 2 ^ 1075 := by
    have e : pe + m = (pe - (C0 * w - p)) + (C0 * w - p) + m := by ring
    rw [e]
    have a1 := abs_add_le ((pe - (C0 * w - p)) + (C0 * w - p)) m
    have a2 := abs_add_le (pe - (C0 * w - p)) (C0 * w - p)
    linarith only [a1, a2, Epe, hp, hCw, hm1, hw0]
  have En : |n - (pe + m)| ≤ |w| / 2 ^ 74 + 1 / 2 ^ 240 + 2 / 2 ^ 53 * (w * w) +
      2 / 2 ^ 53 * |lo| + 2 / 2 ^ 1075 := by
    have := mul_le_mul_of_nonneg_left hpe1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hn, this, hw0]
  -- `t`
  set V := w * (C0 + w * Q) + lo
  have hsplit : p + n - V = (n - (pe + m)) + (pe - (C0 * w - p)) + (m - (w * w * Q + lo)) := by
    simp only [V]; ring
  have hD : |p + n - V| ≤ |n - (pe + m)| + |pe - (C0 * w - p)| + |m - (w * w * Q + lo)| := by
    rw [hsplit]
    have a1 := abs_add_le ((n - (pe + m)) + (pe - (C0 * w - p))) (m - (w * w * Q + lo))
    have a2 := abs_add_le (n - (pe + m)) (pe - (C0 * w - p))
    linarith only [a1, a2]
  have hpn : |p + n| ≤ |V| + |n - (pe + m)| + |pe - (C0 * w - p)| + |m - (w * w * Q + lo)| := by
    have := abs_sub_abs_le_abs_sub (p + n) V; linarith only [this, hD]
  have et : |t - (p + n)| ≤ 1 / 2 ^ 53 * |V| + 1 / 2 ^ 53 * (|n - (pe + m)| +
      |pe - (C0 * w - p)| + |m - (w * w * Q + lo)|) + 1 / 2 ^ 1075 := by
    have := mul_le_mul_of_nonneg_left hpn (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [ht, this]
  have := abs_sub_le t (p + n) V
  linarith only [this, et, hD, En, Epe, EM, hww, hlo0, hw0]

/-- **The general case**, as `lq64_gen_real`. -/
theorem lq64n_gen_real {L Y w ws lo Elo εC εT P0 φ : ℝ} (hL : 69 / 100 ≤ L) (hL1 : L ≤ 1)
    (hY : 1 / 128 ≤ |Y|) (hw : |w| / L ≤ 28 / 100 * |Y|) (hws : |ws| / L ≤ 28 / 100 * |Y|)
    (hwW : |w| ≤ 1 / 54) (hElo : Elo ≤ |Y| / 2 ^ 80) (hlo : |lo| ≤ |Y| / 2 ^ 29)
    (hC : εC ≤ |Y| / 2 ^ 85) (hT : εT ≤ |Y| / 2 ^ 85) (hφ : φ ≤ 1 / 2 ^ 54)
    (hP : |w * P0 - Real.log (1 + w) / L| ≤ φ * |w|)
    (hlw : |Real.log (1 + w)| ≤ |w| / (1 - 1 / 54)) :
    εC + εT + Elo + (1 / 2 ^ 53 * |w * P0 + lo| + 16 / 2 ^ 53 * (w * w) + 4 / 2 ^ 53 * |lo| +
      |w| / 2 ^ 71 + 1 / 2 ^ 185) + φ * |w| + (1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71) / (1 - 1 / 54) / L +
      1 / 2 ^ 1075 ≤ 99 / 100 * (1 / 2 ^ 53) * |Y| := by
  have hL0 : 0 < L := by linarith only [hL]
  have hY0 := abs_nonneg Y
  have hw0 := abs_nonneg w
  have hwL : |w| ≤ |w| / L := by rw [le_div_iff₀ hL0]; nlinarith only [hw0, hL1]
  have hlogL : |Real.log (1 + w) / L| ≤ 54 / 53 * (|w| / L) := by
    rw [abs_div, abs_of_pos hL0]
    have : |Real.log (1 + w)| / L ≤ |w| / (1 - 1 / 54) / L := div_le_div_of_nonneg_right hlw hL0.le
    have e : |w| / (1 - 1 / 54) / L = 54 / 53 * (|w| / L) := by field_simp; ring
    linarith only [this, e]
  have hwP : |w * P0 + lo| ≤ 54 / 53 * (|w| / L) + φ * |w| + |lo| := by
    have := abs_add_le (w * P0) lo
    have h2 := abs_sub_abs_le_abs_sub (w * P0) (Real.log (1 + w) / L)
    linarith only [this, h2, hP, hlogL]
  have hφw : φ * |w| ≤ 1 / 2 ^ 54 * (28 / 100 * |Y|) :=
    mul_le_mul hφ (hwL.trans hw) hw0 (by norm_num)
  have hww : w * w ≤ 1 / 54 * (28 / 100 * |Y|) := by
    rw [← abs_mul_abs_self w]; exact mul_le_mul hwW (hwL.trans hw) hw0 (by norm_num)
  have hwsL : (1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71) / (1 - 1 / 54) / L =
      54 / 53 * (1 / 2 ^ 53 * (|ws| / L)) + 54 / 53 * (1 / 2 ^ 71 / L) := by field_simp; ring
  have hcL : 1 / 2 ^ 71 / L ≤ 1 / 2 ^ 71 * (100 / 69) := by
    rw [div_le_iff₀ hL0]; nlinarith only [hL]
  have hc : (1 : ℝ) / 2 ^ 71 ≤ |Y| / 2 ^ 64 := by
    have : (1 : ℝ) / 2 ^ 71 = 1 / 128 / 2 ^ 64 := by norm_num
    linarith only [this, hY]
  rw [hwsL]
  have hlo0 := abs_nonneg lo
  linarith only [hwP, hφw, hww, hws, hw, hwL, hElo, hlo, hC, hT, hcL, hc, hY0, hY,
    mul_le_mul_of_nonneg_left hwP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)]

/-- **Near `1` with `k = 0`**, as `lq64_one_real`. -/
theorem lq64n_one_real {L w t P0 φ : ℝ} (hL : 69 / 100 ≤ L) (hL1 : L ≤ 1) (hwW : |w| ≤ 1 / 54)
    (hw53 : 1 / 2 ^ 53 ≤ |w|) (hφ : φ ≤ 1 / 2 ^ 54)
    (hP : |w * P0 - Real.log (1 + w) / L| ≤ φ * |w|)
    (hlw : 54 / 55 * |w| ≤ |Real.log (1 + w)|)
    (ht : |t - (w * P0 + 0)| ≤ 1 / 2 ^ 53 * |w * P0 + 0| + 16 / 2 ^ 53 * (w * w) +
      4 / 2 ^ 53 * |(0 : ℝ)| + |w| / 2 ^ 71 + 1 / 2 ^ 185) :
    |t - Real.log (1 + w) / L| ≤ 2 * (1 / 2 ^ 53) * |Real.log (1 + w) / L| := by
  have hL0 : 0 < L := by linarith only [hL]
  set Y := Real.log (1 + w) / L with hYd
  have hw0 := abs_nonneg w
  have hYw : 54 / 55 * |w| ≤ |Y| := by
    rw [hYd, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
    have : 54 / 55 * |w| * L ≤ 54 / 55 * |w| := by nlinarith only [hw0, hL1]
    linarith only [this, hlw]
  simp only [add_zero, abs_zero, mul_zero] at ht
  have hwP : |w * P0| ≤ |Y| + φ * |w| := by
    have := abs_sub_abs_le_abs_sub (w * P0) Y; linarith only [this, hP]
  have hφw : φ * |w| ≤ 1 / 2 ^ 54 * |w| := mul_le_mul_of_nonneg_right hφ hw0
  have hww : w * w ≤ 1 / 54 * |w| := by
    rw [← abs_mul_abs_self w]; exact mul_le_mul_of_nonneg_right hwW hw0
  have hcw : (1 : ℝ) / 2 ^ 185 ≤ |w| / 2 ^ 132 := by
    have : (1 : ℝ) / 2 ^ 185 = 1 / 2 ^ 53 / 2 ^ 132 := by norm_num
    linarith only [this, hw53]
  have := abs_sub_le t (w * P0) Y
  have h1 := mul_le_mul_of_nonneg_left hwP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  linarith only [this, ht, hP, h1, hww, hφw, hcw, hYw, hw0]

end Mathri.Log2
