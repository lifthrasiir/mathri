/-
The two reductions of the binary64 `asin_p0` and `acos_p0` on real numbers, before the tail's
roundings:

* `sqA_core` (`|x| < 1/2`): with `w = RN(a²)`, `a + a·w·P(w)` is within `(9/4)·2^-57·a` of
  `arcsin a`. `v·P(v)` is `1/4`-Lipschitz on `[0, 1/4]` (`hb_lip`).
* `sqB_core` (`|x| ≥ 1/2`): with `w` exact, `zh = RN(√w)` and `q = RN(1/w)`,
  `2zh + (w - zh²)·zh·q + 2zh·w·P(w)` is within `4·2^-57·√w` of `2·arcsin √w`: the correction
  `(w - zh²)·zh·q` cancels `2(√w - zh)` to `2^-100·√w`. `sqB_bounds` gives the tail's hypotheses.
* `sq_halve`: `arcsin a = π/2 - 2·arcsin √((1 - a)/2)` on `[0, 1]`.
-/
module

public import Mathri.Atan.F64.P0.SqApprox
public import Mathri.Atan.F64.P0.SqPoly

@[expose] public section

namespace Mathri.Atan

open Mathri.Sinh Mathri.Atan.F64.P0.SqData Mathri.F64

set_option exponentiation.threshold 2000

/-- A Lipschitz constant of `hb l` on `[0, b]`. -/
def hbLip : List ℚ → ℚ → ℚ
  | [], _ => 0
  | _ :: cs, b => hbAbs cs b + b * hbLip cs b

theorem hb_lip (l : List ℚ) {x y : ℝ} {b : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ b) (hy0 : 0 ≤ y)
    (hy1 : y ≤ b) : |hb l x - hb l y| ≤ hbLip l b * |x - y| := by
  induction l with
  | nil => simp [hb, hbLip]
  | cons c cs ih =>
    simp only [hb, hbLip]; push_cast
    have e : (c : ℝ) + x * hb cs x - (c + y * hb cs y) =
        (x - y) * hb cs x + y * (hb cs x - hb cs y) := by ring
    rw [e]
    have h1 : |(x - y) * hb cs x| ≤ |x - y| * (hbAbs cs b : ℝ) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb_abs_le cs hx0 hx1) (abs_nonneg _)
    have h2 : |y * (hb cs x - hb cs y)| ≤ (b : ℝ) * ((hbLip cs b : ℝ) * |x - y|) := by
      rw [abs_mul, abs_of_nonneg hy0]
      exact mul_le_mul hy1 ih (abs_nonneg _) (hy0.trans hy1)
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ |x - y| * (hbAbs cs b : ℝ) + (b : ℝ) * ((hbLip cs b : ℝ) * |x - y|) := add_le_add h1 h2
      _ = _ := by ring

private theorem sq_lip {v v' : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 4) (h0' : 0 ≤ v') (h1' : v' ≤ 1 / 4) :
    |v * hb sqP v - v' * hb sqP v'| ≤ 1 / 4 * |v - v'| := by
  have h := hb_lip (0 :: sqP) (b := 1 / 4) h0 (by norm_num; exact h1) h0' (by norm_num; exact h1')
  simp only [hb, Rat.cast_zero, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have : hbLip (0 :: sqP) (1 / 4) ≤ 1 / 4 := by
    simp only [hbLip, hbAbs, sqP, sqT]; norm_num
  exact ((Rat.cast_le (K := ℝ)).2 this).trans (by norm_num)

/-- **Below `1/2`**: `a + a·w·P(w)` against `arcsin a`, `w = RN(a²)`. -/
theorem sqA_core {a W : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hW0 : 0 ≤ W) (hW1 : W ≤ 1 / 4)
    (hW : |W - a * a| ≤ 1 / 9007199254740992 * |a * a| + 1 / 2 ^ 200) :
    |a + a * W * hb sqP W - Real.arcsin a| ≤ 9 / 4 / 2 ^ 57 * a := by
  have hap := sq_approx (z := a) (by rw [abs_of_nonneg ha0]; exact ha1)
  rw [abs_of_nonneg ha0, sq] at hap
  have ha2 : a * a ≤ 1 / 4 := by nlinarith only [ha0, ha1]
  have ha20 : 0 ≤ a * a := mul_self_nonneg a
  have hL := sq_lip hW0 hW1 ha20 ha2
  have hWa : |W - a * a| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 200 := by
    rw [abs_of_nonneg ha20] at hW; linarith only [hW, ha2]
  have hk : |a * (W * hb sqP W - a * a * hb sqP (a * a))| ≤ a * (1 / 4 * (1 / 2 ^ 55 + 1 / 2 ^ 200)) := by
    rw [abs_mul, abs_of_nonneg ha0]
    exact mul_le_mul_of_nonneg_left (hL.trans (by linarith only [hWa])) ha0
  have e : a + a * W * hb sqP W - Real.arcsin a =
      -(Real.arcsin a - (a + a ^ 3 * hb sqP (a * a))) + a * (W * hb sqP W - a * a * hb sqP (a * a)) := by
    ring
  rw [e]
  have s := abs_add_le (-(Real.arcsin a - (a + a ^ 3 * hb sqP (a * a))))
    (a * (W * hb sqP W - a * a * hb sqP (a * a)))
  rw [abs_neg] at s
  linarith only [s, hap, hk, ha0]

private theorem sq_sqrt_facts {W : ℝ} (hW0 : 1 / 2 ^ 54 ≤ W) (hW1 : W ≤ 1 / 4) :
    0 ≤ √W ∧ √W * √W = W ∧ √W ≤ 1 / 2 ∧ 1 / 2 ^ 27 ≤ √W := by
  have hz0 := Real.sqrt_nonneg W
  have hz2 := Real.mul_self_sqrt (by linarith only [hW0] : (0 : ℝ) ≤ W)
  refine ⟨hz0, hz2, ?_, ?_⟩
  · nlinarith only [hz0, hz2, hW1]
  · by_contra h
    push Not at h
    have := mul_lt_mul'' h h hz0 hz0
    nlinarith only [this, hz2, hW0]

/-- The tail's hypotheses above `1/2`: `|zh·q| ≤ 2^30` and `|(w - zh²)·zh·q| ≤ 2^-50`. -/
theorem sqB_bounds {W zh q : ℝ} (hW0 : 1 / 2 ^ 54 ≤ W) (hW1 : W ≤ 1 / 4) (hzh0 : 0 ≤ zh)
    (hzh1 : zh ≤ 1 / 2) (ezh : |zh - √W| ≤ 1 / 9007199254740992 * √W + 1 / 2 ^ 200)
    (eq : |q - 1 / W| ≤ 1 / 9007199254740992 * |1 / W| + 1 / 2 ^ 200) :
    |zh * q| ≤ 2 ^ 30 ∧ |(W - zh * zh) * (zh * q)| ≤ 1 / 2 ^ 50 := by
  obtain ⟨hz0, hz2, hz1, hz27⟩ := sq_sqrt_facts hW0 hW1
  set z := √W
  have hWp : 0 < W := by linarith only [hW0]
  -- `|q|·w ≤ 2`
  have hqW : |q| * W ≤ 2 := by
    have e : q * W - 1 = (q - 1 / W) * W := by field_simp
    have h1 : |q * W - 1| ≤ (1 / 9007199254740992 * |1 / W| + 1 / 2 ^ 200) * W := by
      rw [e, abs_mul, abs_of_pos hWp]; exact mul_le_mul_of_nonneg_right eq hWp.le
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / W), add_mul, mul_assoc,
      show 1 / W * W = 1 by field_simp] at h1
    have := abs_le_of_sub h1
    rw [abs_mul, abs_of_pos hWp] at this
    linarith only [this, hW1]
  have hr : |zh - z| ≤ 1 / 2 ^ 52 * z := by linarith only [ezh, hz27]
  -- `z·|q| ≤ 2^28`
  have hzq : z * |q| ≤ 2 ^ 28 := by
    have h1 : z * |q| * z ≤ 2 := by
      calc z * |q| * z = |q| * (z * z) := by ring
        _ ≤ 2 := by rw [hz2]; exact hqW
    have h2 : z * |q| * (1 / 2 ^ 27) ≤ z * |q| * z :=
      mul_le_mul_of_nonneg_left hz27 (mul_nonneg hz0 (abs_nonneg q))
    linarith only [h1, h2]
  have hzh2 : zh ≤ 2 * z := by have := abs_le.1 hr; linarith only [this.2, hz27, hz0]
  have hzhq : zh * |q| ≤ 2 ^ 29 := by
    have := mul_le_mul_of_nonneg_right hzh2 (abs_nonneg q)
    linarith only [this, hzq]
  refine ⟨by rw [abs_mul, abs_of_nonneg hzh0]; linarith only [hzhq], ?_⟩
  -- `|w - zh²| ≤ 3·2^-52·w`
  have hD : |W - zh * zh| ≤ 3 / 2 ^ 52 * W := by
    have e : W - zh * zh = (z - zh) * (z + zh) := by rw [← hz2]; ring
    rw [e, abs_mul, abs_sub_comm, abs_of_nonneg (by linarith only [hz0, hzh0] : 0 ≤ z + zh)]
    have := mul_le_mul hr (by linarith only [hzh2] : z + zh ≤ 3 * z) (by linarith only [hz0, hzh0])
      (by positivity)
    rw [← hz2]; linarith only [this]
  rw [abs_mul, abs_mul, abs_of_nonneg hzh0]
  have h1 := mul_le_mul_of_nonneg_right hD (mul_nonneg hzh0 (abs_nonneg q))
  have h2 : 3 / 2 ^ 52 * W * (zh * |q|) = 3 / 2 ^ 52 * zh * (|q| * W) := by ring
  have h3 : 3 / 2 ^ 52 * zh * (|q| * W) ≤ 3 / 2 ^ 52 * (1 / 2) * 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hzh1 (by norm_num)) hqW (by positivity) (by positivity)
  linarith only [h1, h2, h3]

/-- The correction: `2zh + (w - zh²)·zh·q` within `2^-100·√w` of `2√w`. -/
private theorem sq_corr {W zh q : ℝ} (hW0 : 1 / 2 ^ 54 ≤ W) (hW1 : W ≤ 1 / 4)
    (ezh : |zh - √W| ≤ 1 / 9007199254740992 * √W + 1 / 2 ^ 200)
    (eq : |q - 1 / W| ≤ 1 / 9007199254740992 * |1 / W| + 1 / 2 ^ 200) :
    |2 * zh + (W - zh * zh) * (zh * q) - 2 * √W| ≤ 1 / 2 ^ 100 * √W := by
  obtain ⟨hz0, hz2, hz1, hz27⟩ := sq_sqrt_facts hW0 hW1
  set z := √W
  have hWp : 0 < W := by linarith only [hW0]
  have hqW1 : |q * W - 1| ≤ 1 / 2 ^ 52 := by
    have e : q * W - 1 = (q - 1 / W) * W := by field_simp
    have h1 : |q * W - 1| ≤ (1 / 9007199254740992 * |1 / W| + 1 / 2 ^ 200) * W := by
      rw [e, abs_mul, abs_of_pos hWp]; exact mul_le_mul_of_nonneg_right eq hWp.le
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / W), add_mul, mul_assoc,
      show 1 / W * W = 1 by field_simp] at h1
    linarith only [h1, hW1]
  have hqW : |q| * W ≤ 2 := by
    have := abs_le_of_sub hqW1
    rw [abs_mul, abs_of_pos hWp] at this
    linarith only [this]
  set r := zh - z with hrd
  have hr : |r| ≤ 1 / 2 ^ 52 * z := by linarith only [ezh, hz27]
  -- `(z + zh)·zh·q = 2wq + (3zr + r²)q`
  have e1 : (z + zh) * zh * q - 2 = 2 * (q * W - 1) + 3 * (z * r * q) + r * r * q := by
    rw [← hz2, hrd]; ring
  have t1 : |z * r * q| ≤ 2 / 2 ^ 52 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hz0]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (abs_nonneg q)) hz0
    have e : z * (1 / 2 ^ 52 * z * |q|) = 1 / 2 ^ 52 * (|q| * (z * z)) := by ring
    rw [e, hz2] at this
    linarith only [this, hqW]
  have t2 : |r * r * q| ≤ 2 / 2 ^ 104 := by
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hr hr (abs_nonneg r) (by positivity)
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg q)
    have e : 1 / 2 ^ 52 * z * (1 / 2 ^ 52 * z) * |q| = 1 / 2 ^ 104 * (|q| * (z * z)) := by ring
    rw [e, hz2] at this
    linarith only [this, hqW]
  have hB : |(z + zh) * zh * q - 2| ≤ 1 / 2 ^ 48 := by
    rw [e1]
    have := abs_add_le (2 * (q * W - 1) + 3 * (z * r * q)) (r * r * q)
    have := abs_add_le (2 * (q * W - 1)) (3 * (z * r * q))
    rw [abs_mul, abs_mul] at *
    norm_num at *
    linarith
  have e2 : 2 * zh + (W - zh * zh) * (zh * q) - 2 * z = -(r * ((z + zh) * zh * q - 2)) := by
    rw [← hz2, hrd]; ring
  rw [e2, abs_neg, abs_mul]
  have := mul_le_mul hr hB (abs_nonneg _) (by positivity)
  linarith only [this, hz0]

/-- **Above `1/2`**: `2zh + (w - zh²)·zh·q + 2zh·w·P(w)` against `2·arcsin √w`. -/
theorem sqB_core {W zh q : ℝ} (hW0 : 1 / 2 ^ 54 ≤ W) (hW1 : W ≤ 1 / 4)
    (ezh : |zh - √W| ≤ 1 / 9007199254740992 * √W + 1 / 2 ^ 200)
    (eq : |q - 1 / W| ≤ 1 / 9007199254740992 * |1 / W| + 1 / 2 ^ 200) :
    |2 * zh + (W - zh * zh) * (zh * q) + 2 * zh * W * hb sqP W - 2 * Real.arcsin √W| ≤
      4 / 2 ^ 57 * √W := by
  obtain ⟨hz0, hz2, hz1, hz27⟩ := sq_sqrt_facts hW0 hW1
  have hc := sq_corr hW0 hW1 ezh eq
  set z := √W
  have hap := sq_approx (z := z) (by rw [abs_of_nonneg hz0]; exact hz1)
  rw [abs_of_nonneg hz0, sq, hz2] at hap
  have hP := sqP_le (by linarith only [hW0]) hW1
  have hWP : |W * hb sqP W| ≤ 1 / 4 * (19 / 100) := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hW0])]
    exact mul_le_mul hW1 hP (abs_nonneg _) (by norm_num)
  have hrW : |2 * (zh - z) * (W * hb sqP W)| ≤ 2 * (1 / 9007199254740992 * z + 1 / 2 ^ 200) *
      (1 / 4 * (19 / 100)) := by
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ezh (by norm_num)) hWP (abs_nonneg _) (by positivity)
  have e : 2 * zh + (W - zh * zh) * (zh * q) + 2 * zh * W * hb sqP W - 2 * Real.arcsin z =
      (2 * zh + (W - zh * zh) * (zh * q) - 2 * z) -
        2 * (Real.arcsin z - (z + z ^ 3 * hb sqP W)) + 2 * (zh - z) * (W * hb sqP W) := by
    have : z ^ 3 = z * W := by rw [← hz2]; ring
    rw [this]; ring
  rw [e]
  have s1 := abs_add_le ((2 * zh + (W - zh * zh) * (zh * q) - 2 * z) -
    2 * (Real.arcsin z - (z + z ^ 3 * hb sqP W))) (2 * (zh - z) * (W * hb sqP W))
  have s2 := abs_sub (2 * zh + (W - zh * zh) * (zh * q) - 2 * z)
    (2 * (Real.arcsin z - (z + z ^ 3 * hb sqP W)))
  rw [abs_mul, abs_two] at s2
  linarith only [s1, s2, hc, hap, hrW, hz27, hz0]

theorem sq_sqrt_le {W : ℝ} (h0 : 0 ≤ W) (h1 : W ≤ 1 / 4) : √W ≤ 1 / 2 := by
  have hz0 := Real.sqrt_nonneg W
  have hz2 := Real.mul_self_sqrt h0
  nlinarith only [hz0, hz2, h1]

/-- `arcsin z ≤ 0.53` for `0 ≤ z ≤ 1/2`. -/
theorem sq_asin_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) : Real.arcsin z ≤ 53 / 100 := by
  have hap := sq_approx (z := z) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at hap
  have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith only [h0, h1]
  have hP := sqP_le (sq_nonneg z) hz2
  have h3 : z ^ 3 ≤ 1 / 8 := by nlinarith only [h0, h1, hz2]
  have h30 : 0 ≤ z ^ 3 := by positivity
  have : z ^ 3 * hb sqP (z ^ 2) ≤ 1 / 8 * (19 / 100) := by
    have k1 := mul_le_mul_of_nonneg_left (le_abs_self (hb sqP (z ^ 2))) h30
    have k2 := mul_le_mul h3 hP (abs_nonneg _) (by norm_num)
    linarith only [k1, k2]
  linarith only [(abs_le.1 hap).2, this, h1, h0]

/-- **The halving**: `arcsin a = π/2 - 2·arcsin √((1 - a)/2)` for `1/2 ≤ a ≤ 1`. -/
theorem sq_halve {a : ℝ} (h0 : 1 / 2 ≤ a) (h1 : a ≤ 1) :
    Real.arcsin a = Real.pi / 2 - 2 * Real.arcsin √((1 - a) / 2) := by
  set z := √((1 - a) / 2)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z ^ 2 = (1 - a) / 2 := Real.sq_sqrt (by linarith only [h1])
  have hz1 : z ≤ 1 / 2 := by nlinarith only [hz0, hz2, h0]
  have hθ0 := Real.arcsin_nonneg.2 hz0
  have hθ1 := sq_asin_le hz0 hz1
  have hpi := Real.pi_gt_three
  have hs : Real.sin (Real.pi / 2 - 2 * Real.arcsin z) = a := by
    rw [Real.sin_pi_div_two_sub, Real.cos_two_mul, Real.cos_sq',
      Real.sin_arcsin (by linarith only [hz0]) (by linarith only [hz1]), hz2]
    ring
  rw [← hs]
  exact Real.arcsin_sin (by linarith only [hθ1, hpi]) (by linarith only [hθ0, hpi])
