/-
A function of a quotient `y` through a rounded `t`: the first-order term of `f y - f t`, for
`arsinh` at `y = 1/a` and `log(1 + ·)` at `y = 2/d`, from the residual `r = 1 - t·a` or `r = 2 - t·d`:

    arsinh(1/a) - arsinh t      = r/√(1 + a²)    to 2^-49·|r|
    log(1 + 2/d) - log(1 + t)   = r/(d + 2)      to 2^-49·|r|

(for `|r| ≤ 2^-52`): `y - t = r/a`, and by the mean value theorem the slope is that at a point
between `t` and `y`, both within `2^-52` of each other, relative.
-/
module

public import Mathri.Special.Real.SubHom

@[expose] public section

namespace Mathri.Real

/-- The mean value theorem with bounds of the slope, in either order. -/
private theorem mvt_bounds {f g : ℝ → ℝ} (hd : ∀ t, 0 < t → HasDerivAt f (g t) t) {t y m M : ℝ}
    (ht : 0 < t) (hy : 0 < y) (hg : ∀ s, min t y ≤ s → s ≤ max t y → m ≤ g s ∧ g s ≤ M) {c : ℝ}
    (hm : m ≤ c) (hM : c ≤ M) : |f y - f t - c * (y - t)| ≤ (M - m) * |y - t| := by
  rcases lt_trichotomy t y with h | rfl | h
  · obtain ⟨s, ⟨s1, s2⟩, e⟩ := exists_hasDerivAt_eq_slope f g h
      (fun s hs => (hd s (lt_of_lt_of_le ht hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => hd s (ht.trans hs.1))
    have h0 : 0 < y - t := sub_pos.2 h
    rw [eq_div_iff h0.ne'] at e
    obtain ⟨g1, g2⟩ := hg s (by rw [min_eq_left h.le]; exact s1.le) (by rw [max_eq_right h.le]; exact s2.le)
    rw [← e, ← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith only [g1, g2, hm, hM]
  · simp
  · obtain ⟨s, ⟨s1, s2⟩, e⟩ := exists_hasDerivAt_eq_slope f g h
      (fun s hs => (hd s (lt_of_lt_of_le hy hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => hd s (hy.trans hs.1))
    have h0 : 0 < t - y := sub_pos.2 h
    rw [eq_div_iff h0.ne'] at e
    obtain ⟨g1, g2⟩ := hg s (by rw [min_eq_right h.le]; exact s1.le) (by rw [max_eq_left h.le]; exact s2.le)
    rw [show f y - f t - c * (y - t) = -((g s - c) * (t - y)) by
      rw [sub_mul, e]; ring, abs_neg, abs_mul, abs_sub_comm t y]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith only [g1, g2, hm, hM]

/-- A slope `a/W` for `W` within `2^-52` of `w`, relative. -/
private theorem slope_bounds {a w W G : ℝ} (ha : 0 < a) (hw : 0 < w) (hW : 0 < W)
    (h1 : w * (1 - 1 / 2 ^ 52) ≤ W) (h2 : W ≤ w * (1 + 1 / 2 ^ 52)) (hG : G = a / W) :
    a / w * (1 - 1 / 2 ^ 51) ≤ G ∧ G ≤ a / w * (1 + 1 / 2 ^ 51) := by
  have hq := div_pos ha hw
  have e : a / w * w = a := div_mul_cancel₀ a hw.ne'
  rw [hG, le_div_iff₀ hW, div_le_iff₀ hW]
  constructor
  · have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hq.le (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 51))
    refine this.trans ?_
    rw [show a / w * (1 - 1 / 2 ^ 51) * (w * (1 + 1 / 2 ^ 52)) =
      a / w * w * ((1 - 1 / 2 ^ 51) * (1 + 1 / 2 ^ 52)) by ring, e]
    exact mul_le_of_le_one_right ha.le (by norm_num)
  · have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hq.le (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 51))
    refine le_trans ?_ this
    rw [show a / w * (1 + 1 / 2 ^ 51) * (w * (1 - 1 / 2 ^ 52)) =
      a / w * w * ((1 + 1 / 2 ^ 51) * (1 - 1 / 2 ^ 52)) by ring, e]
    exact le_mul_of_one_le_right ha.le (by norm_num)

/-- `arsinh(1/a)` from `arsinh t` and the residual `r = 1 - t·a`. -/
theorem arsinh_recip {a t r : ℝ} (ha : 0 < a) (hr : r = 1 - t * a) (hr1 : |r| ≤ 1 / 2 ^ 52) :
    |Real.arsinh a⁻¹ - Real.arsinh t - r / Real.sqrt (1 + a ^ 2)| ≤ |r| / 2 ^ 49 := by
  obtain ⟨r1, r2⟩ := abs_le.1 hr1
  have hta : t * a = 1 - r := by linarith only [hr]
  have ht : 0 < t := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) ha.le
    linarith only [this, hta, r2, (by norm_num : (1 : ℝ) / 2 ^ 52 < 1)]
  have hy : 0 < a⁻¹ := inv_pos.2 ha
  set w := Real.sqrt (1 + a ^ 2)
  have hw : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hw2 : w ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hw1 : 1 ≤ w := Real.one_le_sqrt.2 (by nlinarith only [sq_nonneg a])
  -- `a·s` is within `2^-52` of `1` between `t` and `1/a`, so `(√(1 + s²))⁻¹` is near `a/w`
  have key := mvt_bounds (f := Real.arsinh) (g := fun s => (Real.sqrt (1 + s ^ 2))⁻¹)
    (fun s _ => Real.hasDerivAt_arsinh s) ht hy (m := a / w * (1 - 1 / 2 ^ 51))
    (M := a / w * (1 + 1 / 2 ^ 51)) (c := a / w) (fun s h1 h2 => by
      have has : |a * s - 1| ≤ 1 / 2 ^ 52 := by
        have e1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
        rw [min_le_iff] at h1
        rw [le_max_iff] at h2
        rw [abs_le]
        constructor
        · rcases h1 with h | h
          · have := mul_le_mul_of_nonneg_left h ha.le
            linarith only [this, hta, r2]
          · have := mul_le_mul_of_nonneg_left h ha.le
            linarith only [this, e1, (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)]
        · rcases h2 with h | h
          · have := mul_le_mul_of_nonneg_left h ha.le
            linarith only [this, hta, r1]
          · have := mul_le_mul_of_nonneg_left h ha.le
            linarith only [this, e1, (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)]
      obtain ⟨p1, p2⟩ := abs_le.1 has
      set p := a * s
      have hs : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
      -- `a·√(1 + s²) = √(a² + p²)`, between `w(1 - 2^-52)` and `w(1 + 2^-52)`
      have e : a * Real.sqrt (1 + s ^ 2) = Real.sqrt (a ^ 2 + p ^ 2) := by
        rw [show a ^ 2 + p ^ 2 = a ^ 2 * (1 + s ^ 2) by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq ha.le]
      have b1 : w * (1 - 1 / 2 ^ 52) ≤ a * Real.sqrt (1 + s ^ 2) := by
        rw [e]
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow w, hw2]
        have q1 : (1 - 1 / 2 ^ 52 : ℝ) ^ 2 ≤ p ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith only [p1]) 2
        have q2 : (1 - 1 / 2 ^ 52 : ℝ) ^ 2 ≤ 1 := by norm_num
        have q3 := mul_le_mul_of_nonneg_left q2 (sq_nonneg a)
        linarith only [q1, q3]
      have b2 : a * Real.sqrt (1 + s ^ 2) ≤ w * (1 + 1 / 2 ^ 52) := by
        rw [e]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow w, hw2]
        have q1 : p ^ 2 ≤ (1 + 1 / 2 ^ 52 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [p1, (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1)])
            (by linarith only [p2]) 2
        have q2 : (1 : ℝ) ≤ (1 + 1 / 2 ^ 52 : ℝ) ^ 2 := by norm_num
        have q3 := mul_le_mul_of_nonneg_left q2 (sq_nonneg a)
        linarith only [q1, q3]
      exact slope_bounds ha hw (mul_pos ha hs) b1 b2 (by field_simp))
    (by have := (div_pos ha hw).le; linarith only [this])
    (by have := (div_pos ha hw).le; linarith only [this])
  have e1 : a * (a⁻¹ - t) = r := by rw [mul_sub, mul_inv_cancel₀ ha.ne', hr]; ring
  have e2 : a / w * (a⁻¹ - t) = r / w := by rw [div_mul_eq_mul_div, e1]
  rw [e2] at key
  refine key.trans ?_
  have e3 : (a / w * (1 + 1 / 2 ^ 51) - a / w * (1 - 1 / 2 ^ 51)) * |a⁻¹ - t| =
      |r| / w * (1 / 2 ^ 50) := by
    rw [← e1, abs_mul, abs_of_pos ha]; ring
  rw [e3]
  have := div_le_self (abs_nonneg r) hw1
  have h0 := abs_nonneg r
  linarith only [this, h0]

/-- `log(1 + 2/d)` from `log(1 + t)` and the residual `r = 2 - t·d`. -/
theorem log1p_recip {d t r : ℝ} (hd : 0 < d) (hr : r = 2 - t * d) (hr1 : |r| ≤ 1 / 2 ^ 51) :
    |Real.log (1 + 2 / d) - Real.log (1 + t) - r / (d + 2)| ≤ |r| / 2 ^ 49 := by
  obtain ⟨r1, r2⟩ := abs_le.1 hr1
  have htd : t * d = 2 - r := by linarith only [hr]
  have ht : 0 < t := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hd.le
    linarith only [this, htd, r2, (by norm_num : (1 : ℝ) / 2 ^ 51 < 1)]
  have hy : 0 < 2 / d := by positivity
  have hw : 0 < d + 2 := by linarith only [hd]
  have ey : d * (2 / d) = 2 := by field_simp
  have key := mvt_bounds (f := fun s => Real.log (1 + s)) (g := fun s => 1 / (1 + s))
    (fun s hs => ((hasDerivAt_id s).const_add 1).log (by simp only [id]; positivity)) ht hy
    (m := d / (d + 2) * (1 - 1 / 2 ^ 51)) (M := d / (d + 2) * (1 + 1 / 2 ^ 51)) (c := d / (d + 2))
    (fun s h1 h2 => by
      rw [min_le_iff] at h1
      rw [le_max_iff] at h2
      have p1 : 2 - 1 / 2 ^ 51 ≤ d * s := by
        rcases h1 with h | h
        · have := mul_le_mul_of_nonneg_left h hd.le
          linarith only [this, htd, r2]
        · have := mul_le_mul_of_nonneg_left h hd.le
          linarith only [this, ey, (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 51)]
      have p2 : d * s ≤ 2 + 1 / 2 ^ 51 := by
        rcases h2 with h | h
        · have := mul_le_mul_of_nonneg_left h hd.le
          linarith only [this, htd, r1]
        · have := mul_le_mul_of_nonneg_left h hd.le
          linarith only [this, ey, (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 51)]
      have hs : 0 < 1 + s := by
        have : 0 < s := by
          by_contra hc
          have := mul_nonpos_of_nonneg_of_nonpos hd.le (not_lt.1 hc)
          linarith only [this, p1, (by norm_num : (1 : ℝ) / 2 ^ 51 < 1)]
        linarith only [this]
      exact slope_bounds hd hw (mul_pos hd hs) (by linarith only [p1, hd]) (by linarith only [p2, hd])
        (by field_simp))
    (by have := (div_pos hd hw).le; linarith only [this])
    (by have := (div_pos hd hw).le; linarith only [this])
  have e1 : d * (2 / d - t) = r := by rw [mul_sub, ey, hr]; ring
  have e2 : d / (d + 2) * (2 / d - t) = r / (d + 2) := by rw [div_mul_eq_mul_div, e1]
  rw [e2] at key
  refine key.trans ?_
  have e3 : (d / (d + 2) * (1 + 1 / 2 ^ 51) - d / (d + 2) * (1 - 1 / 2 ^ 51)) * |2 / d - t| =
      |r| / (d + 2) * (1 / 2 ^ 50) := by
    rw [← e1, abs_mul, abs_of_pos hd]; ring
  rw [e3]
  have := div_le_self (abs_nonneg r) (show 1 ≤ d + 2 by linarith only [hd])
  have h0 := abs_nonneg r
  linarith only [this, h0]

end Mathri.Real
