/-
The error of the division-free root step of the binary64 `hypot` (`CR/Fast.lean`), on the reals: the step is
near the exact quotient `d/(2a)`, and its two ends enclose the norm (`fast_err`).
-/
module

public import Mathri.Hypot.F64.CR.Err

@[expose] public section

namespace Mathri.Hypot.F64

/-- The table value against `1/(2a)`. -/
private theorem fast_rel {h s a y0 η : ℝ} (hh : 0 < h) (hηh : η ≤ h / 2 ^ 200) (hs0 : 199 / 200 * h ≤ s)
    (ha0' : 0 < a) (ha : |a - s| ≤ 1 / 2 ^ 53 * s + η)
    (hy0 : |y0 - 1 / (2 * s)| ≤ 1 / 1000 * (1 / (2 * s))) : |2 * a * y0 - 1| ≤ 11 / 10000 := by
  have hs0' : 0 < s := by linarith only [hs0, hh]
  have ha' := abs_le.1 ha
  have h1 : 2 * a * y0 - 1 = (2 * a) * (y0 - 1 / (2 * s)) + (a - s) / s := by
    field_simp; ring
  have h2 : |2 * a * (y0 - 1 / (2 * s))| ≤ 1001 / 1000 * (1 / 1000) := by
    rw [abs_mul, abs_of_pos (by linarith only [ha0'] : 0 < 2 * a)]
    have := mul_le_mul_of_nonneg_left hy0 (by linarith only [ha0'] : 0 ≤ 2 * a)
    have hdiv : 2 * a * (1 / 1000 * (1 / (2 * s))) = (a / s) * (1 / 1000) := by field_simp
    rw [hdiv] at this
    have has : a / s ≤ 1001 / 1000 := by
      rw [div_le_iff₀ hs0']; linarith only [ha'.2, hηh, hs0, hh]
    linarith only [this, has]
  have h3 : |(a - s) / s| ≤ 1 / 2 ^ 50 := by
    rw [abs_div, abs_of_pos hs0', div_le_iff₀ hs0']
    linarith only [ha, hηh, hs0, hh]
  rw [h1]
  exact (abs_add_le _ _).trans (by linarith only [h2, h3])

/-- `t = d·y0`, against the exact quotient `d/(2a)`. -/
private theorem fast_tl {h a d y0 t η : ℝ} (hh : 0 < h) (hηh : η ≤ h / 2 ^ 200) (ha0' : 0 < a)
    (hat0 : |a + d / (2 * a) - h| ≤ 10 / 2 ^ 106 * h) (ht0 : |d / (2 * a)| ≤ 211 / 100 / 2 ^ 53 * h)
    (hy0_rel : |2 * a * y0 - 1| ≤ 11 / 10000) (ht : |t - d * y0| ≤ 1 / 2 ^ 53 * |d * y0| + η) :
    |a + t - h| ≤ 25 / 10 / 2 ^ 63 * h ∧ |t| ≤ 215 / 100 / 2 ^ 53 * h := by
  have hdy : |d * y0 - d / (2 * a)| ≤ 235 / 100000 / 2 ^ 53 * h := by
    have hid : d * y0 - d / (2 * a) = (d / (2 * a)) * (2 * a * y0 - 1) := by field_simp
    rw [hid, abs_mul]
    have := mul_le_mul ht0 hy0_rel (abs_nonneg _) (by positivity)
    linarith only [this, hh]
  have hdyb : |d * y0| ≤ 214 / 100 / 2 ^ 53 * h := by
    have := abs_add_le (d / (2 * a)) (d * y0 - d / (2 * a))
    rw [add_sub_cancel] at this
    linarith only [this, hdy, ht0, hh]
  have hte : |t - d * y0| ≤ 22 / 10 / 2 ^ 106 * h := by linarith only [ht, hdyb, hηh, hh]
  have hat : |a + t - h| ≤ 25 / 10 / 2 ^ 63 * h := by
    rw [show a + t - h = (a + d / (2 * a) - h) + (d * y0 - d / (2 * a)) + (t - d * y0) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [hat0, hdy, hte, hh]
  have htb : |t| ≤ 215 / 100 / 2 ^ 53 * h := by
    have := abs_add_le (d * y0) (t - d * y0)
    rw [add_sub_cancel] at this
    linarith only [this, hdyb, hte, hh]
  exact ⟨hat, htb⟩

/-- One end's rounding error. -/
private theorem end_err {h t ε v w η : ℝ} (hh : 0 < h) (hηh : η ≤ h / 2 ^ 200)
    (htb : |t| ≤ 215 / 100 / 2 ^ 53 * h) (hε : |ε| ≤ 201 / 200 / 2 ^ 61 * h) (hw : |w| ≤ |t| + |ε|)
    (rv : |v - w| ≤ 1 / 2 ^ 53 * |w| + η) : |v - w| ≤ 1 / 2 ^ 104 * h := by
  have : |w| ≤ 22 / 10 / 2 ^ 53 * h := by linarith only [htb, hε, hw, hh]
  linarith only [this, rv, hηh, hh]

/-- The two ends enclose `h`. -/
private theorem fast_ends {h a t ε tm tp η : ℝ} (hh : 0 < h) (hηh : η ≤ h / 2 ^ 200)
    (ha0 : 199 / 200 * h ≤ a) (ha1 : a ≤ 201 / 200 * h)
    (hat : |a + t - h| ≤ 25 / 10 / 2 ^ 63 * h) (htb : |t| ≤ 215 / 100 / 2 ^ 53 * h) (hε : ε = a / 2 ^ 61)
    (htm : |tm - (t - ε)| ≤ 1 / 2 ^ 53 * |t - ε| + η)
    (htp : |tp - (t + ε)| ≤ 1 / 2 ^ 53 * |t + ε| + η) : a + tm ≤ h ∧ h ≤ a + tp := by
  have hε1 : 199 / 200 / 2 ^ 61 * h ≤ ε := by rw [hε]; linarith only [ha0]
  have hε2 : |ε| ≤ 201 / 200 / 2 ^ 61 * h := by
    rw [hε, abs_of_nonneg (div_nonneg (by linarith only [ha0, hh]) (by norm_num))]; linarith only [ha1]
  have em := (abs_le.1 (end_err hh hηh htb hε2 (abs_sub t ε) htm)).2
  have ep := (abs_le.1 (end_err hh hηh htb hε2 (abs_add_le t ε) htp)).1
  have hat' := abs_le.1 hat
  exact ⟨by linarith only [hat'.2, em, hε1, hh], by linarith only [hat'.1, ep, hε1, hh]⟩

/-- Pure real bound for `tl = d · y0` and `lo/hi = a + (tl ± ε)`. -/
theorem fast_err {S h r e s a ρ d y0 t ε tm tp η : ℝ}
    (hh : 0 < h) (hS : h ^ 2 = S) (hs : 0 ≤ s) (hs2 : s ^ 2 = r)
    (hη : 0 ≤ η) (hηh : η ≤ h / 2 ^ 200) (hηS : η ≤ S / 2 ^ 110)
    (hr : |r - S| ≤ 21 / 10 / 2 ^ 53 * S) (hre : |r + e - S| ≤ S / 2 ^ 104)
    (ha : |a - s| ≤ 1 / 2 ^ 53 * s + η)
    (hρ : |ρ - (a ^ 2 - r)| ≤ 1 / 2 ^ 53 * |a ^ 2 - r| + η)
    (hd : |d - (e - ρ)| ≤ 1 / 2 ^ 53 * |e - ρ| + η)
    (hy0 : |y0 - 1 / (2 * s)| ≤ 1 / 1000 * (1 / (2 * s)))
    (ht : |t - d * y0| ≤ 1 / 2 ^ 53 * |d * y0| + η)
    (hε : ε = a / 2 ^ 61)
    (htm : |tm - (t - ε)| ≤ 1 / 2 ^ 53 * |t - ε| + η)
    (htp : |tp - (t + ε)| ≤ 1 / 2 ^ 53 * |t + ε| + η) :
    |a + t - h| ≤ 25 / 10 / 2 ^ 63 * h ∧ |t| ≤ 215 / 100 / 2 ^ 53 * h ∧
      |a - h| ≤ 207 / 100 / 2 ^ 53 * h ∧ a + tm ≤ h ∧ h ≤ a + tp := by
  -- `root_err` with the exact quotient `d / (2a)` for `t`
  obtain ⟨hat0, ht0, hah⟩ := root_err hh hS hs hs2 hη hηh hηS hr hre ha hρ hd
    (t := d / (2 * a)) (by rw [sub_self, abs_zero]; positivity)
  have hsh' := abs_le.1 (sqrt_close hh hS hs hs2 hr)
  have hah' := abs_le.1 hah
  have hs0 : 199 / 200 * h ≤ s := by linarith only [hsh'.1, hh]
  have ha0 : 199 / 200 * h ≤ a := by linarith only [hah'.1, hh]
  have ha1 : a ≤ 201 / 200 * h := by linarith only [hah'.2, hh]
  have ha0' : 0 < a := by linarith only [ha0, hh]
  obtain ⟨hat, htb⟩ := fast_tl hh hηh ha0' hat0 ht0 (fast_rel hh hηh hs0 ha0' ha hy0) ht
  obtain ⟨e1, e2⟩ := fast_ends hh hηh ha0 ha1 hat htb hε htm htp
  exact ⟨hat, htb, hah, e1, e2⟩

end Mathri.Hypot.F64
