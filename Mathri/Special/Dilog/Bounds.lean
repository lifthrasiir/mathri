/-
Bounds of `Li₂` (`Mathri.Special.Dilog.Real`): `x ≤ Li₂(x)` below `1`, `|Li₂(x)| ≥ 3/8·|x|` near `0`, and its
size on the binary32 numbers around its zero `12.59517…`: at least `2^-24`.
-/
module

public import Mathri.Special.Dilog.Real
import Mathri.Real.PiBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Dilog

open _root_.Real Set

/-- `x ≤ Li₂(x)` for `x ≤ 1`. -/
theorem dilog_ge {x : ℝ} (h1 : x ≤ 1) : x ≤ dilog x := by
  have hc : Continuous fun t => dilog t - t := dilog_continuous.sub continuous_id
  have hd : ∀ t : ℝ, t ≠ 0 → t < 1 →
      HasDerivAt (fun t => dilog t - t) (-(Real.log (1 - t) / t) - 1) t := fun t h0 h1 =>
    (dilog_hasDerivAt h0 h1.ne).sub (hasDerivAt_id t)
  have hl : ∀ t : ℝ, t < 1 → Real.log (1 - t) ≤ -t := fun t ht => by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - t by linarith); linarith
  rcases le_total 0 x with h0 | h0
  · have hm : MonotoneOn (fun t => dilog t - t) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hc.continuousOn ?_ ?_
      · intro t ht; rw [interior_Icc] at ht
        exact (hd t ht.1.ne' ht.2).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hd t ht.1.ne' ht.2).deriv, ← neg_div, sub_nonneg, le_div_iff₀ ht.1]
        linarith [hl t ht.2]
    have := hm ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
    simp only [dilog_zero, sub_zero] at this; linarith
  · have hm : AntitoneOn (fun t => dilog t - t) (Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hc.continuousOn ?_ ?_
      · intro t ht; rw [interior_Iic] at ht
        have ht : t < 0 := ht
        exact (hd t ht.ne (by linarith)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Iic] at ht
        have ht : t < 0 := ht
        rw [(hd t ht.ne (by linarith)).deriv, ← neg_div, sub_nonpos, div_le_iff_of_neg ht]
        linarith [hl t (by linarith)]
    have := hm (show x ∈ Iic (0 : ℝ) from h0) (show (0 : ℝ) ∈ Iic (0 : ℝ) from le_rfl) h0
    simp only [dilog_zero, sub_zero] at this; linarith

theorem dilog_abs_le {x : ℝ} (h : |x| ≤ 51 / 100) : |dilog x| ≤ 3 * |x| := by
  have := dilog_lip h (y := 0) (by norm_num)
  simpa [dilog_zero] using this

/-- `3/8·|x| ≤ |Li₂(x)|` for `|x| ≤ 1/2`. -/
theorem dilog_abs_ge {x : ℝ} (h : |x| ≤ 1 / 2) : 3 / 8 * |x| ≤ |dilog x| := by
  have h1 := dilog_series 2 h (by norm_num)
  have e : psum 2 x = x * (1 + x / 4) := by
    simp only [psum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
  have h2 : 7 / 8 * |x| ≤ |psum 2 x| := by
    rw [e, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg x)
    have := abs_le.1 h
    exact le_trans (by linarith [this.1]) (le_abs_self _)
  have h3 := abs_sub_abs_le_abs_sub (psum 2 x) (dilog x)
  rw [abs_sub_comm] at h3
  norm_num at h1
  linarith

theorem pi_sq_bounds : 32898681336 / 10 ^ 10 < π ^ 2 / 3 ∧ π ^ 2 / 3 < 32898681338 / 10 ^ 10 := by
  have h1 := Mathri.Real.piLo_lt
  have h2 := Mathri.Real.lt_piHi
  simp only [Mathri.Real.piLo, Mathri.Real.piHi] at h1 h2
  push_cast at h1 h2
  have a1 : (314159265358 / 10 ^ 11 : ℝ) < π := lt_trans (by norm_num) h1
  have a2 : π < 314159265359 / 10 ^ 11 := lt_trans h2 (by norm_num)
  have b1 := mul_lt_mul'' a1 a1 (by norm_num) (by norm_num)
  have b2 := mul_lt_mul'' a2 a2 pi_pos.le pi_pos.le
  constructor <;> nlinarith

private theorem log2_bounds : |Real.log 2 - 6931471805599 / 10 ^ 13| ≤ 1 / 10 ^ 12 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 2) (by norm_num [abs_of_pos]) 41
  rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv] at h
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  norm_num [Finset.sum_range_succ] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

private theorem log_near {v w q : ℝ} (hv : v = 16 * (1 - w)) (hw : 0 < w) (hw1 : w < 22 / 100)
    (hq : |(∑ i ∈ Finset.range 18, w ^ (i + 1) / ((i : ℝ) + 1)) - q| ≤ 1 / 10 ^ 12) :
    |Real.log v - (4 * (6931471805599 / 10 ^ 13) - q)| ≤ 1 / 10 ^ 11 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := w) (by rw [abs_of_pos hw]; linarith) 18
  rw [abs_of_pos hw] at h
  have h' : w ^ (18 + 1) / (1 - w) ≤ 1 / 10 ^ 12 := by
    rw [div_le_iff₀ (by linarith)]
    have := pow_le_pow_left₀ hw.le hw1.le 19
    refine this.trans (le_trans (by norm_num : (22 / 100 : ℝ) ^ 19 ≤ 1 / 10 ^ 12 * (78 / 100)) ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  have e : Real.log v = 4 * Real.log 2 + Real.log (1 - w) := by
    rw [hv, Real.log_mul (by norm_num) (by linarith), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have l2 := abs_le.1 log2_bounds
  have h1 := abs_le.1 (h.trans h')
  have h2 := abs_le.1 hq
  rw [e, abs_le]
  constructor <;> linarith [l2.1, l2.2, h1.1, h1.2, h2.1, h2.2]

private theorem dilog_lo : 6 / 10 ^ 8 ≤ dilog (13206993 / 2 ^ 20) := by
  have hl := log_near (v := 13206993 / 2 ^ 20) (w := 3570223 / 2 ^ 24) (q := 2392753134348 / 10 ^ 13) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, abs_le])
  have hs := dilog_series 9 (x := 1 / (13206993 / 2 ^ 20)) (r := 2 / 25)
    (by norm_num [abs_of_pos]) (by norm_num)
  have hp : |psum 9 (1 / (13206993 / 2 ^ 20)) - 81029652219 / 10 ^ 12| ≤ 1 / 10 ^ 11 := by
    simp only [psum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [abs_le]
  have hs' : (2 / 25 : ℝ) ^ 9 / (1 - 2 / 25) * |1 / (13206993 / 2 ^ 20)| ≤ 1 / 10 ^ 10 := by
    norm_num [abs_of_pos]
  rw [dilog_inv (by norm_num)]
  obtain ⟨p1, p2⟩ := pi_sq_bounds
  have h1 := abs_le.1 hl
  have h2 := abs_le.1 (hs.trans hs')
  have h3 := abs_le.1 hp
  set L := Real.log (13206993 / 2 ^ 20)
  have l1 : 253331340878 / 10 ^ 11 ≤ L := by linarith only [h1.1]
  have l2 : L ≤ 253331340883 / 10 ^ 11 := by linarith only [h1.2]
  have m1 := mul_le_mul l1 l1 (by norm_num) (le_trans (by norm_num) l1)
  have m2 := mul_le_mul l2 l2 (le_trans (by norm_num) l1) (by norm_num)
  rw [sq]
  generalize dilog (1 / (13206993 / 2 ^ 20)) = D at *
  generalize psum 9 (1 / (13206993 / 2 ^ 20)) = P at *
  norm_num at m1 m2 p1 p2 h2 h3 ⊢
  linarith [h2.1, h2.2, h3.1, h3.2]

private theorem dilog_hi : dilog (13206994 / 2 ^ 20) ≤ -(1 / 10 ^ 7) := by
  have hl := log_near (v := 13206994 / 2 ^ 20) (w := 3570222 / 2 ^ 24) (q := 2392752377174 / 10 ^ 13) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, abs_le])
  have hs := dilog_series 9 (x := 1 / (13206994 / 2 ^ 20)) (r := 2 / 25)
    (by norm_num [abs_of_pos]) (by norm_num)
  have hp : |psum 9 (1 / (13206994 / 2 ^ 20)) - 81029645955 / 10 ^ 12| ≤ 1 / 10 ^ 11 := by
    simp only [psum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [abs_le]
  have hs' : (2 / 25 : ℝ) ^ 9 / (1 - 2 / 25) * |1 / (13206994 / 2 ^ 20)| ≤ 1 / 10 ^ 10 := by
    norm_num [abs_of_pos]
  rw [dilog_inv (by norm_num)]
  obtain ⟨p1, p2⟩ := pi_sq_bounds
  have h1 := abs_le.1 hl
  have h2 := abs_le.1 (hs.trans hs')
  have h3 := abs_le.1 hp
  set L := Real.log (13206994 / 2 ^ 20)
  have l1 : 253331348450 / 10 ^ 11 ≤ L := by linarith only [h1.1]
  have l2 : L ≤ 253331348455 / 10 ^ 11 := by linarith only [h1.2]
  have m1 := mul_le_mul l1 l1 (by norm_num) (le_trans (by norm_num) l1)
  have m2 := mul_le_mul l2 l2 (le_trans (by norm_num) l1) (by norm_num)
  rw [sq]
  generalize dilog (1 / (13206994 / 2 ^ 20)) = D at *
  generalize psum 9 (1 / (13206994 / 2 ^ 20)) = P at *
  norm_num at m1 m2 p1 p2 h2 h3 ⊢
  linarith [h2.1, h2.2, h3.1, h3.2]

/-- `|Li₂| ≥ 2^-24` at the multiples of `2^-20` from `2` on: none is closer to the zero. -/
theorem dilog_zero_far {x : ℝ} (hx : 2 ≤ x) {n : ℤ} (hn : x = n / 2 ^ 20) :
    1 / 2 ^ 24 ≤ |dilog x| := by
  rcases le_or_gt n 13206993 with h | h
  · have hc : (n : ℝ) ≤ 13206993 := by exact_mod_cast h
    have := dilog_anti (y := 13206993 / 2 ^ 20) hx (by rw [hn]; exact div_le_div_of_nonneg_right hc (by norm_num))
    exact le_trans (by norm_num) ((dilog_lo.trans this).trans (le_abs_self _))
  · have hc : (13206994 : ℝ) ≤ n := by exact_mod_cast h
    have := dilog_anti (x := 13206994 / 2 ^ 20) (y := x) (by norm_num)
      (by rw [hn]; exact div_le_div_of_nonneg_right hc (by norm_num))
    have h2 := this.trans dilog_hi
    rw [abs_of_neg (lt_of_le_of_lt h2 (by norm_num))]
    exact le_trans (by norm_num) (le_neg.1 h2)

end Mathri.Special.Dilog
