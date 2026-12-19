/-
The binary32 `pN` kernels of `log1pf` (`Mathri.Log1p.F32.PnFn`): the obligations of an instance
(`L1P32Inst`) and the polynomial against `log(1 + f)/L` (`l1p32Approx`).

`f` is `(1 + x)·2^-k - 1` rounded once, which can leave the range `[-153/512, 103/256]` of
`logf_pN`'s exact `f` by a few units of `2^-24`: the polynomial is checked by `interval` on
`[-153/512 - 2^-20, 103/256 + 2^-20]`, against the series to degree `18`, relatively
(`|P - S| ≤ φ·S`); the remainder of the series adds at most `2^-21` relatively.

The bound holds both programs, with FMA and without: the FMA-free Horner scheme and last sum cost
`3·2^-21` (`Mathri.Log2.lpn32_zero_real`, `lpn32_k_real`), and the rounding of `f` `2^-22`.
-/
module

public import Mathri.Log2.F32.PnKernel
import Mathri.Real.Log2
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Log1p

open Mathri.F32 Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The bottom and the top of the range of `f`. -/
def l1pLo : ℚ := -(153 / 512) - 1 / 2 ^ 20
def l1pHi : ℚ := 103 / 256 + 1 / 2 ^ 20

/-- The obligations of an instance within `2^N` ulp, in base `b2`, with the values of its words:
`C = ch`, the coefficients `cs`, and the fit `φ` against the series. -/
structure L1P32Inst (b2 : Bool) (P : LP32Words) (ch : ℚ) (cs : List ℚ) (φ : ℚ) (N : ℕ) :
    Prop where
  dec : (F32.decodes P.wCH ch && lp32Dec P.cs cs) = true
  ne : P.cs ≠ []
  base : |(ch : ℝ) - Real.log 2 / baseL b2| ≤ Real.log 2 / baseL b2 / 2 ^ 25
  poly : ∀ w ∈ Set.Icc (-(153 / 512) - 1 / 2 ^ 20 : ℝ) (103 / 256 + 1 / 2 ^ 20),
    |hornR (subCoefs (cs.map (fun q : ℚ => (q : ℝ))) (logCoefs (baseL b2) 0 18)) w| ≤
      φ * hornR (logCoefs (baseL b2) 0 18) w
  phi0 : 0 ≤ φ
  bound : 107 / 100 * (φ + 1 / 2 ^ 21) + 3 / 2 ^ 21 + 1 / 2 ^ 22 ≤ 2 ^ N / 2 ^ 24
  hN : N ≤ 19

/-- `|log(1 + w)| ≥ 0.7·|w|` on the range of `f`. -/
theorem l1p32_log_ge {w : ℝ} (h1 : -(3 / 10) ≤ w) (h2 : w ≤ 161 / 400) :
    7 / 10 * |w| ≤ |Real.log (1 + w)| := by
  have hp : (0 : ℝ) < 1 + w := by linarith only [h1]
  rcases le_or_gt 0 w with h0 | h0
  · have := Real.one_sub_inv_le_log_of_pos hp
    have hl : w / (1 + w) ≤ Real.log (1 + w) := by
      have e : w / (1 + w) = 1 - (1 + w)⁻¹ := by field_simp; ring
      rw [e]; exact this
    have hw : 7 / 10 * w ≤ w / (1 + w) := by
      rw [le_div_iff₀ hp]; nlinarith only [h0, h2]
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith only [hl, hw, h0])]
    linarith only [hl, hw]
  · have := Real.log_le_sub_one_of_pos hp
    rw [abs_of_neg h0, abs_of_neg (by linarith only [this, h0])]
    linarith only [this, h0]

/-- `|log z| ≤ 0.5131·log 2` on the range of `1 + f`. -/
theorem l1p32_abs_log_le {z : ℝ} (h1 : 359 / 512 - 1 / 2 ^ 20 ≤ z)
    (h2 : z ≤ 359 / 256 + 1 / 2 ^ 20) : |Real.log z| ≤ 5131 / 10000 * Real.log 2 := by
  have hz : (0 : ℝ) < z := by linarith only [h1]
  have a1 : Real.log (359 / 256 + 1 / 2 ^ 20) ≤ 3383 / 10000 := by interval
  have a2 : -(35505 / 100000) ≤ Real.log (359 / 512 - 1 / 2 ^ 20) := by interval
  have l1 := Real.log_le_log hz h2
  have l2 := Real.log_le_log (by norm_num) h1
  have hl2 := Real.log_two_gt_d9
  rw [abs_le]; constructor <;> nlinarith only [a1, a2, l1, l2, hl2]

private theorem hornR_neg' (w : ℝ) : ∀ bs : List ℝ, hornR (bs.map (fun b => -b)) w = -hornR bs w
  | [] => by simp [hornR]
  | b :: bs => by simp only [List.map_cons, hornR, hornR_neg' w bs]; ring

private theorem hornR_sub (w : ℝ) : ∀ xs bs : List ℝ,
    hornR (subCoefs xs bs) w = hornR xs w - hornR bs w
  | [], bs => by simp only [subCoefs, hornR_neg', hornR]; ring
  | a :: xs, [] => by simp only [subCoefs, hornR]; ring
  | a :: xs, b :: bs => by simp only [subCoefs, hornR, hornR_sub w xs bs]; ring

/-- **The approximation**: `f·P(f)` within `(φ + 2^-21)·|log(1 + f)/L|` of `log(1 + f)/L`. -/
theorem l1p32Approx {L φ : ℝ} (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 1) (hφ0 : 0 ≤ φ) (hφ : φ ≤ 1 / 10)
    {cs : List ℝ}
    (hob : ∀ w ∈ Set.Icc (-(153 / 512) - 1 / 2 ^ 20 : ℝ) (103 / 256 + 1 / 2 ^ 20),
      |hornR (subCoefs cs (logCoefs L 0 18)) w| ≤ φ * hornR (logCoefs L 0 18) w)
    {w : ℝ} (hw : w ∈ Set.Icc (-(153 / 512) - 1 / 2 ^ 20 : ℝ) (103 / 256 + 1 / 2 ^ 20)) :
    |w * hornR cs w - Real.log (1 + w) / L| ≤ (φ + 1 / 2 ^ 21) * |Real.log (1 + w) / L| := by
  have hL0 : 0 < L := by linarith only [hL1]
  have h := hob w hw
  rw [hornR_sub] at h
  set S := hornR (logCoefs L 0 18) w with hSd
  set P := hornR cs w
  set g := Real.log (1 + w) / L with hgd
  have hw1 : -(3 / 10) ≤ w := by linarith only [hw.1]
  have hw2 : w ≤ 161 / 400 := by linarith only [hw.2]
  have hW : |w| ≤ 161 / 400 := abs_le.2 ⟨by linarith only [hw1], hw2⟩
  have hw0 := abs_nonneg w
  -- the series
  have hS := hornR_logCoefs L w 18 0
  simp only [zero_add, pow_one, Nat.cast_zero] at hS
  have hT := Mathri.Real.log_one_add_taylor (hW.trans_lt (by norm_num)) 18
  set Sg := ∑ i ∈ Finset.range 18, (-1 : ℝ) ^ i * w ^ (i + 1) / (i + 1) with hSgd
  have hSL : w * S = Sg / L := by
    rw [hS, hSgd, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hR : |w| ^ (18 + 1) / (1 - |w|) ≤ |w| * (1 / 2 ^ 22 * (69 / 100)) := by
    have hp : |w| ^ 18 ≤ (161 / 400 : ℝ) ^ 18 := pow_le_pow_left₀ hw0 hW 18
    have h1 : (239 / 400 : ℝ) ≤ 1 - |w| := by linarith only [hW]
    rw [div_le_iff₀ (by linarith only [h1]), pow_succ]
    have h3 : |w| ^ 18 * |w| ≤ (161 / 400 : ℝ) ^ 18 * |w| := mul_le_mul_of_nonneg_right hp hw0
    have h4 : |w| * (1 / 2 ^ 22 * (69 / 100)) * (239 / 400) ≤
        |w| * (1 / 2 ^ 22 * (69 / 100)) * (1 - |w|) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : (161 / 400 : ℝ) ^ 18 ≤ 1 / 2 ^ 22 * (69 / 100) * (239 / 400) := by
      norm_num
    nlinarith only [h3, h4, h5, hw0]
  have hTg : |w * S - g| ≤ |w| * (1 / 2 ^ 22) := by
    rw [hSL, hgd, ← sub_div, abs_div, abs_of_pos hL0, abs_sub_comm, div_le_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hL1 (by positivity : (0 : ℝ) ≤ |w| * (1 / 2 ^ 22))
    linarith only [hT, hR, this]
  -- `|g| ≥ 0.7·|w|`
  have hlg := l1p32_log_ge hw1 hw2
  have hg : 7 / 10 * |w| ≤ |g| := by
    rw [hgd, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ 7 / 10 * |w|)
    linarith only [hlg, this]
  -- assemble
  have hPS : |w| * |P - S| ≤ φ * |w * S| := by
    have h1 := mul_le_mul_of_nonneg_left h hw0
    have h2 : |w| * S ≤ |w * S| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_abs_self S) hw0
    have := mul_le_mul_of_nonneg_left h2 hφ0
    linarith only [h1, this]
  have hwS : |w * S| ≤ |g| + |w| * (1 / 2 ^ 22) := by
    have := abs_sub_abs_le_abs_sub (w * S) g; linarith only [this, hTg]
  have e : w * P - g = w * (P - S) + (w * S - g) := by ring
  rw [e]
  have h1 := abs_add_le (w * (P - S)) (w * S - g)
  rw [abs_mul] at h1
  have h2 : φ * |w * S| ≤ φ * (|g| + |w| * (1 / 2 ^ 22)) :=
    mul_le_mul_of_nonneg_left hwS hφ0
  have h3 : φ * (|w| * (1 / 2 ^ 22)) ≤ 1 / 10 * (|w| * (1 / 2 ^ 22)) :=
    mul_le_mul_of_nonneg_right hφ (by positivity)
  nlinarith only [h1, hPS, h2, h3, hTg, hg, hw0]

end Mathri.Log1p
