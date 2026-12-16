/-
The general case of the kernel of `asinhf_p2`, `acoshf_p2` and `atanhf_p2` on real numbers, with
`u = 2^-24`: away from `1`, or with `K ≠ 0`, the sum `s + t` is within `E` of
`y = K·log 2 + log z + log(1 + c/(1 + w*))`, with `E + η ≤ 0.99u·|y|` (`a2_gen_bound`).

It is `Mathri.Log2.p1_sumE` with the low part `c·(1 - w*)` added to `Ll` and its logarithm to `λ`,
closed by `Mathri.Asinh.a2_gen_real`.
-/
module

public import Mathri.Asinh.F32.P2.KerReal

@[expose] public section

namespace Mathri.Asinh

open Mathri.Log2

set_option exponentiation.threshold 2000

/-- `|log(1 + c/(1 + w))| ≤ 2^-21` for `|c| ≤ 2^-22`, `|w| ≤ 5/256`. -/
theorem a2_lc {c w : ℝ} (hc : |c| ≤ 1 / 2 ^ 22) (hw : |w| ≤ 5 / 256) :
    |c / (1 + w)| ≤ 1 / 2 ^ 21 * (6 / 10) ∧ |Real.log (1 + c / (1 + w))| ≤ 1 / 2 ^ 21 := by
  obtain ⟨w1, -⟩ := abs_le.1 hw
  have hw1 : 0 < 1 + w := by linarith only [w1]
  have hε : |c / (1 + w)| ≤ 1 / 2 ^ 21 * (6 / 10) := by
    rw [abs_div, abs_of_pos hw1, div_le_iff₀ hw1]
    have : (1 : ℝ) / 2 ^ 22 ≤ 1 / 2 ^ 21 * (6 / 10) * (1 + w) := by nlinarith only [w1]
    linarith only [this, hc]
  refine ⟨hε, ?_⟩
  have h := log_one_add_sub_self (hε.trans (by norm_num))
  have h2 : (c / (1 + w)) ^ 2 ≤ (1 / 2 ^ 21) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hε.trans (by norm_num)) 2
  have := abs_sub_abs_le_abs_sub (Real.log (1 + c / (1 + w))) (c / (1 + w))
  linarith only [this, h, h2, hε]

set_option maxHeartbeats 1000000 in
/-- **The general case**: the sum `(K·CH + Lh) + t` is within `E` of `y`, `E + η ≤ 0.99u·|y|`. -/
theorem a2_gen_bound {K ch cl lh ll r z ws w lo lo2 t cs P0 φ Y : ℝ}
    (hY : Y = K * Real.log 2 + Real.log z + Real.log (1 + cs / (1 + ws)))
    (hzr : z * r = 1 + ws) (hz0 : 0 < z) (hr0 : 0 < r)
    (hG1 : 1 / 58 ≤ |K * Real.log 2 + Real.log z|)
    (hG2 : 26 / 100 * |K| ≤ |K * Real.log 2 + Real.log z|)
    (hG3 : |w| ≤ 23 / 100 * |K * Real.log 2 + Real.log z|)
    (hG4 : |ws| ≤ 23 / 100 * |K * Real.log 2 + Real.log z|)
    (hGm : |K * Real.log 2 + Real.log z| ≤ 90)
    (hw : |w - ws| ≤ 1 / 2 ^ 24 * |ws| + 1 / 2 ^ 150) (hwW : |w| ≤ 5 / 256)
    (hwsW : |ws| ≤ 5 / 256)
    (hP : |w * P0 - Real.log (1 + w) / 1| ≤ φ * |w|) (hφ : φ ≤ 1 / 2 ^ 25)
    (hlo : |lo - (K * cl + ll)| ≤ 1 / 2 ^ 24 * |K * cl + ll| + 1 / 2 ^ 150)
    (hklb : |K * cl + ll| ≤ |K| / 2 ^ 16 + 1 / 2 ^ 17) (hlob : |lo| ≤ |K| / 2 ^ 15 + 1 / 2 ^ 16)
    (hlo2 : |lo2 - (lo + cs * (1 - w))| ≤ 2 / 2 ^ 24 * |lo| + 1 / 2 ^ 43)
    (hcs : |cs| ≤ 1 / 2 ^ 22)
    (ht : |t - (w * P0 + lo2)| ≤ 1 / 2 ^ 24 * |w * P0 + lo2| +
      (3 * (1 / 2 ^ 24) + 11 / 10 * (1 / 2 ^ 24)) * (w * w) + 11 / 10 * (1 / 2 ^ 24) * |lo2| +
        4 * (1 / 2 ^ 150))
    (hC : |ch + cl - Real.log 2| ≤ 1 / 2 ^ 40) (hlam : |lh + ll - -Real.log r / 1| ≤ 1 / 2 ^ 40) :
    ∃ E : ℝ, |(K * ch + lh) + t - Y| ≤ E ∧ E + 1 / 2 ^ 150 ≤ 99 / 100 * (1 / 2 ^ 24) * |Y| ∧
      |Y| ≤ 91 := by
  set G := |K * Real.log 2 + Real.log z| with hGd
  obtain ⟨hcw, hLc⟩ := a2_lc hcs hwsW
  set Lc := Real.log (1 + cs / (1 + ws)) with hLcd
  have hYG : |Y| ≤ G + 1 / 2 ^ 21 ∧ G - 1 / 2 ^ 21 ≤ |Y| := by
    have h1 := abs_add_le (K * Real.log 2 + Real.log z) Lc
    have h2 := abs_sub_abs_le_abs_sub (K * Real.log 2 + Real.log z) (-Lc)
    rw [abs_neg, sub_neg_eq_add] at h2
    rw [hY]
    exact ⟨by linarith only [h1, hLc], by linarith only [h2, hLc]⟩
  obtain ⟨hY1, hY2⟩ := hYG
  have hK0 := abs_nonneg K
  -- the sum
  have hcorr := a2_corr (c := cs) (w := ws) (by linarith only [hwsW]) (by linarith only [hcs])
  have hws0 := abs_nonneg ws
  have hsum := p1_sumE (L := 1) (Lb := Real.log 2) (k := K) (CH := ch) (CL := cl) (Lh := lh)
    (Ll := ll + cs * (1 - ws)) (lam := -Real.log r / 1 + Lc) (ws := ws) (w := w) (lo := lo2)
    (t := t) (P0 := P0) (W := 5 / 256) (φ := φ) (εC := |K| / 2 ^ 40)
    (εT := 1 / 2 ^ 40 + (|cs| * ws ^ 2 * (32 / 31) + 2 * (cs / (1 + ws)) ^ 2))
    (Ew := 1 / 2 ^ 24 * |ws| + 1 / 2 ^ 150)
    (Elo := (1 / 2 ^ 24 * |K * cl + ll| + 1 / 2 ^ 150) +
      (2 / 2 ^ 24 * |lo| + 1 / 2 ^ 43 + |cs| * (1 / 2 ^ 24 * |ws| + 1 / 2 ^ 150)))
    one_pos (by norm_num) hw hwW hwsW hP (by
      have e : lo2 - (K * cl + (ll + cs * (1 - ws))) =
          (lo2 - (lo + cs * (1 - w))) + (lo - (K * cl + ll)) + cs * (ws - w) := by ring
      rw [e]
      have a1 := abs_add_le ((lo2 - (lo + cs * (1 - w))) + (lo - (K * cl + ll))) (cs * (ws - w))
      have a2 := abs_add_le (lo2 - (lo + cs * (1 - w))) (lo - (K * cl + ll))
      have a3 : |cs * (ws - w)| ≤ |cs| * (1 / 2 ^ 24 * |ws| + 1 / 2 ^ 150) := by
        rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
      linarith only [a1, a2, a3, hlo, hlo2]) ht
    (by rw [abs_mul]
        have := mul_le_mul_of_nonneg_left hC hK0
        linarith only [this])
    (by
      have e : lh + (ll + cs * (1 - ws)) - (-Real.log r / 1 + Lc) =
          (lh + ll - -Real.log r / 1) - (Lc - cs * (1 - ws)) := by ring
      rw [e]
      have := abs_sub (lh + ll - -Real.log r / 1) (Lc - cs * (1 - ws))
      linarith only [this, hlam, hcorr])
  have hY' : K * Real.log 2 + (-Real.log r / 1 + Lc) + Real.log (1 + ws) / 1 = Y := by
    rw [hY, div_one, div_one, ← hzr, Real.log_mul hz0.ne' hr0.ne']; ring
  rw [hY'] at hsum
  -- the bounds of `a2_gen_real`
  have hGY : 1 / 58 - 1 / 2 ^ 21 ≤ |Y| := by linarith only [hY2, hG1]
  have hlog := abs_log_one_add_le32 hwW
  have hws2 : |cs| * ws ^ 2 ≤ 1 / 2 ^ 22 * (5 / 256) * |ws| := by
    have e : ws ^ 2 = |ws| * |ws| := by rw [abs_mul_abs_self, sq]
    rw [e]
    have h1 : |cs| * |ws| ≤ 1 / 2 ^ 22 * (5 / 256) := mul_le_mul hcs hwsW hws0 (by norm_num)
    have : |cs| * (|ws| * |ws|) = (|cs| * |ws|) * |ws| := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h1 hws0
  have hcw2 : (cs / (1 + ws)) ^ 2 ≤ (1 / 2 ^ 21) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcw.trans (by norm_num)) 2
  have hcsw : |cs| * (1 / 2 ^ 24 * |ws| + 1 / 2 ^ 150) ≤ 1 / 2 ^ 22 * (1 / 2 ^ 24 + 1 / 2 ^ 150) :=
    mul_le_mul hcs (by linarith only [hwsW]) (by positivity) (by norm_num)
  have hlo0 := abs_nonneg lo
  have hlo2b : |lo2| ≤ |Y| / 2 ^ 8 := by
    have h1 := abs_sub_abs_le_abs_sub lo2 (lo + cs * (1 - w))
    have h2 : |lo + cs * (1 - w)| ≤ |lo| + |cs| * (1 + 5 / 256) := by
      have := abs_add_le lo (cs * (1 - w))
      rw [abs_mul] at this
      have h3 : |1 - w| ≤ 1 + 5 / 256 := by
        have := abs_sub (1 : ℝ) w; rw [abs_one] at this; linarith only [this, hwW]
      have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg cs)
      linarith only [this, h4]
    linarith only [h1, h2, hlo2, hlob, hcs, hG2, hG1, hY2, hK0]
  have hE := a2_gen_real (u := 1 / 2 ^ 24) (η := 1 / 2 ^ 150) (L := 1) (Y := Y) (w := w) (ws := ws)
    (lo := lo2) (kcl := K * cl + ll) (εC := |K| / 2 ^ 40)
    (εT := 1 / 2 ^ 40 + (|cs| * ws ^ 2 * (32 / 31) + 2 * (cs / (1 + ws)) ^ 2) +
      (2 / 2 ^ 24 * |lo| + 1 / 2 ^ 43 + |cs| * (1 / 2 ^ 24 * |ws| + 1 / 2 ^ 150)))
    (P0 := P0) (φ := φ) rfl (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by linarith only [hGY])
    (by rw [div_one]; linarith only [hG3, hY2, hG1])
    (by rw [div_one]; linarith only [hG4, hY2, hG1]) hwW
    (by linarith only [hklb, hG2, hG1, hY2, hK0]) hlo2b
    (by linarith only [hG2, hG1, hY2, hK0])
    (by linarith only [hws2, hcw2, hcsw, hlob, hG4, hG2, hG1, hY2, hK0, hlo0]) hφ hP
    hlog
  refine ⟨_, hsum, ?_, by linarith only [hY1, hGm]⟩
  linarith only [hE]

/-- **The general case**, from the reduction: `|K·log 2 + log z|` is at least `1/58`, `0.26·|K|`
and `|w|/0.23`, `|w*|/0.23` (as in `Mathri.Log2.lq32Fast_spec`), then `a2_gen_bound`. -/
theorem a2_gen_case {K ch cl lh ll r z ws w lo lo2 t cs P0 φ Y : ℝ}
    (hY : Y = K * Real.log 2 + Real.log z + Real.log (1 + cs / (1 + ws)))
    (hzr : z * r = 1 + ws) (hz7 : 7 / 10 ≤ z) (hz141 : z ≤ 141 / 100) (hr0 : 0 < r)
    (hkb : |K| ≤ 129) (hKi : K = 0 ∨ 1 ≤ |K|)
    (hfar : K = 0 → |ws| ≤ 1 / 256 ∧ (z ≤ 1 - 1 / 57 ∨ 1 + 1 / 57 ≤ z))
    (hw : |w - ws| ≤ 1 / 2 ^ 24 * |ws| + 1 / 2 ^ 150) (hwW : |w| ≤ 5 / 256)
    (hwsW : |ws| ≤ 5 / 256)
    (hP : |w * P0 - Real.log (1 + w) / 1| ≤ φ * |w|) (hφ : φ ≤ 1 / 2 ^ 25)
    (hlo : |lo - (K * cl + ll)| ≤ 1 / 2 ^ 24 * |K * cl + ll| + 1 / 2 ^ 150)
    (hklb : |K * cl + ll| ≤ |K| / 2 ^ 16 + 1 / 2 ^ 17) (hlob : |lo| ≤ |K| / 2 ^ 15 + 1 / 2 ^ 16)
    (hlo2 : |lo2 - (lo + cs * (1 - w))| ≤ 2 / 2 ^ 24 * |lo| + 1 / 2 ^ 43)
    (hcs : |cs| ≤ 1 / 2 ^ 22)
    (ht : |t - (w * P0 + lo2)| ≤ 1 / 2 ^ 24 * |w * P0 + lo2| +
      (3 * (1 / 2 ^ 24) + 11 / 10 * (1 / 2 ^ 24)) * (w * w) + 11 / 10 * (1 / 2 ^ 24) * |lo2| +
        4 * (1 / 2 ^ 150))
    (hC : |ch + cl - Real.log 2| ≤ 1 / 2 ^ 40) (hlam : |lh + ll - -Real.log r / 1| ≤ 1 / 2 ^ 40) :
    ∃ E : ℝ, |(K * ch + lh) + t - Y| ≤ E ∧ E + 1 / 2 ^ 150 ≤ 99 / 100 * (1 / 2 ^ 24) * |Y| ∧
      |Y| ≤ 91 := by
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlz := abs_log_le hz7 hz141
  have hGb : 1 / 58 ≤ |K * Real.log 2 + Real.log z| ∧
      26 / 100 * |K| ≤ |K * Real.log 2 + Real.log z| ∧
      |w| ≤ 23 / 100 * |K * Real.log 2 + Real.log z| ∧
      |ws| ≤ 23 / 100 * |K * Real.log 2 + Real.log z| := by
    rcases hKi with hk0 | hk1
    · obtain ⟨hws256, hfar⟩ := hfar hk0
      have h58 := abs_log_far32 hz0 hfar
      have hw255 : |w| ≤ 1 / 255 := by
        have := abs_sub_abs_le_abs_sub w ws
        have h2 : 1 / 2 ^ 24 * |ws| ≤ 1 / 2 ^ 24 * (1 / 256) :=
          mul_le_mul_of_nonneg_left hws256 (by norm_num)
        linarith only [this, hw, hws256, h2]
      rw [hk0, zero_mul, zero_add, abs_zero]
      exact ⟨h58, by linarith only [h58], by linarith only [hw255, h58],
        by linarith only [hws256, h58]⟩
    · have h := abs_sub_abs_le_abs_sub (K * Real.log 2) (-Real.log z)
      rw [abs_neg, sub_neg_eq_add, abs_mul,
        abs_of_pos (by linarith only [hl2] : (0 : ℝ) < Real.log 2)] at h
      have := mul_le_mul_of_nonneg_left hl2.le (abs_nonneg K)
      exact ⟨by linarith only [h, this, hk1, hlz], by linarith only [h, this, hk1, hlz],
        by linarith only [h, this, hk1, hlz, hwW], by linarith only [h, this, hk1, hlz, hwsW]⟩
  obtain ⟨hG1, hG2, hG3, hG4⟩ := hGb
  have hGm : |K * Real.log 2 + Real.log z| ≤ 90 := by
    have := abs_add_le (K * Real.log 2) (Real.log z)
    rw [abs_mul, abs_of_pos (by linarith only [hl2] : (0 : ℝ) < Real.log 2)] at this
    have h2 := mul_le_mul_of_nonneg_right hkb (by linarith only [hl2] : (0 : ℝ) ≤ Real.log 2)
    linarith only [this, h2, hlz, hl2']
  exact a2_gen_bound hY hzr hz0 hr0 hG1 hG2 hG3 hG4 hGm hw hwW hwsW hP hφ hlo hklb hlob hlo2 hcs
    ht hC hlam

end Mathri.Asinh
