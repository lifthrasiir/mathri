/-
The faithful binary64 `sin` from its kernel: if the reduced argument `rh + rl` is within `δ` of
`r` with `sin x = sin(a + r)`, the table entry passes its checks, and the per-entry budget
`2^-58·|sin a| + 2^-57·|r| ≤ G·|sin(a + r)|` holds, then `s0 + t` is within half an ulp of
`sin x` and its rounding within one ulp (`F64.faithful`).

The absolute parts of the error (`2^-180` from the kernel and `δ` from the reduction) are made
relative by `sin_lower`: no finite double `x ≥ 2^-26` has `|sin x| < 2^-61`, since no double is
within `2^-60` of a nonzero multiple of π (`F64.PiDist`).
-/
module

public import Mathri.Sin.F64.Kernel
import Mathri.F64.PiDistCert
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats

/-- Away from the zeros of `sin`, `sin` is away from zero: Jordan's inequality on the nearest
`x - kπ`. -/
theorem sin_lower {x : ℝ} (hx : 1 / 2 ^ 26 ≤ |x|)
    (hd : ∀ k : ℤ, k ≠ 0 → 1 / 2 ^ 60 ≤ |x - k * Real.pi|) : 1 / 2 ^ 61 ≤ |Real.sin x| := by
  set k := round (x / Real.pi) with hk
  have hpi := Real.pi_pos
  have hy : |x - k * Real.pi| ≤ Real.pi / 2 := by
    have h := abs_sub_round (x / Real.pi)
    rw [← hk] at h
    have e : x - k * Real.pi = (x / Real.pi - k) * Real.pi := by field_simp
    rw [e, abs_mul, abs_of_pos hpi]
    nlinarith [abs_nonneg (x / Real.pi - k)]
  have hs : |Real.sin x| = |Real.sin (x - k * Real.pi)| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  set y := x - k * Real.pi with hydef
  -- Jordan: `|sin y| ≥ (2/π)·|y|`
  have hj : 2 / Real.pi * |y| ≤ |Real.sin y| := by
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hy ⊢
      exact (Real.mul_le_sin h0 hy).trans (le_abs_self _)
    · rw [abs_of_nonpos h0] at hy ⊢
      have := Real.mul_le_sin (neg_nonneg.2 h0) hy
      rw [Real.sin_neg] at this
      exact this.trans (neg_le_abs _)
  have hy60 : 1 / 2 ^ 60 ≤ |y| := by
    by_cases hk0 : k = 0
    · rw [hydef, hk0]; simp only [Int.cast_zero, zero_mul, sub_zero]
      exact le_trans (by norm_num) hx
    · exact hd k hk0
  have h2pi : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; linarith [Real.pi_le_four]
  rw [hs]
  have : 1 / 2 * (1 / 2 ^ 60) ≤ 2 / Real.pi * |y| :=
    mul_le_mul h2pi hy60 (by norm_num) (by positivity)
  linarith

set_option maxRecDepth 20000 in
/-- `|sin x| ≥ 2^-61` for every grid point `2^-26 ≤ |x| < 2^1024`. -/
theorem d1_sin_lower {x : ℝ} (hx : OnGrid x) (hlo : 1 / 2 ^ 26 ≤ |x|) (hM : |x| < 2 ^ (1024 : ℤ)) :
    1 / 2 ^ 61 ≤ |Real.sin x| :=
  sin_lower hlo (fun k hk => Mathri.F64.PiDistCert.pi_dist hx hM k hk)

/-- Jordan's inequality around the multiple `kπ` nearest to `w`. -/
theorem sin_ge_dist (w : ℝ) :
    ∃ k : ℤ, 2 / Real.pi * |w - k * Real.pi| ≤ |Real.sin w| ∧ |w - k * Real.pi| ≤ Real.pi / 2 := by
  refine ⟨round (w / Real.pi), ?_⟩
  have hpi := Real.pi_pos
  set k := round (w / Real.pi) with hk
  have hy : |w - k * Real.pi| ≤ Real.pi / 2 := by
    have h := abs_sub_round (w / Real.pi)
    rw [← hk] at h
    have e : w - k * Real.pi = (w / Real.pi - k) * Real.pi := by field_simp
    rw [e, abs_mul, abs_of_pos hpi]
    nlinarith [abs_nonneg (w / Real.pi - k)]
  refine ⟨?_, hy⟩
  have hs : |Real.sin w| = |Real.sin (w - k * Real.pi)| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hs]
  set y := w - k * Real.pi
  rcases le_total 0 y with h0 | h0
  · rw [abs_of_nonneg h0] at hy ⊢
    exact (Real.mul_le_sin h0 hy).trans (le_abs_self _)
  · rw [abs_of_nonpos h0] at hy ⊢
    have := Real.mul_le_sin (neg_nonneg.2 h0) hy
    rw [Real.sin_neg] at this
    exact this.trans (neg_le_abs _)

/-- Within `π/256·(1 + 2^-10)` of `kπ/128`, `|sin|` is at least `0.6·|r|`: no multiple of π is
nearer than `0.99·|r|`. -/
theorem d1_sin_ge (k : ℤ) {r : ℝ} (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) :
    3 / 5 * |r| ≤ |Real.sin (k * Real.pi / 128 + r)| := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  obtain ⟨m, hj, -⟩ := sin_ge_dist (k * Real.pi / 128 + r)
  -- the distance to `mπ` is at least `0.99·|r|`
  have hz : 99 / 100 * |r| ≤ |k * Real.pi / 128 + r - m * Real.pi| := by
    have e : k * Real.pi / 128 + r - m * Real.pi = ((k - 128 * m : ℤ) : ℝ) * (Real.pi / 128) + r := by
      push_cast; ring
    rw [e]
    by_cases hn : k - 128 * m = 0
    · rw [hn]; simp only [Int.cast_zero, zero_mul, zero_add]
      nlinarith [abs_nonneg r]
    · have h1 : (1 : ℝ) ≤ |((k - 128 * m : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
      have h2 : Real.pi / 128 ≤ |((k - 128 * m : ℤ) : ℝ) * (Real.pi / 128)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 128)]
        nlinarith
      have h3 := abs_sub_abs_le_abs_sub (((k - 128 * m : ℤ) : ℝ) * (Real.pi / 128)) (-r)
      rw [sub_neg_eq_add, abs_neg] at h3
      nlinarith [abs_nonneg r]
  have hS : 3 / 5 * |r| ≤ |Real.sin (k * Real.pi / 128 + r)| := by
    have h2pi : (1 / 2 : ℝ) * (99 / 100 * |r|) ≤ 2 / Real.pi * |k * Real.pi / 128 + r - m * Real.pi| := by
      have : (1 : ℝ) / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) hpi]; linarith
      exact mul_le_mul this hz (by positivity) (by positivity)
    -- `0.6 ≤ (2/π)·0.99` would need `π < 3.3`; use it directly
    have : 3 / 5 * |r| ≤ 2 / Real.pi * (99 / 100 * |r|) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg r)
      rw [div_mul_eq_mul_div, le_div_iff₀ hpi]
      nlinarith [Real.pi_lt_d2]
    have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    linarith
  exact hS

/-- **The per-entry budget, for every entry**: `|sin(kπ/128)|` is at most
`|sin(kπ/128 + r)| + |r|`, and `|r|` at most `|sin(kπ/128 + r)|/0.6`. -/
private theorem d1_budget (k : ℤ) {r : ℝ} (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) :
    1 / 2 ^ 58 * |Real.sin (k * Real.pi / 128)| + 1 / 2 ^ 57 * |r| ≤
      1 / 2 ^ 55 * |Real.sin (k * Real.pi / 128 + r)| := by
  have hS := d1_sin_ge k hr
  have hsa : |Real.sin (k * Real.pi / 128)| ≤ |Real.sin (k * Real.pi / 128 + r)| + |r| := by
    have := Real.abs_sin_sub_sin_le (k * Real.pi / 128) (k * Real.pi / 128 + r)
    rw [show k * Real.pi / 128 - (k * Real.pi / 128 + r) = -r by ring, abs_neg] at this
    have h := abs_sub_abs_le_abs_sub (Real.sin (k * Real.pi / 128)) (Real.sin (k * Real.pi / 128 + r))
    linarith
  nlinarith [abs_nonneg r, abs_nonneg (Real.sin (k * Real.pi / 128 + r))]

/-- **A kernel's error, relative.** A value within `A·|sin a| + B·|h| + c` of `sin(a + h + l)`, where
`h + l` is the reduced argument up to `ε·|r| + 2^-120`, is within `(3A + 2B + 2ε + 2^-56)·|sin X|`
of `sin X`: the per-entry budget (`d1_sin_ge`) bounds `|sin a|` by `3·|sin X|` and `|h|` by
`2·|sin X|`. -/
theorem d1_rel {k : ℤ} {X r δ h l v A B c ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : |v - Real.sin (k * Real.pi / 128 + (h + l))| ≤ A * |Real.sin (k * Real.pi / 128)| + B * |h| + c)
    (hc : c ≤ 1 / 2 ^ 118) (hl : |l| ≤ 1 / 2 ^ 50 * |h| + 1 / 2 ^ 70)
    (hX : Real.sin X = Real.sin (k * Real.pi / 128 + r))
    (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) (hred : |h + l - r| ≤ δ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 50) (hδ : δ ≤ ε * |r| + 1 / 2 ^ 120)
    (hlow : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    |v - Real.sin X| ≤ (3 * A + 2 * B + 2 * ε + 1 / 2 ^ 56) * |Real.sin X| := by
  set a := k * Real.pi / 128 with ha
  have hge : 3 / 5 * |r| ≤ |Real.sin (a + r)| := d1_sin_ge k hr
  rw [hX] at hlow ⊢
  set s := Real.sin (a + r) with hs
  have hs0 : 0 ≤ |s| := abs_nonneg s
  -- `|sin a| ≤ 3·|s|`
  have hS : |Real.sin a| ≤ 3 * |s| := by
    have h1 := Real.abs_sin_sub_sin_le a (a + r)
    rw [show a - (a + r) = -r by ring, abs_neg] at h1
    have h2 := abs_sub_abs_le_abs_sub (Real.sin a) s
    linarith
  -- `|h| ≤ 2·|s|`
  have hεr : ε * |r| ≤ ε * (5 / 3 * |s|) := mul_le_mul_of_nonneg_left (by linarith) hε0
  have hεs : ε * |s| ≤ 1 / 2 ^ 50 * |s| := mul_le_mul_of_nonneg_right hε hs0
  have hεs0 : 0 ≤ ε * |s| := mul_nonneg hε0 hs0
  have hδs : δ ≤ 2 * ε * |s| + 1 / 2 ^ 59 * |s| := by linarith
  have hH : |h| ≤ 2 * |s| := by
    have e : h = (h + l - r) + r - l := by ring
    have h1 : |h| ≤ δ + |r| + |l| := by
      calc |h| = |(h + l - r) + r - l| := by rw [← e]
        _ ≤ |(h + l - r) + r| + |l| := abs_sub _ _
        _ ≤ _ := by linarith [abs_add_le (h + l - r) r]
    linarith
  have hsin : |Real.sin (a + (h + l)) - s| ≤ δ := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [show a + (h + l) - (a + r) = h + l - r by ring]; exact hred
  have e1 : A * |Real.sin a| ≤ A * (3 * |s|) := mul_le_mul_of_nonneg_left hS hA
  have e2 : B * |h| ≤ B * (2 * |s|) := mul_le_mul_of_nonneg_left hH hB
  have e : v - s = (v - Real.sin (a + (h + l))) + (Real.sin (a + (h + l)) - s) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have : (3 * A + 2 * B + 2 * ε + 1 / 2 ^ 56) * |s| =
      A * (3 * |s|) + B * (2 * |s|) + 2 * ε * |s| + 1 / 2 ^ 56 * |s| := by ring
  rw [this]
  linarith

/-- Half an ulp of `v` is at least `2^-54·|v|`. -/
theorem half_ulp64 (v : ℝ) : 1 / 2 ^ 54 * |v| ≤ ulp v / 2 := by
  have := ulp_ge v
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith

/-- A value within `a·|s|` of `s`, rounded: within `(a + 2^-53·(1 + a) + 2^-139)·|s|`, for
`|s| ≥ 2^-61`. -/
theorem rel_round64 {y s a : ℝ} (h : |y - s| ≤ a * |s|) (hs : 1 / 2 ^ 61 ≤ |s|) :
    |Formats.BinaryInterchange.Model.roundAt fmt y - s| ≤ (a + 1 / 2 ^ 53 * (1 + a) + 1 / 2 ^ 139) * |s| := by
  have hr := roundAt_err y
  rw [u_eq] at hr
  have hη := η_le
  have hy : |y| ≤ (1 + a) * |s| := by have := abs_le_of_sub h; linarith
  have e : Formats.BinaryInterchange.Model.roundAt fmt y - s =
      (Formats.BinaryInterchange.Model.roundAt fmt y - y) + (y - s) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hη' : η ≤ 1 / 2 ^ 139 * |s| := by
    have : (1 : ℝ) / 2 ^ 139 * (1 / 2 ^ 61) ≤ 1 / 2 ^ 139 * |s| :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    linarith
  have : 1 / 2 ^ 53 * |y| ≤ 1 / 2 ^ 53 * ((1 + a) * |s|) :=
    mul_le_mul_of_nonneg_left hy (by norm_num)
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The faithful core, for any kernel**: a finite `(s0, t)` within `2^-58·(|sin a| + |rh|) +
2^-118` of `sin(a + rh + rl)` (`d1K_round` with FMA, `Mathri.NoFma.nfK_round` without), the
reduction within `δ`, the per-entry budget and the lower bound of `|sin x|` give a finite `s0 + t`
within one ulp, and within `23·2^-57·|sin x|` (for `tan`, which divides two of them). -/
theorem d1_core_of {s0 t rh rl : Binary64} {k : ℤ} {X r δ : ℝ} (f0 : Fin64 s0) (f1 : Fin64 t)
    (hk : |val s0 + val t - (Real.sin (k * Real.pi / 128) * Real.cos (val rh + val rl) +
      Real.cos (k * Real.pi / 128) * Real.sin (val rh + val rl))| ≤
        1 / 2 ^ 58 * |Real.sin (k * Real.pi / 128)| + 1 / 2 ^ 58 * |val rh| + 1 / 2 ^ 118)
    (hl : |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70)
    (hX : Real.sin X = Real.sin (k * Real.pi / 128 + r))
    (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) (hred : |val rh + val rl - r| ≤ δ)
    (hδ : δ ≤ 1 / 2 ^ 62 * |r| + 1 / 2 ^ 125) (hlow : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    Fin64 (s0 + t) ∧ |val (s0 + t) - Real.sin X| ≤ ulp (Real.sin X) ∧
      |val (s0 + t) - Real.sin X| ≤ 23 / 2 ^ 57 * |Real.sin X| := by
  set a := k * Real.pi / 128 with ha
  have hrel := d1_budget k hr
  have hge := d1_sin_ge k hr
  rw [← ha] at hrel hge
  rw [← Real.sin_add, ← add_assoc] at hk
  -- the reduction
  have hsr : |Real.sin (a + (val rh + val rl)) - Real.sin (a + r)| ≤ δ := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [show a + (val rh + val rl) - (a + r) = val rh + val rl - r by ring]; exact hred
  rw [← add_assoc] at hsr
  have hhr : |val rh| ≤ |r| + δ + 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70 := by
    have : |val rh| ≤ |val rh + val rl - r| + |r| + |val rl| := by
      have e : val rh = (val rh + val rl - r) + r - val rl := by ring
      calc |val rh| = |(val rh + val rl - r) + r - val rl| := by rw [← e]
        _ ≤ |(val rh + val rl - r) + r| + |val rl| := abs_sub _ _
        _ ≤ _ := by linarith [abs_add_le (val rh + val rl - r) r]
    linarith
  have hhr' : 1 / 2 ^ 58 * |val rh| ≤ 1 / 2 ^ 57 * |r| + 1 / 2 ^ 57 * δ + 1 / 2 ^ 127 := by
    have : |val rh| * (1 - 1 / 2 ^ 50) ≤ |r| + δ + 1 / 2 ^ 70 := by linarith
    nlinarith [abs_nonneg (val rh), abs_nonneg r]
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hred
  -- the sum before its rounding is within `3·2^-56·|sin x|`
  have hpre : |val s0 + val t - Real.sin X| ≤ 3 / 2 ^ 56 * |Real.sin X| := by
    rw [hX]
    have e : val s0 + val t - Real.sin (a + r) =
        (val s0 + val t - Real.sin (a + val rh + val rl)) +
          (Real.sin (a + val rh + val rl) - Real.sin (a + r)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [hX] at hlow
    have habs : 1 / 2 ^ 118 + 1 / 2 ^ 127 + δ + 1 / 2 ^ 57 * δ ≤
        1 / 2 ^ 56 * |Real.sin (a + r)| := by
      have hδ1 : δ ≤ 1 / 2 ^ 60 := by
        have : |r| ≤ 1 := hr.trans (by nlinarith [Real.pi_le_four])
        linarith
      linarith
    linarith
  have fsum : Fin64 (s0 + t) := by
    apply add_fin f0 f1
    have : |Real.sin X| ≤ 1 := Real.abs_sin_le_one X
    have h2 : |val s0 + val t| ≤ 2 := by
      have := abs_le_of_sub hpre; linarith
    exact h2.trans (le_trans (by norm_num) two64_le)
  refine ⟨fsum, ?_⟩
  rw [add_val fsum]
  have hs0 := abs_nonneg (Real.sin X)
  refine ⟨faithful ((hpre.trans (mul_le_mul_of_nonneg_right (by norm_num) hs0)).trans
    (half_ulp64 _)), ?_⟩
  exact (rel_round64 hpre hlow).trans
    (mul_le_mul_of_nonneg_right (by norm_num) hs0)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- **The faithful core.** The kernel's hypotheses (`d1K_round`), the reduction within `δ`, the
per-entry budget and the lower bound of `|sin x|` give a finite result within one ulp, and within
`23·2^-57·|sin x|`. -/
theorem d1_core {S1 S2 S3 C2 C3 MH sh sl ch cl rh rl : Binary64} {k : ℤ} {X r εt εc εs δ : ℝ}
    (fS1 : Fin64 S1) (fS2 : Fin64 S2) (fS3 : Fin64 S3) (fC2 : Fin64 C2) (fC3 : Fin64 C3)
    (fMH : Fin64 MH) (fsh : Fin64 sh) (fsl : Fin64 sl) (fch : Fin64 ch) (fcl : Fin64 cl)
    (frh : Fin64 rh) (frl : Fin64 rl)
    (hS1 : |val S1| ≤ 1 / 5) (hS2 : |val S2| ≤ 1 / 64) (hS3 : |val S3| ≤ 1 / 1024)
    (hC2 : |val C2| ≤ 1 / 16) (hC3 : |val C3| ≤ 1 / 256) (hMH : val MH = -1 / 2)
    (hεc : 0 ≤ εc) (hεc1 : εc ≤ 1 / 2 ^ 52) (hεs : 0 ≤ εs) (hεs1 : εs ≤ 1 / 2 ^ 52)
    (hpolyc : |Real.cos (val rh) - 1 - val rh * val rh *
      (-1 / 2 + val rh * val rh * (val C2 + val rh * val rh * val C3))| ≤ εc * (val rh * val rh))
    (hpolys : |Real.sin (val rh) - val rh - val rh * (val rh * val rh) *
      (val S1 + val rh * val rh * (val S2 + val rh * val rh * val S3))| ≤
        εs * (|val rh| * (val rh * val rh)))
    (hSH : |val sh| ≤ 1) (hCH : |val ch| ≤ 1)
    (hSL : |val sl| ≤ 1 / 2 ^ 52 * |val sh|) (hCL : |val cl| ≤ 1 / 2 ^ 52)
    (hεt1 : εt ≤ 1 / 2 ^ 60)
    (htS : |val sh + val sl - Real.sin (k * Real.pi / 128)| ≤ εt * |Real.sin (k * Real.pi / 128)|)
    (htC : |val ch + val cl - Real.cos (k * Real.pi / 128)| ≤ εt)
    (hch0 : val ch = 0 ∨ 1 / 256 ≤ |val ch|) (hsh0 : val sh = 0 ∨ 1 / 64 ≤ |val sh|)
    (hh : |val rh| ≤ 1 / 80) (hl : |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70)
    (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hX : Real.sin X = Real.sin (k * Real.pi / 128 + r))
    (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) (hred : |val rh + val rl - r| ≤ δ)
    (hδ : δ ≤ 1 / 2 ^ 62 * |r| + 1 / 2 ^ 125) (hlow : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    Fin64 ((d1KS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).1 + (d1KS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).2) ∧
      |val ((d1KS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).1 + (d1KS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).2) -
        Real.sin X| ≤ ulp (Real.sin X) ∧
      |val ((d1KS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).1 + (d1KS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).2) -
        Real.sin X| ≤ 23 / 2 ^ 57 * |Real.sin X| := by
  obtain ⟨f0, f1, hk⟩ := d1K_round fS1 fS2 fS3 fC2 fC3 fMH fsh fsl fch fcl frh frl hS1 hS2 hS3
    hC2 hC3 hMH hεc hεc1 hεs hεs1 hpolyc hpolys (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    hSH hCH hSL hCL hεt1 htS htC hch0 hsh0 hh hl hrh0
  exact d1_core_of f0 f1 hk hl hX hr hred hδ hlow

end Mathri.Sin
