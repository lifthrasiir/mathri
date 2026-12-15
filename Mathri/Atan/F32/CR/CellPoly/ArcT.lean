/-
The argument `t` of the CellPoly `mathri_asinf_cr` and `mathri_acosf_cr`
(`Mathri.Atan.F32.CR.CellPoly.ArcFn`) in any rounding mode: for a binary32 `0 < A < 1` (in binary64
`a`), `s = rnd(√rnd(1 - a·a))` is within `1.6·2^-52` of `S = √(1 - A²)` relatively, and

* `t = rnd(a/s)` within `3·2^-52` of `τ = A/S` relatively (`asinT_spec`, `A ≥ 2^-12`);
* `t = rnd(s/a)` within `3·2^-52` of `τ = S/A` relatively (`acosT_spec`).

`a·a` is exact (a binary32 squared is on the binary64 grid); `1 - a·a`, the root and the quotient
are rounded. `S ≥ 2^-12` since `A ≤ 1 - 2^-24`. `arc_total` turns the kernel's `2^-51` on `arctan t`
and the `3·2^-52` on `t` into `2^-49` on `arctan τ` (or `π - arctan τ`).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.ArcErr
public import Mathri.F32.Grid
import Mathri.Atan.F32.AsinRed
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem two_m1022_le' : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 400 := by
  rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- A binary32 below `1` is at most `1 - 2^-24`. -/
theorem f32_le_one_sub {A : ℝ} (h : F32.OnGrid A) (h1 : A < 1) : A ≤ 1 - 1 / 2 ^ 24 := by
  by_cases hA : A < 1 / 2
  · linarith only [hA]
  replace hA := not_lt.1 hA
  obtain ⟨n, hn⟩ := F32.exists_int_of_le h (-1) (by
    rw [abs_of_nonneg (by linarith only [hA])]; norm_num; linarith only [hA])
  rw [show (-1 : ℤ) - 23 = -24 by norm_num, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]
    at hn
  have hn1 : (n : ℝ) < 2 ^ 24 := by
    rw [hn] at h1
    have : (n : ℝ) * (1 / 2 ^ 24) * 2 ^ 24 < 1 * 2 ^ 24 :=
      mul_lt_mul_of_pos_right h1 (by norm_num)
    linarith only [this]
  have hn1' : n < 2 ^ 24 := by exact_mod_cast hn1
  have hn2 : n ≤ 2 ^ 24 - 1 := by omega
  have hn2' : (n : ℝ) ≤ 2 ^ 24 - 1 := by exact_mod_cast hn2
  rw [hn]
  linarith only [hn2']

/-- **`s`** against `S = √(1 - A²)`. -/
theorem arcS_spec (m : Mode) {a : Binary64} (ha : Fin64 a) (hg : F32.OnGrid (val a))
    (h0 : 0 < val a) (h1 : val a < 1) :
    Fin64 (arcSM m a) ∧ 1 / 2 ^ 12 ≤ √(1 - val a ^ 2) ∧ √(1 - val a ^ 2) ≤ 1 ∧
      |val (arcSM m a) - √(1 - val a ^ 2)| ≤ 16 / 10 / 2 ^ 52 * √(1 - val a ^ 2) := by
  set A := val a with hAd
  have hA1 := f32_le_one_sub hg h1
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  -- `a·a`, exact
  have hAA : A * A ≤ 1 := by nlinarith only [h0, h1]
  obtain ⟨fp, vp⟩ := mulM_exact m ha ha
    (by rw [abs_of_nonneg (by positivity)]; linarith only [hAA, show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
    (Mathri.Atan.sq_onGrid hg)
  -- `1 - a·a`, rounded
  obtain ⟨f1, v1⟩ := of_decodes (w := wACPOne) (q := 1) (by decide +kernel)
  set D := 1 - A ^ 2 with hDd
  have hD : 1 / 2 ^ 24 ≤ D := by
    have : A ^ 2 ≤ A := by nlinarith only [h0, h1]
    rw [hDd]; linarith only [this, hA1]
  have hD1 : D ≤ 1 := by rw [hDd]; nlinarith only [h0]
  have hdiff : val (f64w wACPOne) - val (ExecFloat.Binary.mul a a m) = D := by
    rw [v1, vp, hDd]; push_cast; ring
  obtain ⟨fd, vd⟩ := subM_spec m f1 fp
    (by rw [hdiff, abs_of_pos (by linarith only [hD])]; linarith only [hD1, show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  rw [hdiff] at vd
  set d := val (ExecFloat.Binary.sub (f64w wACPOne) (ExecFloat.Binary.mul a a m) m) with hdd
  have ed : |d - D| ≤ 1 / 2 ^ 52 * D := by
    rw [vd]
    have hDp : (0 : ℝ) < D := by linarith only [hD]
    have := roundAtM_relErr m (z := D)
      (by rw [abs_of_pos hDp]; exact le_trans two_m1022_le' (le_trans (by norm_num) hD))
    rwa [hu, abs_of_pos hDp] at this
  have hd0 : 0 ≤ d := by
    have := (abs_le.1 ed).1
    have h2 : 1 / 2 ^ 52 * D ≤ D := by linarith only [hD]
    linarith only [this, h2]
  -- the root
  obtain ⟨fs, es⟩ := sqrtM_err m fd hd0
  rw [hu, abs_of_nonneg (Real.sqrt_nonneg _)] at es
  have hS := Real.sqrt_nonneg D
  have hSlo : 1 / 2 ^ 12 ≤ √D := by
    rw [show (1 : ℝ) / 2 ^ 12 = √(1 / 2 ^ 24) by
      rw [show (1 : ℝ) / 2 ^ 24 = (1 / 2 ^ 12) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hD
  have hShi : √D ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hD1
  have hp := Mathri.Atan.sqrt_pert (by linarith only [hD]) hd0 ed (by norm_num) (by norm_num)
  have hp' : |√d - √D| ≤ 1 / 2 ^ 52 * √D := by
    have h2 : |√d - √D| * 1 ≤ |√d - √D| * (2 - 1 / 2 ^ 52) :=
      mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _)
    have h3 : 1 / 2 ^ 52 * √D ≤ 1 / 2 ^ 52 * √D := le_rfl
    linarith only [hp, h2, h3]
  have hp2 : |√d - √D| ≤ 1 / 2 ^ 53 * √D + 1 / 2 ^ 100 * √D := by
    have h2 : |√d - √D| * (2 - 1 / 2 ^ 52) ≤ 1 / 2 ^ 52 * √D := hp
    have h4 : 1 / 2 ^ 52 * |√d - √D| ≤ 1 / 2 ^ 52 * (1 / 2 ^ 52 * √D) :=
      mul_le_mul_of_nonneg_left hp' (by norm_num)
    nlinarith only [h2, h4, hS]
  have hsd : √d ≤ (1 + 1 / 2 ^ 52) * √D := by
    have := abs_sub_abs_le_abs_sub (√d) (√D)
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hS] at this
    linarith only [this, hp']
  have hη : 2 * η ≤ 1 / 2 ^ 100 * √D := by
    have : 2 * η = 1 / 2 ^ 1074 := by norm_num [η]
    rw [this]
    have h2 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 12) := by norm_num
    have := mul_le_mul_of_nonneg_left hSlo (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 100)
    linarith only [h2, this]
  refine ⟨fs, hSlo, hShi, ?_⟩
  have es' : |val (arcSM m a) - √d| ≤ 1 / 2 ^ 52 * √d + 2 * η := es
  have e : val (arcSM m a) - √D = (val (arcSM m a) - √d) + (√d - √D) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h5 : 1 / 2 ^ 52 * √d ≤ 1 / 2 ^ 52 * ((1 + 1 / 2 ^ 52) * √D) :=
    mul_le_mul_of_nonneg_left hsd (by norm_num)
  nlinarith only [es', hp2, h5, hη, hS]

/-- The quotient of `s`: `rnd(n/s)` or `rnd(s/n)` within `3·2^-52` of the quotient with `S`. -/
private theorem arc_quot {q Q : ℝ} (hQ : 0 < Q) (hq : |q - Q| ≤ 28 / 10 / 2 ^ 52 * Q) :
    |q - Q| ≤ 3 / 2 ^ 52 * Q :=
  hq.trans (mul_le_mul_of_nonneg_right (by norm_num) hQ.le)

/-- **`t = rnd(a/s)`**, for a binary32 `2^-12 ≤ A < 1`. -/
theorem asinT_spec (m : Mode) {a : Binary64} (ha : Fin64 a) (hg : F32.OnGrid (val a))
    (h0 : 1 / 2 ^ 12 ≤ val a) (h1 : val a < 1) :
    Fin64 (div64M m a (arcSM m a)) ∧
      |val (div64M m a (arcSM m a)) - val a / √(1 - val a ^ 2)| ≤
        3 / 2 ^ 52 * (val a / √(1 - val a ^ 2)) ∧
      1 / 2 ^ 12 ≤ val a / √(1 - val a ^ 2) ∧ val a / √(1 - val a ^ 2) ≤ 2 ^ 12 := by
  have hA0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  obtain ⟨fs, hSlo, hShi, es⟩ := arcS_spec m ha hg hA0 h1
  set S := √(1 - val a ^ 2) with hSd
  set s := val (arcSM m a) with hsd
  set A := val a with hAd
  have hSp : 0 < S := lt_of_lt_of_le (by norm_num) hSlo
  have hs : (1 - 16 / 10 / 2 ^ 52) * S ≤ s := by have := (abs_le.1 es).1; linarith only [this]
  have hsp : 0 < s := lt_of_lt_of_le (by nlinarith only [hSp]) hs
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have hτ0 : 1 / 2 ^ 12 ≤ A / S := by
    rw [le_div_iff₀ hSp]; nlinarith only [h0, hShi, hSp]
  have hτ1 : A / S ≤ 2 ^ 12 := by
    rw [div_le_iff₀ hSp]
    have := mul_le_mul_of_nonneg_left hSlo (by norm_num : (0 : ℝ) ≤ 2 ^ 12)
    linarith only [this, h1, show (2 : ℝ) ^ 12 * (1 / 2 ^ 12) = 1 by norm_num]
  have hAs : A / s ≤ 2 ^ 13 := by
    rw [div_le_iff₀ hsp]
    have h2 : (1 - 16 / 10 / 2 ^ 52) * (1 / 2 ^ 12) ≤ (1 - 16 / 10 / 2 ^ 52) * S :=
      mul_le_mul_of_nonneg_left hSlo (by norm_num)
    have h3 : (2 : ℝ) ^ 13 * ((1 - 16 / 10 / 2 ^ 52) * (1 / 2 ^ 12)) ≤ 2 ^ 13 * s :=
      mul_le_mul_of_nonneg_left (h2.trans hs) (by norm_num)
    have h4 : (1 : ℝ) ≤ 2 ^ 13 * ((1 - 16 / 10 / 2 ^ 52) * (1 / 2 ^ 12)) := by norm_num
    linarith only [h1, h3, h4]
  have hAs0 : 1 / 2 ^ 14 ≤ A / s := by
    rw [le_div_iff₀ hsp]
    have : s ≤ 2 := by have := (abs_le.1 es).2; nlinarith only [this, hShi, hSp]
    nlinarith only [this, h0]
  obtain ⟨ft, et⟩ := divM_relErr m ha fs hsp.ne'
    (by
      rw [abs_of_pos (div_pos hA0 hsp)]
      exact le_trans (by
        rw [show (1 : ℝ) / 2 ^ 14 = 2 ^ (-14 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hAs0)
    (by
      rw [abs_of_pos (div_pos hA0 hsp)]
      exact hAs.trans (by norm_num))
  rw [hu, abs_of_pos (div_pos hA0 hsp)] at et
  refine ⟨ft, arc_quot (div_pos hA0 hSp) ?_, hτ0, hτ1⟩
  -- `|A/s - A/S| = (A/S)·|S - s|/s`
  have e1 : A / s - A / S = (A / S) * ((S - s) / s) := by field_simp
  have h2 : |A / s - A / S| ≤ (A / S) * (17 / 10 / 2 ^ 52) := by
    rw [e1, abs_mul, abs_of_pos (div_pos hA0 hSp), abs_div, abs_of_pos hsp]
    apply mul_le_mul_of_nonneg_left _ (div_pos hA0 hSp).le
    rw [div_le_iff₀ hsp, abs_sub_comm]
    have : 16 / 10 / 2 ^ 52 * S ≤ 17 / 10 / 2 ^ 52 * ((1 - 16 / 10 / 2 ^ 52) * S) := by
      nlinarith only [hSp]
    have h3 : 17 / 10 / 2 ^ 52 * ((1 - 16 / 10 / 2 ^ 52) * S) ≤ 17 / 10 / 2 ^ 52 * s :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    linarith only [es, this, h3]
  have h3 : A / s ≤ (A / S) * (1 + 17 / 10 / 2 ^ 52) := by
    have := (abs_le.1 h2).2; linarith only [this]
  have h4 : 1 / 2 ^ 52 * (A / s) ≤ 1 / 2 ^ 52 * ((A / S) * (1 + 17 / 10 / 2 ^ 52)) :=
    mul_le_mul_of_nonneg_left h3 (by norm_num)
  have hτ := (div_pos hA0 hSp).le
  have et' : |val (div64M m a (arcSM m a)) - A / s| ≤ 1 / 2 ^ 52 * (A / s) := et
  have e2 : val (div64M m a (arcSM m a)) - A / S =
      (val (div64M m a (arcSM m a)) - A / s) + (A / s - A / S) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  nlinarith only [et', h2, h4, hτ]

/-- **`t = rnd(s/a)`**, for a binary32 `0 < A < 1`. -/
theorem acosT_spec (m : Mode) {a : Binary64} (ha : Fin64 a) (hg : F32.OnGrid (val a))
    (h0 : 0 < val a) (h1 : val a < 1) :
    Fin64 (div64M m (arcSM m a) a) ∧
      |val (div64M m (arcSM m a) a) - √(1 - val a ^ 2) / val a| ≤
        3 / 2 ^ 52 * (√(1 - val a ^ 2) / val a) ∧
      1 / 2 ^ 12 ≤ √(1 - val a ^ 2) / val a ∧ √(1 - val a ^ 2) / val a ≤ 2 ^ 149 := by
  obtain ⟨fs, hSlo, hShi, es⟩ := arcS_spec m ha hg h0 h1
  have hA149 := Mathri.Atan.pos_ge hg h0
  set S := √(1 - val a ^ 2) with hSd
  set s := val (arcSM m a) with hsd
  set A := val a with hAd
  have hSp : 0 < S := lt_of_lt_of_le (by norm_num) hSlo
  have hs : (1 - 16 / 10 / 2 ^ 52) * S ≤ s := by have := (abs_le.1 es).1; linarith only [this]
  have hs2 : s ≤ (1 + 16 / 10 / 2 ^ 52) * S := by have := (abs_le.1 es).2; linarith only [this]
  have hsp : 0 < s := lt_of_lt_of_le (by nlinarith only [hSp]) hs
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have hτ0 : 1 / 2 ^ 12 ≤ S / A := by
    rw [le_div_iff₀ h0]; nlinarith only [hSlo, h1, h0]
  have hτ1 : S / A ≤ 2 ^ 149 := by
    rw [div_le_iff₀ h0]
    have := mul_le_mul_of_nonneg_left hA149 (by norm_num : (0 : ℝ) ≤ 2 ^ 149)
    linarith only [this, hShi, show (2 : ℝ) ^ 149 * (1 / 2 ^ 149) = 1 by norm_num]
  have hsA0 : 1 / 2 ^ 13 ≤ s / A := by
    rw [le_div_iff₀ h0]
    have h2 : (1 - 16 / 10 / 2 ^ 52) * (1 / 2 ^ 12) ≤ (1 - 16 / 10 / 2 ^ 52) * S :=
      mul_le_mul_of_nonneg_left hSlo (by norm_num)
    nlinarith only [h2, hs, h1, h0]
  have hsA1 : s / A ≤ 2 ^ 150 := by
    rw [div_le_iff₀ h0]
    have := mul_le_mul_of_nonneg_left hA149 (by norm_num : (0 : ℝ) ≤ 2 ^ 150)
    have h3 : s ≤ 2 := by nlinarith only [hs2, hShi]
    linarith only [this, h3, show (2 : ℝ) ^ 150 * (1 / 2 ^ 149) = 2 by norm_num]
  obtain ⟨ft, et⟩ := divM_relErr m fs ha h0.ne'
    (by
      rw [abs_of_pos (div_pos hsp h0)]
      exact le_trans (by
        rw [show (1 : ℝ) / 2 ^ 13 = 2 ^ (-13 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hsA0)
    (by
      rw [abs_of_pos (div_pos hsp h0)]
      exact hsA1.trans (by
        rw [show (2 : ℝ) ^ 150 = 2 ^ (150 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  rw [hu, abs_of_pos (div_pos hsp h0)] at et
  refine ⟨ft, arc_quot (div_pos hSp h0) ?_, hτ0, hτ1⟩
  have e1 : s / A - S / A = (s - S) / A := by ring
  have h2 : |s / A - S / A| ≤ 16 / 10 / 2 ^ 52 * (S / A) := by
    rw [e1, abs_div, abs_of_pos h0, div_le_iff₀ h0, mul_div_assoc', div_mul_cancel₀ _ h0.ne']
    exact es
  have h3 : s / A ≤ (S / A) * (1 + 16 / 10 / 2 ^ 52) := by
    have := (abs_le.1 h2).2; linarith only [this]
  have h4 : 1 / 2 ^ 52 * (s / A) ≤ 1 / 2 ^ 52 * ((S / A) * (1 + 16 / 10 / 2 ^ 52)) :=
    mul_le_mul_of_nonneg_left h3 (by norm_num)
  have hτ := (div_pos hSp h0).le
  have et' : |val (div64M m (arcSM m a) a) - s / A| ≤ 1 / 2 ^ 52 * (s / A) := et
  have e2 : val (div64M m (arcSM m a) a) - S / A =
      (val (div64M m (arcSM m a) a) - s / A) + (s / A - S / A) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  nlinarith only [et', h2, h4, hτ]

/-! ## From `t` to `τ` -/

/-- **The total error**: the kernel within `2^-51` of `F(t)`, `t` within `3·2^-52` of `τ`, give
`y` within `2^-49` of `F(τ)` (`F = arctan`, or `π - arctan` with `neg`). -/
theorem arc_total (neg : Bool) {t τ y : ℝ} (hτ : 0 < τ) (ht : |t - τ| ≤ 3 / 2 ^ 52 * τ)
    (hy : |y - arcFT neg t| ≤ 1 / 2 ^ 51 * arcFT neg t) :
    |y - arcFT neg τ| ≤ 1 / 2 ^ 49 * arcFT neg τ := by
  have hlo : (1 - 3 / 2 ^ 52) * τ ≤ t := by have := (abs_le.1 ht).1; linarith only [this]
  have htp : 0 < t := lt_of_lt_of_le (by nlinarith only [hτ]) hlo
  have htτ : 0 < t * τ := mul_pos htp hτ
  have hD := Mathri.Real.abs_arctan_sub_le (a := t) (b := τ) (by linarith only [htτ])
  have hD' : |arctan t - arctan τ| ≤ 3 / 2 ^ 52 * τ / (1 + t * τ) :=
    hD.trans (div_le_div_of_nonneg_right ht (by linarith only [htτ]))
  -- `|arctan t - arctan τ| ≤ 4·2^-52·F(τ)`
  have hΔ : |arcFT neg t - arcFT neg τ| ≤ 4 / 2 ^ 52 * arcFT neg τ := by
    have hpos : 0 < 1 + t * τ := by linarith only [htτ]
    cases neg with
    | false =>
      simp only [arcFT, Bool.false_eq_true, ↓reduceIte]
      have hat := Mathri.Real.div_one_add_sq_le_arctan hτ.le
      -- `τ/(1 + tτ) ≤ (1 + 4·2^-52)/(1 + ...)·τ/(1 + τ²)`
      have h1 : (1 - 3 / 2 ^ 52) * (1 + τ ^ 2) ≤ 1 + t * τ := by
        have := mul_le_mul_of_nonneg_right hlo hτ.le
        nlinarith only [this, hτ]
      have h2 : 3 / 2 ^ 52 * τ / (1 + t * τ) ≤ 4 / 2 ^ 52 * (τ / (1 + τ ^ 2)) := by
        rw [div_le_iff₀ hpos]
        have hq : 0 < 1 + τ ^ 2 := by positivity
        have e : 4 / 2 ^ 52 * (τ / (1 + τ ^ 2)) * (1 + t * τ) ≥
            4 / 2 ^ 52 * (τ / (1 + τ ^ 2)) * ((1 - 3 / 2 ^ 52) * (1 + τ ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have e2 : 4 / 2 ^ 52 * (τ / (1 + τ ^ 2)) * ((1 - 3 / 2 ^ 52) * (1 + τ ^ 2)) =
            4 / 2 ^ 52 * (1 - 3 / 2 ^ 52) * τ := by field_simp
        rw [e2] at e
        nlinarith only [e, hτ]
      calc |arctan t - arctan τ| ≤ 3 / 2 ^ 52 * τ / (1 + t * τ) := hD'
        _ ≤ 4 / 2 ^ 52 * (τ / (1 + τ ^ 2)) := h2
        _ ≤ 4 / 2 ^ 52 * arctan τ := mul_le_mul_of_nonneg_left hat (by norm_num)
    | true =>
      simp only [arcFT, ↓reduceIte]
      rw [show π - arctan t - (π - arctan τ) = -(arctan t - arctan τ) by ring, abs_neg]
      have hr : τ / (1 + t * τ) ≤ 2 := by
        rw [div_le_iff₀ hpos]
        by_cases hτ2 : τ ≤ 2
        · nlinarith only [hτ2, htτ]
        · replace hτ2 := not_le.1 hτ2
          have : τ / 2 ≤ t := by nlinarith only [hlo, hτ]
          nlinarith only [this, hτ2, hτ]
      have h3 : 3 / 2 ^ 52 * τ / (1 + t * τ) ≤ 6 / 2 ^ 52 := by
        rw [mul_div_assoc]
        have := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 3 / 2 ^ 52)
        linarith only [this]
      have hpi := arctan_lt_pi_div_two τ
      have h3' := pi_gt_three
      have h4 : 6 / 2 ^ 52 ≤ 4 / 2 ^ 52 * (π - arctan τ) := by
        nlinarith only [hpi, h3']
      linarith only [hD', h3, h4]
  have hF0 : 0 ≤ arcFT neg τ := by
    unfold arcFT; split_ifs
    · have := arctan_lt_pi_div_two τ; have := pi_pos; linarith
    · exact (arctan_pos.2 hτ).le
  have hFt : arcFT neg t ≤ (1 + 4 / 2 ^ 52) * arcFT neg τ := by
    have := (abs_le.1 hΔ).2; linarith only [this]
  have h5 : 1 / 2 ^ 51 * arcFT neg t ≤ 1 / 2 ^ 51 * ((1 + 4 / 2 ^ 52) * arcFT neg τ) :=
    mul_le_mul_of_nonneg_left hFt (by norm_num)
  have e : y - arcFT neg τ = (y - arcFT neg t) + (arcFT neg t - arcFT neg τ) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  nlinarith only [hy, hΔ, h5, hF0]

/-- **The kernel against `F(τ)`**, from `t` within `3·2^-52` of `τ`: within `2^-49·F(τ)`. -/
theorem arcKer_tau (m : Mode) {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} (hI : ACPInst W c2 c4 c6 d)
    (hP : ACPPolyOK c2 c4 c6) {neg : Bool} {L : List (BitVec 64)} (hL : ArcTabOK neg L)
    {t : Binary64} (hf : Fin64 t) {τ : ℝ} (hτ0 : 1 / 2 ^ 12 ≤ τ) (hτ1 : τ ≤ 2 ^ 149)
    (ht : |val t - τ| ≤ 3 / 2 ^ 52 * τ) :
    Fin64 (arcKerM m W L neg t) ∧
      |val (arcKerM m W L neg t) - arcFT neg τ| ≤ 1 / 2 ^ 49 * arcFT neg τ := by
  have hτ : 0 < τ := lt_of_lt_of_le (by norm_num) hτ0
  have h1 := abs_le.1 ht
  obtain ⟨fy, ey⟩ := arcKer_acc m hI hP hL hf
    (by nlinarith only [h1.1, hτ0]) (by nlinarith only [h1.2, hτ1])
  exact ⟨fy, arc_total neg hτ ht ey⟩

end Mathri.Atan
