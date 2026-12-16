/-
The two cases of the FMA-free kernel of the binary64 `asinh_p1`, `acosh_p1` and `atanh_p1`
(`Mathri.Asinh.lnP1N`), as `Mathri.Asinh.F64.P1.ErrCase`: near `1` with `K = 0` (`lnP1N_one`) and
elsewhere (`lnP1N_gen`), and the correction `e` (`lnP1N_corr`).
-/
module

public import Mathri.Asinh.F64.P1.NoFma.Err
public import Mathri.Log2.F64.P1.Kernel
public import Mathri.Asinh.F64.NoFma.LnRed

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- Near `1` with `K = 0`: the tail against `y = log(1 + w) + D`. -/
theorem lnP1N_one {w ws Y D tlz r ce lo2 t P0 φ : ℝ} (vw : w = ws)
    (hYw : Y = Real.log (1 + w) + D) (hY28 : 1 / 2 ^ 28 ≤ |Y|) (hwsb : |ws| ≤ 1 / 54)
    (hAb : |tlz * r| ≤ 1 / 2 ^ 47)
    (eD : |ce - D| ≤ |tlz * r| * |ws| ^ 3 * (54 / 53) + 1 / 2 ^ 88)
    (elo2 : |lo2 - ce| ≤ 1 / 2 ^ 53 * |ce| + 1 / 2 ^ 1075) (bce : |ce| ≤ 1 / 2 ^ 45)
    (hwb : |w| ≤ 1 / 54) (hφ1 : φ ≤ 1 / 2 ^ 55 + 1 / 2 ^ 62)
    (hφ : |w * P0 - Real.log (1 + w)| ≤ φ * |w|)
    (et : |t - (w * P0 + lo2)| ≤ 1 / 2 ^ 53 * |w * P0 + lo2| + 16 / 2 ^ 53 * (w * w) +
      4 / 2 ^ 53 * |lo2| + |w| / 2 ^ 71 + 1 / 2 ^ 185)
    (hYmax : |Y| ≤ 800) (hDb : |D| ≤ 1 / 2 ^ 47) :
    |t - Y| ≤ 186 / 100 * (1 / 2 ^ 53) * |Y| ∧ |t| ≤ 1000 := by
  have hws3 : |ws| ^ 3 ≤ |ws| / 2916 := by
    have h0 := abs_nonneg ws
    have h2 : |ws| ^ 2 ≤ 1 / 2916 := by nlinarith only [hwsb, h0]
    nlinarith only [h2, h0]
  have hAws : |tlz * r| * |ws| ^ 3 * (54 / 53) ≤ |w| / 2 ^ 58 := by
    rw [vw]
    have h0 := abs_nonneg ws
    have := mul_le_mul hAb hws3 (pow_nonneg h0 3) (by norm_num)
    linarith only [this, h0]
  have h2 := mul_le_mul_of_nonneg_left bce (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have hlo2' : |lo2 - D| ≤ |w| / 2 ^ 58 + 1 / 2 ^ 87 := by
    have e1 : lo2 - D = (lo2 - ce) + (ce - D) := by ring
    rw [e1]
    have := abs_add_le (lo2 - ce) (ce - D)
    linarith only [this, elo2, eD, hAws, h2]
  have hlo2b' : |lo2| ≤ 1 / 2 ^ 44 := by
    have := abs_sub_abs_le_abs_sub lo2 ce
    linarith only [this, elo2, bce, h2]
  have ht := p1nN_real hwb hφ1 (by rw [div_one]; exact hφ) (abs_log_one_add_ge hwb) hYw hY28
    (hDb.trans (by norm_num)) hlo2' hlo2b' et
  refine ⟨ht, ?_⟩
  have h1 := abs_sub_abs_le_abs_sub t Y
  have h3 := mul_le_mul_of_nonneg_left hYmax (by norm_num : (0 : ℝ) ≤ 186 / 100 * (1 / 2 ^ 53))
  linarith only [h1, h3, ht, hYmax]

/-- Elsewhere: `|y| ≥ 1/72`, `|w|`, `|w*|` at most `0.29·|y|`, and the sum within `0.85u·|y|`. -/
theorem lnP1N_gen {K : ℤ} {z ws w D Y lo ce lo2 tlz r P0 φ : ℝ} (hz0 : 0 < z)
    (hlzb : |Real.log z| ≤ 43 / 100) (hKb : |(K : ℝ)| ≤ 1100) (hwb : |w| ≤ 1 / 54)
    (hwsb : |ws| ≤ 1 / 54) (ew : |w - ws| ≤ 1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71)
    (hfar : K = 0 → |ws| ≤ 1 / 256 ∧ (z ≤ 1 - 1 / 70 ∨ 1 + 1 / 70 ≤ z))
    (hYG : Y = (K * Real.log 2 + Real.log z) + D) (hDb : |D| ≤ 1 / 2 ^ 47)
    (hlob : |lo| ≤ |(K : ℝ)| / 2 ^ 39 + 1 / 2 ^ 42)
    (bce : |ce| ≤ 1 / 2 ^ 45) (hlo2b : |lo2| ≤ |(K : ℝ)| / 2 ^ 38 + 1 / 2 ^ 41)
    (hAb : |tlz * r| ≤ 1 / 2 ^ 47) (hφ1 : φ ≤ 1 / 2 ^ 55 + 1 / 2 ^ 62)
    (hφ : |w * P0 - Real.log (1 + w)| ≤ φ * |w|) :
    |(K : ℝ)| / 2 ^ 95 + 1 / 2 ^ 94 +
      (1 / 2 ^ 80 + (1 / 2 ^ 53 * |lo + ce| + 1 / 2 ^ 1075) +
        (|tlz * r| * |ws| ^ 3 * (54 / 53) + 1 / 2 ^ 88)) +
      (1 / 2 ^ 53 * |w * P0 + lo2| + 16 / 2 ^ 53 * (w * w) + 4 / 2 ^ 53 * |lo2| +
        |w| / 2 ^ 71 + 1 / 2 ^ 185) + φ * |w| +
      (1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71) / (1 - 1 / 54) / 1 + 1 / 2 ^ 1075 ≤
        85 / 100 * (1 / 2 ^ 53) * |Y| := by
  set G := |(K : ℝ) * Real.log 2 + Real.log z| with hGd
  have ew' : |w - ws| ≤ 2 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hwsb (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [ew, this]
  have hGb := ln_farN hz0 hlzb hwb hwsb ew' hfar
  rw [← hGd] at hGb
  obtain ⟨hG71, hGK, hwG, hwsG⟩ := hGb
  have h1 := abs_sub_abs_le_abs_sub ((K : ℝ) * Real.log 2 + Real.log z) (-D)
  rw [abs_neg, sub_neg_eq_add, ← hYG, ← hGd] at h1
  have hGY1 : G ≤ |Y| + 1 / 2 ^ 47 := by linarith only [h1, hDb]
  have hY72 : 1 / 72 ≤ |Y| := by linarith only [h1, hDb, hG71]
  have hY0 := abs_nonneg Y
  have hKY : |(K : ℝ)| ≤ 4 * |Y| + 1 / 2 ^ 40 := by linarith only [hGK, hGY1, hY0]
  have hwsY : |ws| ≤ 29 / 100 * |Y| := by linarith only [hwsG, hGY1, hY72]
  have hws3 : |tlz * r| * |ws| ^ 3 * (54 / 53) ≤ |Y| / 2 ^ 60 := by
    have h0 := abs_nonneg ws
    have h2 : |ws| ^ 2 ≤ 1 / 54 * (1 / 54) := by nlinarith only [hwsb, h0]
    have h3 : |ws| ^ 3 ≤ 1 / 54 * (1 / 54) * (29 / 100 * |Y|) := by
      rw [pow_succ]; exact mul_le_mul h2 hwsY h0 (by norm_num)
    have := mul_le_mul hAb h3 (pow_nonneg h0 3) (by norm_num)
    linarith only [this, hY0]
  have hloce : |lo + ce| ≤ 1100 / 2 ^ 39 + 1 / 2 ^ 41 := by
    have := abs_add_le lo ce
    linarith only [this, hlob, bce, hKb]
  exact p1gN_real (Y := Y) (w := w) (ws := ws) (lo := lo2) (εC := |(K : ℝ)| / 2 ^ 95)
    (εT := 1 / 2 ^ 94) (P0 := P0) (φ := φ)
    (Elo := 1 / 2 ^ 80 + (1 / 2 ^ 53 * |lo + ce| + 1 / 2 ^ 1075) +
      (|tlz * r| * |ws| ^ 3 * (54 / 53) + 1 / 2 ^ 88))
    (by linarith only [hY72])
    (by linarith only [hwG, hGY1, hY72]) hwsY hwb
    (by
      have h2 : 1 / 2 ^ 53 * |lo + ce| ≤ 1 / 2 ^ 53 * (1100 / 2 ^ 39 + 1 / 2 ^ 41) :=
        mul_le_mul_of_nonneg_left hloce (by norm_num)
      linarith only [h2, hws3, hY72])
    (by linarith only [hlo2b, hKY, hY72]) (by linarith only [hKY, hY72])
    (by linarith only [hY72]) hφ1 (by rw [div_one]; exact hφ) (abs_log_one_add_le' hwb)

/-- **The correction without FMA** `e = RN(RN(d·RN(RN(w·w) - w)) + d)`, `d = RN(RN(tl·sc)·R)`,
against `log(1 + A/(1 + w*))`, `A = tl·sc·R`. -/
theorem lnP1N_corr {tl sc R w : Binary64} {r ws tlz : ℝ} (ftl : Fin64 tl) (fsc : Fin64 sc)
    (fR : Fin64 R) (fw : Fin64 w) (vR : val R = r) (htlz : val tl * val sc = tlz) (hr0 : 0 < r)
    (hr15 : r ≤ 3 / 2) (hwsb : |ws| ≤ 1 / 54) (hwb : |val w| ≤ 1 / 54)
    (ew : |val w - ws| ≤ 1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71) (htlzb : |tlz| ≤ 1 / 2 ^ 46)
    (hAb : |tlz * r| ≤ 1 / 2 ^ 47) :
    Fin64 ((tl * sc * R) * (w * w - w) + tl * sc * R) ∧
      |val ((tl * sc * R) * (w * w - w) + tl * sc * R) -
        Real.log (1 + tlz * r / (1 + ws))| ≤ |tlz * r| * |ws| ^ 3 * (54 / 53) + 1 / 2 ^ 88 ∧
      |val ((tl * sc * R) * (w * w - w) + tl * sc * R)| ≤ 1 / 2 ^ 45 := by
  obtain ⟨fd1, ed1, -⟩ := mul_step ftl fsc (B := 1) (by
    rw [htlz]; exact htlzb.trans (by norm_num)) (by norm_num)
  rw [htlz] at ed1
  have bd1 : |val (tl * sc)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (tl * sc)) tlz
    have h2 := mul_le_mul_of_nonneg_left htlzb (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, ed1, h2, htlzb]
  obtain ⟨fd, ed, -⟩ := mul_step fd1 fR (B := 2) (by
    rw [abs_mul, vR, abs_of_pos hr0]
    nlinarith only [bd1, hr15, hr0, abs_nonneg (val (tl * sc))]) (by norm_num)
  rw [vR] at ed
  have bd : |val (tl * sc * R)| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub (val (tl * sc * R)) (val (tl * sc) * r)
    have h2 : |val (tl * sc) * r| ≤ 1 * (3 / 2) := by
      rw [abs_mul, abs_of_pos hr0]; exact mul_le_mul bd1 hr15 hr0.le (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, ed, h2, h3]
  obtain ⟨fw2, ew2, bw2⟩ := mul_step fw fw (B := 1 / 2916) (by
    rw [abs_mul]; have := mul_le_mul hwb hwb (abs_nonneg _) (by norm_num); linarith only [this])
    (by norm_num)
  have fg : Fin64 (w * w - w) := sub_fin fw2 fw (big4096 (by
    have := abs_sub (val (w * w)) (val w); linarith only [this, bw2, hwb]))
  have eg := rn64 (val (w * w) - val w)
  rw [← sub_val fg] at eg
  have bg : |val (w * w - w)| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val (w * w - w)) (val (w * w) - val w)
    have h2 := abs_sub (val (w * w)) (val w)
    have h3 : 1 / 2 ^ 53 * |val (w * w) - val w| ≤ 1 / 2 ^ 53 * (2 * (1 / 2916) + 1 + 1 / 54) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, bw2, hwb]) (by norm_num)
    linarith only [this, h2, eg, bw2, hwb, h3]
  obtain ⟨fm, em, bm⟩ := mul_step fd fg (B := 12) (by
    rw [abs_mul]; nlinarith only [bd, bg, abs_nonneg (val (tl * sc * R)),
      abs_nonneg (val (w * w - w))]) (by norm_num)
  have fce : Fin64 ((tl * sc * R) * (w * w - w) + tl * sc * R) := add_fin fm fd (big4096 (by
    have := abs_add_le (val (tl * sc * R * (w * w - w))) (val (tl * sc * R))
    linarith only [this, bm, bd]))
  have ece := rn64 (val ((tl * sc * R) * (w * w - w)) + val (tl * sc * R))
  rw [← add_val fce] at ece
  obtain ⟨eD, bce⟩ := p1eN_real (u := 1 / 2 ^ 53) (η := 1 / 2 ^ 1075) rfl (by norm_num) hr0 hr15
    hwsb htlzb hAb ew ed1 ed ew2 eg em ece
  exact ⟨fce, eD, bce⟩

end Mathri.Asinh
