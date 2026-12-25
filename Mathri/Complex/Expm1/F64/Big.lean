/-
`(H·G)·H`, `H = B^(x/2)`, where `B^x` is large, against a part of `B^z - 1`, overflow included
(`big_part`). Where `H·G` or `H` is infinite, the modulus is above `2^1900`, one of its ulps is
beyond binary64, and only the sign counts.
-/
module

public import Mathri.Complex.Norm
public import Mathri.Complex.Expm1.F64.Real
import Mathri.Complex.Sinh.F64.Last
import Mathri.Complex.Sinh.Special

@[expose] public section

namespace Mathri.Complex.Expm1

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val)

private theorem infOf_mul_inf (r : ℝ) : F64.infOf64 r * F64.inf64 = F64.infOf64 r := by
  unfold F64.infOf64
  split_ifs <;> decide

private theorem infOf_mul {H : Binary64} (fH : Fin64 H) (h0 : 0 < val H) (r : ℝ) :
    F64.infOf64 r * H = F64.infOf64 r := by
  obtain ⟨h1, h2⟩ := inf_mul fH h0.ne'
  rcases lt_or_ge r 0 with hr | hr
  · rw [infOf64_neg hr, h2, infOf64_neg (by linarith only [h0])]
  · have e : F64.infOf64 r = F64.inf64 := by unfold F64.infOf64; rw [ite_eq_right (not_lt.2 hr)]; rfl
    rw [e, h1, infOf64_pos h0]

/-- An infinity of the right sign, where an ulp of the modulus is beyond binary64. -/
private theorem within_inf {G g X r e : ℝ} (hs : G < 0 ↔ g < 0) (hX : 0 ≤ X) (hr : |r - X * g| ≤ 1)
    (he : F64.max64 + 1 < e) : Within64 (F64.infOf64 G) r e := by
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  rcases lt_or_ge G 0 with h | h
  · have := mul_nonpos_of_nonneg_of_nonpos hX (hs.1 h).le
    exact .inr (.inr ⟨infOf64_neg h, by linarith only [this, h2, he]⟩)
  · have := mul_nonneg hX (not_lt.1 (fun h' => not_lt.2 h (hs.2 h')))
    refine .inr (.inl ⟨?_, by linarith only [this, h1, he]⟩)
    unfold F64.infOf64; rw [ite_eq_right (not_lt.2 h)]; rfl

private theorem max_le : F64.max64 + 1 < 2 ^ 1030 ∧ 2 ^ 1023 ≤ F64.max64 := by
  rw [F64.max64_def, show (2 : ℝ) ^ 1030 = 2 ^ 971 * 2 ^ 59 by rw [← pow_add],
    show (2 : ℝ) ^ 1024 = 2 ^ 971 * 2 ^ 53 by rw [← pow_add],
    show (2 : ℝ) ^ 1023 = 2 ^ 971 * 2 ^ 52 by rw [← pow_add]]
  have h : (1 : ℝ) ≤ 2 ^ 971 := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ 971 = m at h ⊢
  norm_num
  constructor <;> linarith only [h]

/-- The modulus is so large that an ulp is beyond binary64. -/
private theorem huge {h N e : ℝ} (hh1 : 2 ^ 1010 ≤ h) (hN : h * h ≤ N + 1) (he : 1 ≤ e) :
    F64.max64 + 1 < e * F64.ulp N := by
  have h0 : (0 : ℝ) < 2 ^ 1010 := by positivity
  have h1 := mul_le_mul hh1 hh1 h0.le (h0.le.trans hh1)
  have h2 := (F64.ulp_ge N)
  have h3 := le_abs_self N
  have h4 := mul_le_mul_of_nonneg_right he (ulp64_nonneg N)
  have h5 := max_le.1
  rw [show (2 : ℝ) ^ (-53 : ℤ) = uu by unfold uu; norm_num, uu_eq] at h2
  rw [show (2 : ℝ) ^ 1010 * 2 ^ 1010 = 2 ^ 1030 * 2 ^ 990 by rw [← pow_add, ← pow_add]] at h1
  have h6 : (2 : ℝ) ^ 1030 * 2 ^ 60 ≤ 2 ^ 1030 * 2 ^ 990 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by positivity)
  have h7 : (1 : ℝ) ≤ 2 ^ 1030 := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ 1030 = m at h5 h6 h7 h1
  generalize m * 2 ^ 990 = n at h6 h1
  norm_num at h6
  linarith only [h1, h2, h3, h4, h5, h6, h7, hN]

/-- The errors of `T = RN(H·G)` and of `T·H`, against `h·g` and `h·g·h`. -/
private theorem big_err {H G T h g k : ℝ} (hk1 : uu ≤ k) (hk5 : k ≤ 5 * uu) (h1 : 1 ≤ h)
    (hH : |H - h| ≤ uu * h + hh) (hG : |G - g| ≤ k * |g| + hh) (hg : |g| ≤ 1)
    (hT : Rnd T (H * G)) :
    |T * H - h * g * h| ≤ (k + 305 / 100 * uu) * (h * h) ∧ |T * H| ≤ 11 / 10 * (h * h) := by
  have hu := uu_eq
  have hu0 : 0 < uu := by rw [hu]; norm_num
  have h0 := hh_pos
  have h2 : hh ≤ uu / 1000 * h := by
    refine (hh_le.trans (?_ : _ ≤ uu / 1000 * 1)).trans (mul_le_mul_of_nonneg_left h1
      (by linarith only [hu0]))
    rw [hu]; norm_num
  have hh' : 0 ≤ h := by linarith only [h1]
  have hk0 : 0 ≤ k := hu0.le.trans hk1
  have hH' : |H - h| ≤ 1001 / 1000 * uu * h := by
    rw [hu] at hH h2 ⊢; linarith only [hH, h2]
  have hG' : |G - g| ≤ k + uu / 1000 := by
    have h3 := mul_le_mul_of_nonneg_left hg hk0
    have h4 : hh ≤ uu / 1000 := hh_le.trans (by rw [hu]; norm_num)
    linarith only [hG, h3, h4]
  have hGa : |G| ≤ 1001 / 1000 := by
    have := abs_sub_abs_le_abs_sub G g
    rw [hu] at hk5 hG'; linarith only [this, hG', hg, hk5]
  -- `H·G`
  have a1 : |H * G - h * g| ≤ (k + 101 / 100 * uu) * h := by
    rw [show H * G - h * g = (H - h) * G + h * (G - g) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hh']
    have b1 := mul_le_mul hH' hGa (abs_nonneg _) (by positivity)
    have b2 := mul_le_mul_of_nonneg_left hG' hh'
    rw [hu] at b1 b2 ⊢
    linarith only [b1, b2, hh']
  have a2 : |h * g| ≤ h := by
    rw [abs_mul, abs_of_nonneg hh']; exact mul_le_of_le_one_right hh' hg
  have a3 := hT.err a1
  have a5 := mul_le_mul_of_nonneg_right hk5 hh'
  have a4 : |T - h * g| ≤ (k + 203 / 100 * uu) * h := by
    rw [hu] at a3 h2 a5 ⊢
    linarith only [a2, a3, h2, a5, hh']
  have hHa : |H| ≤ 1001 / 1000 * h := by
    have := abs_sub_abs_le_abs_sub H h
    rw [abs_of_nonneg hh'] at this
    rw [hu] at hH'; linarith only [this, hH', hh']
  have hX : 0 ≤ h * h := mul_nonneg hh' hh'
  have a6 := mul_le_mul_of_nonneg_right hk5 hX
  have a7 : |T * H - h * g * h| ≤ (k + 305 / 100 * uu) * (h * h) := by
    rw [show T * H - h * g * h = (T - h * g) * H + h * g * (H - h) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (h * g)]
    -- `|H| ≤ (1 + 1.001u)·h`
    have hHb : |H| ≤ (1 + 1001 / 1000 * uu) * h := by
      have := abs_sub_abs_le_abs_sub H h
      rw [abs_of_nonneg hh'] at this
      linarith only [this, hH']
    have b1 := mul_le_mul a4 hHb (abs_nonneg _) (mul_nonneg (by linarith only [hk0, hu0]) hh')
    have b2 := mul_le_mul a2 hH' (abs_nonneg _) hh'
    have e1 : (k + 203 / 100 * uu) * h * ((1 + 1001 / 1000 * uu) * h) =
      (1 + 1001 / 1000 * uu) * (k * (h * h)) + 203 / 100 * uu * (1 + 1001 / 1000 * uu) * (h * h) := by
      ring
    rw [e1] at b1
    rw [add_mul]
    generalize k * (h * h) = Y at *
    rw [show h * (1001 / 1000 * uu * h) = 1001 / 1000 * uu * (h * h) by ring] at b2
    generalize h * h = X at *
    rw [hu] at b1 b2 a6 ⊢
    linarith only [b1, b2, a6, hX]
  refine ⟨a7, ?_⟩
  have h3 := abs_sub_abs_le_abs_sub (T * H) (h * g * h)
  have h4 : |h * g * h| ≤ h * h := by
    rw [abs_mul, abs_of_nonneg hh']; exact mul_le_mul_of_nonneg_right a2 hh'
  rw [add_mul] at a7
  rw [hu] at a7 a6
  linarith only [h3, h4, a7, a6, hX]

/-- **A part where `B^x` is large.** `h = B^(x/2)`, `g` the cosine or the sine. -/
theorem big_part {H G : Binary64} {h g r N κ e : ℝ} (hκ : 1 ≤ κ) (hκ5 : κ ≤ 5)
    (hH : (Fin64 H ∧ |val H - h| ≤ uu * h + hh) ∨ (H = F64.inf64 ∧ 2 ^ 1023 ≤ h))
    (h1 : 2 ^ 400 ≤ h) (fG : Fin64 G) (hG : |val G - g| ≤ κ * uu * |g| + hh) (hg : |g| ≤ 1)
    (hG0 : val G ≠ 0) (hs : val G < 0 ↔ g < 0) (hN : h * h ≤ N + 1) (hr : |r - h * h * g| ≤ 1)
    (he : κ + 45 / 10 ≤ e) : Within64 (H * G * H) r (e * F64.ulp N) := by
  have hu := uu_eq
  have hu0 : 0 < uu := by rw [hu]; norm_num
  have h11 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ (by norm_num)) h1
  have hX : 0 ≤ h * h := mul_self_nonneg h
  rcases hH with ⟨fH, hH⟩ | ⟨rfl, hH⟩
  swap
  · rw [(inf_mul fG hG0).1, infOf_mul_inf]
    exact within_inf hs hX hr (huge ((pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hH) hN
      (by linarith only [hκ, he]))
  have hH0 : 0 < val H := by
    have h2 := (abs_le.1 hH).1
    have h3 := hh_le
    norm_num at h3
    rw [hu] at h2; linarith only [h2, h3, h11]
  rcases mul_ovf' fH fG with ⟨fT, vT⟩ | ⟨vT, hT⟩
  swap
  · rw [vT, infOf_mul fH hH0]
    refine within_inf (g := g) (X := h * h) ?_ hX hr (huge ?_ hN (by linarith only [hκ, he]))
    · rw [← hs]
      exact ⟨fun h' => by by_contra h''; exact absurd h' (not_lt.2 (mul_nonneg hH0.le (not_lt.1 h''))),
        fun h' => mul_neg_of_pos_of_neg hH0 h'⟩
    · have h2 : |val G| ≤ 2 := by
        have h3 := abs_sub_abs_le_abs_sub (val G) g
        have h4 : κ * uu * |g| ≤ 5 * uu * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hκ5 hu0.le) hg
          (abs_nonneg _) (by linarith only [hu0])
        have h5 := hh_le
        norm_num at h5
        rw [hu] at h4 hG; linarith only [h3, h4, h5, hG, hg]
      rw [abs_mul, abs_of_pos hH0] at hT
      have h3 := mul_le_mul_of_nonneg_left h2 hH0.le
      have h4 := (abs_le.1 hH).2
      have h5 := hh_le
      norm_num at h5
      have h6 := max_le.2
      rw [show 1023 = 1010 + 13 by norm_num, pow_add] at h6
      have h7 : (1 : ℝ) ≤ 2 ^ 1010 := one_le_pow₀ (by norm_num)
      generalize (2 : ℝ) ^ 1010 = m at h6 h7 ⊢
      norm_num at h6
      rw [hu] at h4
      linarith only [hT, h3, h4, h5, h6, h7]
  have hk1 : uu ≤ κ * uu := by have := mul_le_mul_of_nonneg_right hκ hu0.le; linarith only [this]
  have hk5 : κ * uu ≤ 5 * uu := mul_le_mul_of_nonneg_right hκ5 hu0.le
  obtain ⟨e1, e2⟩ := big_err hk1 hk5 h11 hH hG hg (vT ▸ rnd_roundAt _ : Rnd (val (H * G)) _)
  have hN' : (κ + 42 / 10) * uu * (h * h) + 3 ≤ e * F64.ulp N := by
    have h2 := F64.ulp_ge N
    rw [show (2 : ℝ) ^ (-53 : ℤ) = uu by unfold uu; norm_num] at h2
    have h3 : (2 : ℝ) ^ 400 * 2 ^ 400 ≤ h * h := mul_le_mul h1 h1 (by positivity) (by linarith only [h11])
    have h4 := mul_le_mul_of_nonneg_left hN hu0.le
    have h5 := mul_le_mul_of_nonneg_left (le_abs_self N) hu0.le
    have h6 : uu * (h * h) - uu ≤ F64.ulp N := by linarith only [h2, h4, h5]
    have h7 := mul_le_mul_of_nonneg_left h6 (by linarith only [hκ] : 0 ≤ κ + 45 / 10)
    have h8 := mul_le_mul_of_nonneg_right he (ulp64_nonneg N)
    have h9 : κ * uu ≤ 1 := by rw [hu] at hk5 ⊢; linarith only [hk5]
    have h10 : 100 ≤ uu * (h * h) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hu0.le)
      rw [hu, ← pow_add]
      have : (2 : ℝ) ^ 100 ≤ 2 ^ (400 + 400) := pow_le_pow_right₀ (by norm_num) (by norm_num)
      generalize (2 : ℝ) ^ (400 + 400) = m at this ⊢
      norm_num at this ⊢
      linarith only [this]
    have h12 : 45 / 10 * uu ≤ 1 / 2 := by rw [hu]; norm_num
    rw [mul_assoc]
    rw [mul_sub] at h7
    have e5 : (κ + 45 / 10) * uu = κ * uu + 45 / 10 * uu := by ring
    rw [e5] at h7
    generalize κ * uu = K at h9 h7
    generalize 45 / 10 * uu = K' at h12 h7
    generalize uu * (h * h) = Z at *
    linarith only [h7, h8, h9, h10, h12]
  rw [show h * g * h = h * h * g by ring] at e1
  have e3 := mul_le_mul_of_nonneg_left e2 hu0.le
  have h0 := hh_le
  norm_num at h0
  have h2 := abs_sub_le (val (H * G) * val H) (h * h * g) r
  rw [abs_sub_comm (h * h * g)] at h2
  have e4 : 0 ≤ uu * (h * h) := mul_nonneg hu0.le hX
  rcases mul_ovf' fT fH with ⟨fR, vR⟩ | ⟨vR, hR⟩
  · refine .inl ⟨fR, le_trans ?_ hN'⟩
    have h3 : Rnd (val (H * G * H)) _ := vR ▸ rnd_roundAt _
    unfold Rnd at h3
    rw [hu] at h3 e1 e3 e4 ⊢
    have h4 := abs_sub_le (val (H * G * H)) (val (H * G) * val H) r
    linarith only [h3, h4, h2, e1, e3, e4, hr, h0]
  · rw [vR]
    have h5 : |val (H * G) * val H - r| + 1 ≤ e * F64.ulp N := by
      refine le_trans ?_ hN'
      rw [hu] at e1 e4 ⊢
      linarith only [h2, e1, e4, hr]
    obtain ⟨h6, h7⟩ := abs_le.1 (le_refl |val (H * G) * val H - r|)
    rcases lt_or_ge (val (H * G) * val H) 0 with h | h
    · rw [abs_of_neg h] at hR
      exact .inr (.inr ⟨infOf64_neg h, by linarith only [hR, h5, h6]⟩)
    · rw [abs_of_nonneg h] at hR
      refine .inr (.inl ⟨?_, by linarith only [hR, h5, h7]⟩)
      unfold F64.infOf64; rw [ite_eq_right (not_lt.2 h)]; rfl

end Mathri.Complex.Expm1
