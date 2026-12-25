/-
From binary64 to binary32 with errors in ulps of the modulus: each part of a binary64 result within
`e` binary64 ulp of `‖v‖`, rounded to binary32, is within `1/2 + e·2^-28` binary32 ulp of `‖v‖`
(`nclose32_rnd`).

The rounding may cross out of the binade of `‖v‖`, where half an ulp is more. The end of the binade is a
binary32, though, so the rounding is no farther than it, and the value was at most `e` binary64 ulp
beyond it.
-/
module

public import Mathri.Complex.Norm
import Mathri.Complex.Err
import Mathri.Complex.Sinh.Special
import Mathri.F32.EFT
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val rndF)

/-- A binary64 ulp is at most `2^-29` of the binary32 one. -/
theorem ulp64_le_ulp32 (v : ℝ) : F64.ulp v ≤ 2 ^ (-29 : ℤ) * F32.ulp v := by
  obtain ⟨c, hc, h1, h2, -⟩ := F32.ulp_spec v
  rw [h1, ← zpow_add₀ (by norm_num)]
  by_cases hv : v = 0
  · have h3 : F64.ulp v ≤ 2 ^ (-1074 : ℤ) := by
      have h4 := F64.halfUlp_le v
      rw [hv, abs_zero, mul_zero, zero_add] at h4
      have h5 : Model.halfUlpAt F64.fmt 0 = F64.ulp 0 / 2 := by
        unfold Model.halfUlpAt F64.ulp; ring
      have h6 : F64.η = 2 ^ (-1074 : ℤ) / 2 := by
        unfold F64.η
        rw [show (-1075 : ℤ) = -1074 - 1 by norm_num, zpow_sub_one₀ (by norm_num), div_eq_mul_inv]
      rw [h5, h6] at h4
      rw [hv]; linarith only [h4]
    exact h3.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  · refine (F64.ulp_le_of_lt hv (E := c + 24) (by omega) h2).trans (le_of_eq ?_)
    congr 1; ring

/-- Rounding `z` errs by at most half an ulp of `N ≥ 0`, or by what `z` exceeds `N`. -/
private theorem round_mod {z N : ℝ} (hN : 0 ≤ N) :
    |Model.roundAt F32.fmt z - z| ≤ F32.ulp N / 2 ∨
      |Model.roundAt F32.fmt z - z| ≤ |z| - N := by
  obtain ⟨c, hc, h1, h2, -⟩ := F32.ulp_spec N
  rw [abs_of_nonneg hN] at h2
  have hg : (0 : ℝ) < 2 ^ c := by positivity
  have e24 : (2 : ℝ) ^ (c + 24) = ((2 ^ 24 : ℤ) : ℝ) * 2 ^ c := by
    rw [zpow_add₀ (by norm_num), mul_comm]; norm_num
  rcases le_or_gt |z| (2 ^ (c + 24)) with hz | hz
  · left
    have h3 := abs_sub_round (z / 2 ^ c)
    have hn : |round (z / 2 ^ c)| ≤ 2 ^ 24 := by
      have h4 : |z / 2 ^ c| ≤ ((2 ^ 24 : ℤ) : ℝ) := by
        rw [abs_div, abs_of_pos hg, div_le_iff₀ hg, ← e24]; exact hz
      have h5 := abs_sub_abs_le_abs_sub ((round (z / 2 ^ c) : ℤ) : ℝ) (z / 2 ^ c)
      rw [abs_sub_comm] at h5
      have h6 : |((round (z / 2 ^ c) : ℤ) : ℝ)| < ((2 ^ 24 + 1 : ℤ) : ℝ) := by
        push_cast at h4 ⊢; linarith only [h3, h4, h5]
      have h7 : |round (z / 2 ^ c)| < 2 ^ 24 + 1 := by exact_mod_cast h6
      omega
    refine (F32.round_nearest (F32.onGrid_of_int_le _ c hn hc) z).trans ?_
    have e : ((round (z / 2 ^ c) : ℤ) : ℝ) * 2 ^ c - z = -(z / 2 ^ c - round (z / 2 ^ c)) * 2 ^ c := by
      field_simp; ring
    rw [e, abs_mul, abs_neg, abs_of_pos hg, h1]
    have := mul_le_mul_of_nonneg_right h3 hg.le
    linarith only [this]
  · right
    have hG : F32.OnGrid (2 ^ (c + 24)) := by
      rw [e24]; exact F32.onGrid_of_int_le _ c (by norm_num) hc
    have hp : (0 : ℝ) < 2 ^ (c + 24) := by positivity
    rcases le_total 0 z with h0 | h0
    · rw [abs_of_nonneg h0] at hz ⊢
      refine (F32.round_nearest hG z).trans ?_
      rw [abs_of_neg (by linarith only [hz])]; linarith only [h2]
    · rw [abs_of_nonpos h0] at hz ⊢
      refine (F32.round_nearest (F32.onGrid_neg hG) z).trans ?_
      rw [abs_of_pos (by linarith only [hz])]; linarith only [h2]

private theorem max_facts : max32 + 2 ^ 103 = 340282356779733661637539395458142568448 ∧
    max32 < F64.max64 := by
  refine ⟨by unfold max32; norm_num, ?_⟩
  rw [F64.max64_def]
  have h1 : (2 : ℝ) ^ 1024 = 2 ^ 971 * 2 ^ 53 := by rw [← pow_add]
  have h2 : (2 : ℝ) ^ 128 ≤ 2 ^ 971 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h3 : max32 < 2 ^ 128 := by unfold max32; norm_num
  rw [h1]
  generalize (2 : ℝ) ^ 971 = m at h2 ⊢
  have h4 : (0 : ℝ) < 2 ^ 128 := by positivity
  norm_num at h2 h3 h4 ⊢
  linarith only [h2, h3, h4]

/-- One part: `N` is the modulus, `e` the error in binary64 ulps of it. -/
theorem within32_rnd {w : Binary64} {r N e : ℝ} (hr : |r| ≤ N) (he : 0 ≤ e)
    (h : Within64 w r (e * F64.ulp N)) :
    Within32 (rndF w) r ((1 / 2 + e * 2 ^ (-28 : ℤ)) * F32.ulp N) := by
  have hN := (abs_nonneg r).trans hr
  have hU : 0 < F32.ulp N := by
    obtain ⟨c, -, h1, -⟩ := F32.ulp_spec N
    rw [h1]; positivity
  have h1 := mul_le_mul_of_nonneg_left (ulp64_le_ulp32 N) he
  have e1 : (1 / 2 + e * 2 ^ (-28 : ℤ)) * F32.ulp N =
      F32.ulp N / 2 + 2 * (e * (2 ^ (-29 : ℤ) * F32.ulp N)) := by
    rw [show (-28 : ℤ) = -29 + 1 by norm_num, zpow_add₀ (by norm_num), zpow_one]; ring
  rw [e1]
  have h2 : 0 ≤ e * F64.ulp N := mul_nonneg he (ulp64_nonneg N)
  obtain ⟨m1, m2⟩ := max_facts
  have hround := round_mod (z := val w) hN
  generalize F32.ulp N = U at hU h1 hround ⊢
  generalize e * F64.ulp N = d at h h1 h2
  generalize e * (2 ^ (-29 : ℤ) * U) = D at h1 ⊢
  rcases h with ⟨hw, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have hle := (abs_le.1 h)
    by_cases hb : |val w| < 340282356779733661637539395458142568448
    · obtain ⟨f1, f2⟩ := rnd_fin hw hb
      refine .inl ⟨f1, ?_⟩
      rw [f2]
      have h3 := abs_sub_le (Model.roundAt F32.fmt (val w)) (val w) r
      rcases hround with h4 | h4
      · linarith only [h3, h4, h, h1, h2]
      · have h5 := abs_sub_abs_le_abs_sub (val w) r
        linarith only [h3, h4, h5, h, h1, h2, hr, hU]
    · have hp : (0 : ℝ) < 2 ^ 103 := by positivity
      rcases le_total 0 (val w) with h0 | h0
      · rw [abs_of_nonneg h0, ← m1, not_lt] at hb
        refine .inr (.inl ⟨F64.rnd_inf hw (by rw [← m1]; exact hb), ?_⟩)
        linarith only [hb, hle.2, h1, h2, hU, hp]
      · rw [abs_of_nonpos h0, ← m1, not_lt] at hb
        refine .inr (.inr ⟨rnd_ninf hw (by rw [← m1]; linarith only [hb]), ?_⟩)
        linarith only [hb, hle.1, h1, h2, hU, hp]
  · exact .inr (.inl ⟨by decide, by linarith only [h, m2, h1, h2, hU]⟩)
  · exact .inr (.inr ⟨by decide, by linarith only [h, m2, h1, h2, hU]⟩)

/-- **From binary64 to binary32**, for every `v`: overflow and infinities are included. The
constant is below 1 for `e < 2^27`. -/
theorem nclose32_rnd {w : Binary64 × Binary64} {v : ℂ} {e : ℝ} (h : NClose64 w v e) (he : 0 ≤ e) :
    NClose32 (rndF w.1, rndF w.2) v (1 / 2 + e * 2 ^ (-28 : ℤ)) :=
  ⟨within32_rnd (Complex.abs_re_le_norm v) he h.1, within32_rnd (Complex.abs_im_le_norm v) he h.2⟩

end Mathri.Complex
