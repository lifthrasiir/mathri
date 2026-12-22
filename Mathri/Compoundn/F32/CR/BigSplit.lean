/-
The exact step of `compoundnf(x, -2)` for `x ≥ 2^53` (`Mathri.Compoundn.cmBig`): with `T = K·2^Y`
(`2^47 ≤ K < 2^49`), `X = m·2^e` (24-bit `m`) and `T·X` within `2^-23` of `1 = 2^t·2^(Y+e)`,
splitting `T = Th + Tl` (`Th` its high 26 bits) makes `(1 - Th·X) - Tl·X` exactly `1 - T·X`:
`Th·X` and `Tl·X` are exact, the first difference is Sterbenz's, and the second a multiple of
`2^(Y+e)` below `2^53` of them (`cm_splitS`).
-/
module

public import Mathri.F64.Split
import Mathri.F64.Exact
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **`(1 - Th·X) - Tl·X = 1 - T·X`**, exactly. -/
theorem cm_splitS {T X : Binary64} (fT : Fin64 T) (fX : Fin64 X) {K m : ℕ} {Y e : ℤ} {t : ℕ}
    (hK1 : (2 ^ 47 : ℝ) ≤ K) (hK2 : (K : ℝ) < 2 ^ 49) (hm2 : m < 2 ^ 24)
    (vT : val T = K * 2 ^ Y) (hY : -180 ≤ Y) (vX : val X = m * 2 ^ e) (he : 0 ≤ e)
    (hYe : -74 ≤ Y + e) (hx0 : 0 < val X) (hTle : val T ≤ 2)
    (hTx1 : 1 - 1 / 2 ^ 23 ≤ val T * val X) (hTx2 : val T * val X ≤ 1 + 1 / 2 ^ 23)
    (h1U : (1 : ℝ) = 2 ^ t * 2 ^ (Y + e)) :
    Fin64 (d64 wOne64 - NoFma.hi T 27 * X - (T - NoFma.hi T 27) * X) ∧
      val (d64 wOne64 - NoFma.hi T 27 * X - (T - NoFma.hi T 27) * X) = 1 - val T * val X := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  set W := (2 : ℝ) ^ Y with hWd
  have hW : 0 < W := zpow_pos (by norm_num) _
  have hW179 : (2 : ℝ) ^ (-180 : ℤ) ≤ W := zpow_le_zpow_right₀ (by norm_num) hY
  have hTW : (0 : ℝ) < K * W := mul_pos (by linarith only [hK1]) hW
  have hTpos : 2 ^ 47 * W ≤ K * W := mul_le_mul_of_nonneg_right hK1 hW.le
  have hT2 : (K : ℝ) * W ≤ 2 := by rw [← vT]; exact hTle
  -- `Th`, `Tl`
  have hTn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val T| := by
    rw [vT, abs_of_pos hTW]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ 47 * 2 ^ (-180 : ℤ) := by norm_num
    nlinarith only [this, hTpos, hW179]
  obtain ⟨fTh, ⟨M, e', hMv, hM, he'⟩, hgl, hdl, hle⟩ :=
    NoFma.hi_spec fT (Or.inr hTn) 27 ⟨by norm_num, by norm_num⟩
  set Th := NoFma.hi T 27 with hThd
  rw [show ((27 : ℕ) : ℤ) - 52 = -25 by norm_num, vT, abs_of_pos hTW,
    show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at hdl
  have hTh1 : (K : ℝ) * W * (1 - 1 / 2 ^ 25) ≤ val Th := by
    have := (abs_le.1 hdl).2; linarith only [this]
  have hTh2 : val Th ≤ K * W := by
    rw [vT, abs_of_pos hTW] at hle; exact (abs_le.1 hle).2
  -- `Th = Mh·W`
  have hTh0 : 2 ^ 46 * W ≤ val Th := by nlinarith only [hTh1, hTpos, hW]
  have hM0 : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) * 2 ^ e' := by rw [← hMv]; nlinarith only [hTh0, hW]
    have h2 : (0 : ℝ) < (M : ℝ) := pos_of_mul_pos_left this (zpow_pos (by norm_num) _).le
    exact_mod_cast h2
  have hMr : (M : ℝ) < 2 ^ 26 := by
    have : M < 2 ^ 26 := by rw [abs_of_pos hM0] at hM; simpa using hM
    exact_mod_cast this
  have he'2 : Y ≤ e' := by
    by_contra hc
    have h1 : (2 : ℝ) ^ e' ≤ 2 ^ (Y - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (Y - 1) = W / 2 := by
      rw [hWd, zpow_sub₀ (by norm_num)]; norm_num
    have h3 : val Th ≤ 2 ^ 26 * (W / 2) := by
      rw [hMv, ← h2]
      exact mul_le_mul hMr.le h1 (zpow_pos (by norm_num) _).le (by norm_num)
    nlinarith only [h3, hTh0, hW]
  obtain ⟨sh, hsh⟩ : ∃ sh : ℕ, (sh : ℤ) = e' - Y := ⟨(e' - Y).toNat, by omega⟩
  have hThW : val Th = ((M * 2 ^ sh : ℤ) : ℝ) * W := by
    rw [hMv, hWd, show e' = (sh : ℤ) + Y by omega, zpow_add₀ (by norm_num), zpow_natCast]
    push_cast; ring
  set Mh : ℤ := M * 2 ^ sh with hMh
  -- `Th·X`, exact
  have hP1g : OnGrid (val Th * val X) := by
    rw [vX, hMv]
    have e1 : (M : ℝ) * 2 ^ e' * (m * 2 ^ e) = ((M * m : ℤ) : ℝ) * 2 ^ (e' + e) := by
      rw [zpow_add₀ (by norm_num)]; push_cast; ring
    rw [e1]
    refine onGrid_of_int _ _ ?_ (by omega)
    have : M * m < 2 ^ 53 := by
      have h1 : M < 2 ^ 26 := by exact_mod_cast hMr
      have h2 : (m : ℤ) < 2 ^ 24 := by exact_mod_cast hm2
      nlinarith only [h1, h2, hM0]
    rw [abs_of_nonneg (mul_nonneg hM0.le (by positivity))]; exact this
  have hTx1' : 1 - 1 / 2 ^ 23 ≤ (K : ℝ) * W * val X := by rw [← vT]; exact hTx1
  have hTx2' : (K : ℝ) * W * val X ≤ 1 + 1 / 2 ^ 23 := by rw [← vT]; exact hTx2
  have hP1a : val Th * val X ≤ 1 + 1 / 2 ^ 23 := by
    have := mul_le_mul_of_nonneg_right hTh2 hx0.le; linarith only [this, hTx2']
  have hP1b : 1 / 2 ≤ val Th * val X := by
    have := mul_le_mul_of_nonneg_right hTh1 hx0.le; nlinarith only [this, hTx1']
  have fP1 : Fin64 (Th * X) := mul_fin fTh fX (by
    rw [abs_of_pos (by linarith only [hP1b])]
    linarith only [hP1a, show (1 : ℝ) + 1 / 2 ^ 23 ≤ 2 ^ (1023 : ℤ) by norm_num])
  have vP1 : val (Th * X) = val Th * val X := mul_exact fP1 hP1g
  obtain ⟨fS1, vS1⟩ := sub_sterb f1 fP1 (by rw [v1, vP1]; linarith only [hP1b])
    (by rw [v1, vP1]; linarith only [hP1a]) (by rw [v1]; norm_num)
  rw [v1, vP1] at vS1
  -- `Tl = T - Th`, exact
  have hTl1 : |val T - val Th| ≤ (K : ℝ) * W / 2 ^ 25 := by
    rw [vT]; linarith only [hdl]
  have fTl : Fin64 (T - Th) := sub_fin fT fTh (by
    linarith only [hTl1, hT2, show (2 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num,
      show (0 : ℝ) ≤ (K : ℝ) * W / 2 ^ 25 by positivity])
  have vTl : val (T - Th) = val T - val Th := sub_exact fTl hgl
  set Tl := T - Th with hTld
  have hTlW : val Tl = ((((K : ℕ) : ℤ) - Mh : ℤ) : ℝ) * W := by
    rw [vTl, vT, hThW]; push_cast; ring
  have hK1' : |(((K : ℕ) : ℤ) - Mh : ℤ)| < 2 ^ 24 := by
    have h1 : |((((K : ℕ) : ℤ) - Mh : ℤ) : ℝ)| * W ≤ (K : ℝ) * W / 2 ^ 25 := by
      rw [← abs_of_pos hW, ← abs_mul, abs_of_pos hW, ← hTlW, vTl]; exact hTl1
    have h2 : (K : ℝ) * W / 2 ^ 25 < 2 ^ 24 * W := by
      rw [div_lt_iff₀ (by norm_num)]; nlinarith only [hK2, hW]
    have h3 : |((((K : ℕ) : ℤ) - Mh : ℤ) : ℝ)| < 2 ^ 24 :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2) hW.le
    rw [← Int.cast_abs] at h3; exact_mod_cast h3
  -- `Tl·X`, exact
  have hUz : W * 2 ^ e = 2 ^ (Y + e) := by rw [hWd, ← zpow_add₀ (by norm_num)]
  have hP2g : OnGrid (val Tl * val X) := by
    rw [vX, hTlW]
    have e1 : ((((K : ℕ) : ℤ) - Mh : ℤ) : ℝ) * W * (m * 2 ^ e) =
        (((((K : ℕ) : ℤ) - Mh) * m : ℤ) : ℝ) * 2 ^ (Y + e) := by
      rw [← hUz]; push_cast; ring
    rw [e1]
    refine onGrid_of_int _ _ ?_ (by omega)
    rw [abs_mul]
    have h2 : |(m : ℤ)| < 2 ^ 24 := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hm2
    nlinarith only [hK1', h2, abs_nonneg (((K : ℕ) : ℤ) - Mh), abs_nonneg (m : ℤ)]
  have hP2b : |val Tl * val X| ≤ 1 / 2 ^ 20 := by
    rw [abs_mul, abs_of_pos hx0, vTl]
    have := mul_le_mul_of_nonneg_right hTl1 hx0.le
    have h2 : (K : ℝ) * W / 2 ^ 25 * val X = (K : ℝ) * W * val X / 2 ^ 25 := by ring
    rw [h2] at this; linarith only [this, hTx2']
  have fP2 : Fin64 (Tl * X) := mul_fin fTl fX (by
    linarith only [hP2b, show (1 : ℝ) / 2 ^ 20 ≤ 2 ^ (1023 : ℤ) by norm_num])
  have vP2 : val (Tl * X) = val Tl * val X := mul_exact fP2 hP2g
  -- `S = 1 - T·X`, exact
  have hSv : 1 - val Th * val X - val Tl * val X = 1 - val T * val X := by rw [vTl]; ring
  have hSU : 1 - val T * val X = (((2 ^ t : ℕ) : ℤ) - ((K * m : ℕ) : ℤ) : ℤ) * 2 ^ (Y + e) := by
    have h := h1U
    rw [← hUz] at h ⊢
    rw [vT, vX]; push_cast; linear_combination h
  have hS1 : |1 - val T * val X| ≤ 1 / 2 ^ 23 := by
    rw [abs_le]; constructor <;> linarith only [hTx1, hTx2]
  have hSg : OnGrid (val (d64 wOne64 - Th * X) - val (Tl * X)) := by
    rw [vS1, vP2, hSv, hSU]
    refine onGrid_of_int _ _ ?_ (by omega)
    have hU : (1 : ℝ) / 2 ^ 74 ≤ 2 ^ (Y + e) := by
      have : (2 : ℝ) ^ (-74 : ℤ) ≤ 2 ^ (Y + e) := zpow_le_zpow_right₀ (by norm_num) hYe
      rwa [show (2 : ℝ) ^ (-74 : ℤ) = 1 / 2 ^ 74 by norm_num] at this
    have h1 : |((((2 ^ t : ℕ) : ℤ) - ((K * m : ℕ) : ℤ) : ℤ) : ℝ)| * (1 / 2 ^ 74) ≤
        1 / 2 ^ 23 := by
      calc _ ≤ |((((2 ^ t : ℕ) : ℤ) - ((K * m : ℕ) : ℤ) : ℤ) : ℝ)| * 2 ^ (Y + e) :=
            mul_le_mul_of_nonneg_left hU (abs_nonneg _)
        _ = |1 - val T * val X| := by
          rw [hSU, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (Y + e))]
        _ ≤ _ := hS1
    have h2 : |((((2 ^ t : ℕ) : ℤ) - ((K * m : ℕ) : ℤ) : ℤ) : ℝ)| < 2 ^ 53 := by
      nlinarith only [h1]
    rw [← Int.cast_abs] at h2; exact_mod_cast h2
  have fS : Fin64 (d64 wOne64 - Th * X - Tl * X) := sub_fin fS1 fP2 (by
    rw [vS1, vP2, hSv]; linarith only [hS1, show (1 : ℝ) / 2 ^ 23 ≤ 2 ^ (1023 : ℤ) by norm_num])
  exact ⟨fS, by rw [sub_exact fS hSg, vS1, vP2, hSv]⟩

end Mathri.Compoundn
