/-
Ziv's rounding test of the binary64 `log10p1_cr` on a double-double `rh + tl ≈ F`: with
`e = rh·2^-62` (exact), the ends `lb = RN(rh + RN(tl - e))` and `ub = RN(rh + RN(tl + e))`. When
`rh + tl` is within `80·2^-69·|F|` of `F` and `|tl| ≤ 2^-11·|F|` (`Mathri.Log10p1.mainT_spec`,
`smallT_spec`), `e` covers the error and the roundings of `tl ∓ e`, so equal ends are `RN(F)`
(`l1pZiv`, by `Mathri.Sinh.ziv_e` for `rh > 0` and `Mathri.Log1p.ziv_e_neg` for `rh < 0`).
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.Sinh.F64.CR.Ziv
import Mathri.Log1p.F64.CR.ZivNeg

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `2^-62`. -/
def wZ62 : Nat := 0x3c10000000000000

set_option maxRecDepth 10000 in
theorem wZ62_spec : Fin64 (d64 wZ62) ∧ val (d64 wZ62) = 1 / 2 ^ 62 := by
  have := of_decodes (w := wZ62) (q := 1 / 2 ^ 62) (by decide +kernel)
  exact ⟨this.1, by rw [show d64 wZ62 = ExecFloat.Binary.ofNatBits wZ62 from rfl, this.2]; norm_num⟩

/-- The ends of Ziv's test on `rh + tl`. -/
def zivEnds (rh tl : Binary64) : Binary64 × Binary64 :=
  (rh + (tl - rh * d64 wZ62), rh + (tl + rh * d64 wZ62))

/-- `e = rh·2^-62` is exact. -/
private theorem e62_exact {rh : Binary64} (fh : Fin64 rh) (h0 : 1 / 2 ^ 60 ≤ |val rh|)
    (h1 : |val rh| ≤ 1000) :
    Fin64 (rh * d64 wZ62) ∧ val (rh * d64 wZ62) = val rh * (1 / 2 ^ 62) := by
  obtain ⟨fE, vE⟩ := wZ62_spec
  obtain ⟨f, v⟩ := mul_ok fh fE (by
    rw [vE, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 62)]
    nlinarith only [h1])
  refine ⟨f, ?_⟩
  have k0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 60 := by
    rw [show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by norm_num]
    exact one_div_le_one_div_of_le (by positivity) (by norm_num)
  have k1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 60 * 2 ^ (-62 : ℤ) := by
    rw [show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by norm_num,
      show (1 : ℝ) / 2 ^ 60 * 2 ^ (-62 : ℤ) = 1 / 2 ^ 122 by norm_num]
    exact one_div_le_one_div_of_le (by positivity) (by norm_num)
  rw [v, vE, show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by norm_num,
    roundAt_mul_two_zpow (-62) (k0.trans h0) (by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-62 : ℤ))]
      exact k1.trans (mul_le_mul_of_nonneg_right h0 (by positivity))),
    roundAt_of_onGrid (onGrid_val fh)]

set_option maxHeartbeats 1000000 in
/-- **Ziv's test**: when the two ends are the same binary64, `lb = RN(F)`. -/
theorem l1pZiv {rh tl : Binary64} {F : ℝ} (fh : Fin64 rh) (fl : Fin64 tl)
    (hk : |val rh + val tl - F| ≤ 80 / 2 ^ 69 * |F|) (hl : |val tl| ≤ |F| / 2 ^ 11)
    (hF0 : 1 / 2 ^ 56 ≤ |F|) (hF1 : |F| ≤ 400)
    (heq : val (zivEnds rh tl).1 = val (zivEnds rh tl).2) :
    Fin64 (zivEnds rh tl).1 ∧ val (zivEnds rh tl).1 = Model.roundAt fmt F := by
  unfold zivEnds at heq ⊢
  -- `|rh|` against `|F|`
  have a1 := abs_sub_abs_le_abs_sub (val rh) F
  have a2 := abs_sub_abs_le_abs_sub F (val rh)
  have a3 : |val rh - F| ≤ |val tl| + 80 / 2 ^ 69 * |F| := by
    have := abs_add_le (val rh + val tl - F) (-val tl)
    rw [show val rh + val tl - F + -val tl = val rh - F by ring, abs_neg] at this
    linarith only [this, hk]
  have a4 : |F - val rh| = |val rh - F| := abs_sub_comm _ _
  have hlo : |F| * (1 - 1 / 2 ^ 10) ≤ |val rh| := by linarith only [a2, a3, a4, hl, abs_nonneg F]
  have hhi : |val rh| ≤ 401 := by linarith only [a1, a3, hl, hF1]
  obtain ⟨fe, ve⟩ := e62_exact fh (by linarith only [hlo, hF0]) (by linarith only [hhi])
  have hδ : |val rh + val tl - F| ≤ 80 / 2 ^ 69 * |F| := hk
  rcases lt_or_gt_of_ne (show val rh ≠ 0 by
    intro h; rw [h, abs_zero] at hlo; linarith only [hlo, hF0]) with hn | hp
  · rw [abs_of_neg hn] at hlo hhi
    refine Mathri.Log1p.ziv_e_neg fh fl fe hδ (by rw [ve]; nlinarith only [hn])
      (by rw [ve]; linarith only [hhi]) (by linarith only [hl, hF1]) (by
        rw [abs_of_neg hn]; linarith only [hhi]) ?_ heq
    rw [ve]
    have : (|val tl| - val rh * (1 / 2 ^ 62)) / 2 ^ 53 ≤ |F| / 2 ^ 64 + -val rh / 2 ^ 115 := by
      have : (|val tl| - val rh * (1 / 2 ^ 62)) / 2 ^ 53 = |val tl| / 2 ^ 53 + (-val rh) / 2 ^ 115 := by
        ring
      rw [this]; linarith only [hl]
    have k : 1 / 2 ^ 200 ≤ |F| / 2 ^ 140 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hF0]
    linarith only [this, k, hlo, hF0]
  · rw [abs_of_pos hp] at hlo hhi
    refine Mathri.Sinh.ziv_e fh fl fe hδ (by rw [ve]; positivity) (by rw [ve]; linarith only [hhi])
      (by linarith only [hl, hF1]) (by rw [abs_of_pos hp]; linarith only [hhi]) ?_ heq
    rw [ve]
    have : (|val tl| + val rh * (1 / 2 ^ 62)) / 2 ^ 53 ≤ |F| / 2 ^ 64 + val rh / 2 ^ 115 := by
      have : (|val tl| + val rh * (1 / 2 ^ 62)) / 2 ^ 53 = |val tl| / 2 ^ 53 + val rh / 2 ^ 115 := by
        ring
      rw [this]; linarith only [hl]
    have k : 1 / 2 ^ 200 ≤ |F| / 2 ^ 140 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hF0]
    linarith only [this, k, hlo, hF0]

end Mathri.Log10p1
