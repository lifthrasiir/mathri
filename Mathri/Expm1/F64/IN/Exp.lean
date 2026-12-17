/-
The exp path of the binary64 `expm1_in`: past the test, the step toward zero on the pair `(s, l)`
of `Y` truncates `Y` strictly (`Mathri.Expm1.emStep_trunc`, with `|l| ≤ Y/8` from
`|l|·2^-53 ≤ w ≤ Y/2^56`), and the scaling by the word of `2^ie` and the sign of `x` keep it a strict
truncation of `e^x - 1 = ±Y·2^ie` (`truncOK_scaleZ`, `truncOK_neg`; `emExpStep_trunc`).
-/
module

public import Mathri.Expm1.F64.ExpPath
public import Mathri.F64.EndsZ
import Mathri.Expm1.F64.IN.Near
import Mathri.Sinh.F64.IN.FastCosh
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 10000 in
private theorem w128_spec : Fin64 (ExecFloat.Binary.ofNatBits 0x3f80000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x3f80000000000000 : Binary64) = 1 / 128 := by
  have := of_decodes (w := 0x3f80000000000000) (q := 1 / 128) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option maxRecDepth 10000 in
/-- **The exp path's step**: past the test, the scaled step truncates `e^x - 1` strictly. -/
theorem emExpStep_trunc {x : Binary64} {p : Binary64 × Binary64 × Binary64 × BitVec 64}
    (hok : ExpOK x p)
    (ht : ExecFloat.Binary.toNatBits p.2.2.1 % 2 ^ 63 <
      ExecFloat.Binary.toNatBits (p.1 - (p.1 + p.2.1) + p.2.1) % 2 ^ 63) :
    TruncOK (emFin x p.2.2.2 (stepZ (p.1 + p.2.1)
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (p.1 - (p.1 + p.2.1) + p.2.1)))))
      (Real.exp (val x) - 1) := by
  obtain ⟨ie, Y, hK, hie, ⟨δ, fs, fl, fw, hd, hW, hw0, -, hl, hs⟩, hwY, hY, hYb, hE⟩ := hok
  have hY0 : 0 < Y := lt_of_lt_of_le (by norm_num) hY
  have hYa : |Y| = Y := abs_of_pos hY0
  have hWa : |val p.2.2.1| = val p.2.2.1 := abs_of_nonneg hw0
  have hl0 := abs_nonneg (val p.2.1)
  have hd0 : 0 ≤ δ := le_trans (abs_nonneg _) hd
  have hδ : δ ≤ val p.2.2.1 := by
    have : 0 ≤ (|val p.2.1| + val p.2.2.1) / 2 ^ 53 := by positivity
    linarith only [hW, this]
  have hlw : |val p.2.1| / 2 ^ 53 ≤ val p.2.2.1 := by
    have : 0 ≤ val p.2.2.1 / 2 ^ 53 := by positivity
    have e : (|val p.2.1| + val p.2.2.1) / 2 ^ 53 = |val p.2.1| / 2 ^ 53 + val p.2.2.1 / 2 ^ 53 := by ring
    linarith only [hW, this, hd0, e]
  have hYup : Y ≤ 2 ^ 61 := by
    have a := abs_le.1 hd
    have r1 := le_abs_self (val p.1)
    have r2 := le_abs_self (val p.2.1)
    have : δ ≤ Y / 2 ^ 56 := hδ.trans hwY
    linarith only [a.1, r1, r2, hs, hl, this]
  have t0 := emStep_trunc fs fl fw (s := Y) (B := δ) (by rw [hYa]; linarith only [hδ, hwY])
    (by rw [hWa]; exact hW) hd (by rw [hYa]; linarith only [hlw, hwY])
    (by rw [hYa]; linarith only [hY]) (by rw [hYa]; linarith only [hYup]) ht
  set c := stepZ (p.1 + p.2.1) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (p.1 - (p.1 + p.2.1) + p.2.1)))
  -- `c ≥ 1/128`
  obtain ⟨f8, v8⟩ := w128_spec
  have hc8 := Mathri.Sinh.truncOK_abs_ge t0 f8 (by rw [v8, hYa]; norm_num; linarith only [hY])
  have hc0 : 0 < val c := by
    have := t0.2.1
    by_contra hn; rw [not_lt] at hn; nlinarith only [this, hn, hY0]
  rw [v8, abs_of_pos hc0, abs_of_pos (show (0 : ℝ) < 1 / 128 by norm_num)] at hc8
  have hpow : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-7 : ℤ) * 2 ^ ie := by
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hck : (2 : ℝ) ^ (-1022 : ℤ) ≤ val c * 2 ^ ie := by
    refine hpow.trans (mul_le_mul_of_nonneg_right ?_ (two_zpow_pos ie).le)
    rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]; exact hc8
  have hc : (2 : ℝ) ^ (-1022 : ℤ) ≤ val c := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 128 := by
      rw [show (1 : ℝ) / 128 = 2 ^ (-7 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans hc8
  have hz : (0 : ℝ) < 2 ^ (1024 : ℤ) := by positivity
  have hv : Y * 2 ^ ie < 2 ^ (1024 : ℤ) := by nlinarith only [hYb, hz]
  have hv1 : Y < 2 ^ (1024 : ℤ) := by
    have : Y ≤ 2 ^ (62 : ℤ) := by
      rw [show (2 : ℝ) ^ (62 : ℤ) = 2 ^ 62 by norm_num]; linarith only [hYup]
    exact lt_of_le_of_lt this (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
  have t1 := truncOK_scaleZ t0 hc hck hv hv1
  rw [hK, hE]
  unfold emFin sgnOf
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x),
    show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  split_ifs
  · rw [one_mul]; exact t1
  · rw [neg_one_mul]; exact truncOK_neg t1

end Mathri.Expm1
