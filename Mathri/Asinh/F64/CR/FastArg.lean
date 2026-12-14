/-
The arguments `(c, X)` of Ziv's test in the binary64 `asinh_cr` (`asArgCR_spec`): finite, `X` normal,
`log X + c` within `2^-68·asinh a` of `asinh a` and `|c| ≤ 2^-20·asinh a`, for `2^-26 ≤ a < 2^1022`
(`Mathri.Asinh.as_mid_real`, `as_big_real`).
-/
module

public import Mathri.Asinh.F64.CR.Fn
import Mathri.Asinh.F64.CR.FastReal
import Mathri.Asinh.F64.RedSpec
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- `1/4`. -/
theorem quarter_spec : Fin64 (d64 wQuarter) ∧ val (d64 wQuarter) = 1 / 4 := by
  obtain ⟨f, v⟩ := of_decodes (w := wQuarter) (q := 1 / 4) (by decide +kernel)
  rw [show d64 wQuarter = ExecFloat.Binary.ofNatBits wQuarter from rfl, v]
  exact ⟨f, by push_cast; ring⟩

set_option maxRecDepth 40000 in
/-- **The arguments of Ziv's test**, given the branch the word test takes. -/
theorem asArgCR_spec (nf : Bool) {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 26 ≤ val a)
    (ha1 : val a < 2 ^ 1022)
    (hs : (F64.bits64 a).toNat < wBig.toNat → val a ≤ 2 ^ 25)
    (hb : ¬ (F64.bits64 a).toNat < wBig.toNat → 2 ^ 25 ≤ val a) :
    Fin64 (asArgCR nf a).1 ∧ Fin64 (asArgCR nf a).2 ∧ 2 ^ (-1022 : ℤ) ≤ val (asArgCR nf a).2 ∧
      |Real.log (val (asArgCR nf a).2) + val (asArgCR nf a).1 - Real.arsinh (val a)| ≤
        Real.arsinh (val a) / 2 ^ 68 ∧
      |val (asArgCR nf a).1| ≤ Real.arsinh (val a) / 2 ^ 20 := by
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη := η_tiny
  have hη0 : 0 ≤ η := by positivity
  have hA0 : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  unfold asArgCR
  by_cases h : (F64.bits64 a).toNat < wBig.toNat
  · simp only [h, ↓reduceIte]
    obtain ⟨fth, ftl, h1, -, htl, ht⟩ := asinhT_spec nf fa ha0 (hs h)
    set th := (asinhT nf a).1
    set tl := (asinhT nf a).2
    have hth : 0 < val th := by linarith only [h1]
    have hε : |val tl / val th| ≤ 1 := by
      rw [abs_div, abs_of_pos hth, div_le_iff₀ hth]
      have : val th / 2 ^ 48 ≤ val th := div_le_self hth.le (by norm_num)
      linarith only [htl, this]
    have fc : Fin64 (tl / th) := div_fin ftl fth hth.ne' (big1023 (by linarith only [hε]))
    have ec := roundAt_err (val tl / val th)
    rw [← div_val fth fc, hu] at ec
    obtain ⟨r1, r2⟩ := as_mid_real ha0 h1 htl ht ec hη
    refine ⟨fc, fth, ?_, r1, r2⟩
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith only [this, h1]
  · simp only [h, ↓reduceIte]
    have hA := hb h
    obtain ⟨fQ, vQ⟩ := quarter_spec
    have hq0 : |val (d64 wQuarter) / val a| ≤ 1 := by
      rw [vQ, abs_div, abs_of_pos hA0, div_le_iff₀ hA0]; norm_num; linarith only [hA]
    have fq : Fin64 (d64 wQuarter / a) := div_fin fQ fa hA0.ne' (big1023 (by linarith only [hq0]))
    have eq := roundAt_err (val (d64 wQuarter) / val a)
    rw [← div_val fa fq, hu, vQ] at eq
    have bq : |val (d64 wQuarter / a)| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (val (d64 wQuarter / a)) (1 / 4 / val a)
      rw [vQ] at hq0
      linarith only [this, eq, hq0, hη]
    have hc0 : |val (d64 wQuarter / a) / val a| ≤ 2 := by
      rw [abs_div, abs_of_pos hA0, div_le_iff₀ hA0]; nlinarith only [bq, hA]
    have fc : Fin64 (d64 wQuarter / a / a) := div_fin fq fa hA0.ne' (big1023 (by linarith only [hc0]))
    have ec := roundAt_err (val (d64 wQuarter / a) / val a)
    rw [← div_val fa fc, hu] at ec
    have fX : Fin64 (a + a) := add_fin fa fa (by
      rw [show val a + val a = 2 * val a by ring, abs_of_pos (by positivity)]
      have : (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ 1022 := by
        rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by rfl, zpow_natCast, pow_succ]; ring
      linarith only [this, ha1])
    have vX : val (a + a) = 2 * val a := by
      rw [add_exact fX (by rw [show val a + val a = 2 * val a by ring]; exact onGrid_two_mul (onGrid_val fa))]
      ring
    obtain ⟨r1, r2⟩ := as_big_real hA eq ec hη0 hη
    refine ⟨fc, fX, ?_, by rw [vX]; exact r1, r2⟩
    rw [vX]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith only [this, hA, (by norm_num : (1 : ℝ) ≤ 2 ^ 25)]

end Mathri.Asinh
