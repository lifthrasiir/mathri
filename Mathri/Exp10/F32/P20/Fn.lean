/-
The fast path of the binary32 `exp10f_p20`, on `|x| < 37.5`, by Schraudolph's trick
(`Mathri.Exp2.e2sWord`) with the multiplier `256·log2 10` (the word `0x44549a78`):

    t = fma(x, 256·log2 10, 1.5·2^23)       1.5·2^23 + N, N = round(256·log2 10·x)
    y = ofBits((bits(t) << 15) + 0x3f7a8000)

`N/256` is within `1/512` (`1/512 + 1/131072` without FMA) plus `37.5·2^-25/log10 2` of
`x·log2 10`, so `y` is within `1/16` of `10^x`, relatively: `2^20` ulp.
-/
module

public import Mathri.Exp10.F32.PnFn
public import Mathri.Exp2.F32.P20.Fn

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F32 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem a_dec : Fin32 (ExecFloat.Binary.ofNatBits 0x44549a78 : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits 0x44549a78 : Binary32) = 1741647 / 2048 := by
  have h := Mathri.F32.of_decodes (w := 0x44549a78) (q := 1741647 / 2048) (by decide +kernel)
  push_cast at h; exact h

/-- **The fast path of `exp10f_p20`**: within `1/16` of `10^x` on `|x| < 37.5`, with or without FMA. -/
theorem e2sFast_exp10 (nf : Bool) {x : Binary32} (hx : Fin32 x) (h : |val x| < 75 / 2) :
    Fin32 (e2sFast nf (ExecFloat.Binary.ofNatBits 0x44549a78) x) ∧
      |val (e2sFast nf (ExecFloat.Binary.ofNatBits 0x44549a78) x) - (10 : ℝ) ^ val x| ≤
        1 / 16 * (10 : ℝ) ^ val x := by
  obtain ⟨haf, hav⟩ := a_dec
  obtain ⟨hc1, hc2⟩ := lg2_lohi
  obtain ⟨hlg, -⟩ := lg_facts
  set c : ℝ := Real.log 2 / Real.log 10 with hcd
  have hc0 : 0 < c := by linarith only [hc1]
  have hX : |val x * (1741647 / 2048)| ≤ 32200 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1741647 / 2048)]
    calc |val x| * (1741647 / 2048) ≤ 75 / 2 * (1741647 / 2048) :=
          mul_le_mul_of_nonneg_right h.le (by norm_num)
      _ ≤ 32200 := by norm_num
  -- the distance of `x·A/256` to `x/c`
  have hlog : |val x * (1741647 / 524288) - val x / c| ≤ 1 / 100000 := by
    have e : val x * (1741647 / 524288) - val x / c =
        -(val x * (1 - 1741647 / 524288 * c)) / c := by
      field_simp; ring
    rw [e, abs_div, abs_neg, abs_mul, abs_of_pos hc0, div_le_iff₀ hc0]
    have h1 : |val x| * |1 - 1741647 / 524288 * c| ≤ 75 / 2 * (1 / 2 ^ 25) :=
      mul_le_mul h.le hlg (abs_nonneg _) (by norm_num)
    have : 75 / 2 * (1 / 2 ^ 25 : ℝ) ≤ 1 / 100000 * c := by
      norm_num; linarith only [hc1]
    linarith only [h1, this]
  have hpow : (10 : ℝ) ^ val x = (2 : ℝ) ^ (val x / c) := by
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hl10 := log10_pos
    rw [Mathri.Real.two_rpow_eq, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10), hcd]
    congr 1
    field_simp
  rw [hpow]
  unfold e2sFast e2sT
  cases nf
  · obtain ⟨N, hN, htf, htv, hNX⟩ := schRedF_spec hx haf hav hX
    simp only [Bool.false_eq_true, ite_false]
    exact e2sWord_spec htf (hN.trans (by norm_num)) htv (by
      rw [abs_le] at hNX hlog ⊢
      constructor <;> nlinarith only [hNX.1, hNX.2, hlog.1, hlog.2])
  · obtain ⟨N, hN, htf, htv, hNX⟩ := schRedN_spec hx haf hav hX
    simp only [ite_true]
    exact e2sWord_spec htf (hN.trans (by norm_num)) htv (by
      rw [abs_le] at hNX hlog ⊢
      constructor <;> nlinarith only [hNX.1, hNX.2, hlog.1, hlog.2])

/-- **The fast path within `2^20` ulp**, with or without FMA. -/
theorem e2sFast_exp10_ulp (nf : Bool) (name : String) (x : Binary32) (hx : Fin32 x)
    (h : |val x| < 75 / 2) :
    Fin32 ((⟨name, e2sFastIR nf 0x44549a78⟩ : Fn1).run x) ∧
      |val ((⟨name, e2sFastIR nf 0x44549a78⟩ : Fn1).run x) - (10 : ℝ) ^ val x| ≤
        2 ^ (20 : ℤ) * ulp ((10 : ℝ) ^ val x) := by
  have hrun : (⟨name, e2sFastIR nf 0x44549a78⟩ : Fn1).run x =
      e2sFast nf (ExecFloat.Binary.ofNatBits 0x44549a78) x := by
    unfold Fn1.run Exp.eval
    exact e2sFastIR_eval nf 0x44549a78 x
  rw [hrun]
  obtain ⟨hf, hb⟩ := e2sFast_exp10 nf hx h
  exact ⟨hf, rel_ulp (Real.rpow_pos_of_pos (by norm_num) _) (ε := 1 / 16) (by norm_num) hb⟩

end Mathri.Exp10
