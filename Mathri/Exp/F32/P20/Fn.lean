/-
The fast path of the binary32 `expf_p20`, on `|x| < 87`, by Schraudolph's trick
(`Mathri.Exp2.e2sWord`) with the multiplier `256·log2 e` (the word `0x43b8aa3b`):

    t = fma(x, 256·log2 e, 1.5·2^23)        1.5·2^23 + N, N = round(256·log2 e·x)
    y = ofBits((bits(t) << 15) + 0x3f7a8000)

`N/256` is within `1/512` (`1/512 + 1/131072` without FMA, where the product is rounded) plus
`87·2^-26/log 2` of `x·log2 e`, so `y` is within `1/16` of `e^x`, relatively: `2^20` ulp.
-/
module

public import Mathri.Exp.F32.PnFn
public import Mathri.Exp2.F32.P20.Fn

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F32 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem a_dec : Fin32 (ExecFloat.Binary.ofNatBits 0x43b8aa3b : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits 0x43b8aa3b : Binary32) = 12102203 / 32768 := by
  have h := Mathri.F32.of_decodes (w := 0x43b8aa3b) (q := 12102203 / 32768) (by decide +kernel)
  push_cast at h; exact h

/-- `|1 - 12102203/2^23·log 2| ≤ 2^-26`. -/
private theorem log2e_fact : |1 - 12102203 / 8388608 * Real.log 2| ≤ 1 / 2 ^ 26 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith only [h2, h1]

/-- **The fast path of `expf_p20`**: within `1/16` of `e^x` on `|x| < 87`, with or without FMA. -/
theorem e2sFast_exp (nf : Bool) {x : Binary32} (hx : Fin32 x) (h : |val x| < 87) :
    Fin32 (e2sFast nf (ExecFloat.Binary.ofNatBits 0x43b8aa3b) x) ∧
      |val (e2sFast nf (ExecFloat.Binary.ofNatBits 0x43b8aa3b) x) - Real.exp (val x)| ≤
        1 / 16 * Real.exp (val x) := by
  obtain ⟨haf, hav⟩ := a_dec
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hX : |val x * (12102203 / 32768)| ≤ 32200 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12102203 / 32768)]
    calc |val x| * (12102203 / 32768) ≤ 87 * (12102203 / 32768) :=
          mul_le_mul_of_nonneg_right h.le (by norm_num)
      _ ≤ 32200 := by norm_num
  -- the distance of `x·A/256` to `x/log 2`
  have hlog : |val x * (12102203 / 8388608) - val x / Real.log 2| ≤ 3 / 1000000 := by
    have e : val x * (12102203 / 8388608) - val x / Real.log 2 =
        -(val x * (1 - 12102203 / 8388608 * Real.log 2)) / Real.log 2 := by
      field_simp; ring
    rw [e, abs_div, abs_neg, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < Real.log 2),
      div_le_iff₀ (by linarith only [hL1])]
    have h1 : |val x| * |1 - 12102203 / 8388608 * Real.log 2| ≤ 87 * (1 / 2 ^ 26) :=
      mul_le_mul h.le log2e_fact (abs_nonneg _) (by norm_num)
    have : 87 * (1 / 2 ^ 26 : ℝ) ≤ 3 / 1000000 * Real.log 2 := by
      norm_num; linarith only [hL1]
    linarith only [h1, this]
  have hexp : Real.exp (val x) = (2 : ℝ) ^ (val x / Real.log 2) := by
    rw [Mathri.Real.two_rpow_eq, div_mul_cancel₀ _ (by linarith only [hL1])]
  rw [hexp]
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

/-- **`expf_p20`**: within `2^20` ulp, with or without FMA. -/
theorem e2sFn_spec {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il) (nf : Bool) (name : String) :
    ExpSpec32 (epgLFn E (e2sFastIR nf 0x43b8aa3b) name).run 20 :=
  epgLFn_spec hI (F := e2sFast nf (ExecFloat.Binary.ofNatBits 0x43b8aa3b))
    (e2sFastIR_eval nf 0x43b8aa3b) name (by norm_num) (ε := 1 / 16) (by norm_num)
    (fun _ hx h => e2sFast_exp nf hx h)

end Mathri.Exp
