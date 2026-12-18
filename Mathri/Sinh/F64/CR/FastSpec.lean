/-
The correctly rounded binary64 `cosh` with its fast paths (`Mathri.Sinh.coshCRFn64`) keeps its
promise (`coshCRFn64_spec`): on each range the fast path returns `RN(cosh x)`
(`Mathri.Sinh.chMidCR_spec`, `chBigCR_spec`) or hands the word of `|x|` to the accurate path
(`Mathri.Sinh.chAccPathF_spec`). The kernel's ranges are `p0`'s (`Mathri.Sinh.coshF64_mid`,
`coshF64_big`).
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.CR.Spec
public import Mathri.Sinh.F64.CR.FastMid
import Mathri.Sinh.F64.CR.FastBig
import Mathri.Exp.F64.Spec
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 100000 in
/-- The middle path, `2^-26 ≤ |x| < 26`, around any kernel. -/
theorem chMidCR_pathK {ker : Ker64} (hK : ChKerGood ker) {I : ℕ} (hI : AE64Inst I)
    {D : A64Data} (hD : A64DataOK D = true) (hL : A64LinOK D = true) :
    ChPathOK (chMidCRK ker (chAccF I D)) 0x3e50000000000000 0x4039ffffffffffff := by
  intro x hx hw1 hw2
  have hL1 := chLog2_gt
  have hL0 : 0 < Real.log 2 := by linarith only [hL1]
  have ha := (word_cmp hx (c := 0x403a000000000000) (by norm_num)).1 (by omega)
  rw [wordAbs_mid] at ha
  have fa := abs_fin hx
  have va := val_abs hx
  have h0 := abs_nonneg (val x)
  have kp := hK _ fa (by rw [va]; nlinarith only [h0, hL0]) (by rw [va]; nlinarith only [ha, hL1])
  have kn := hK _ (neg_fin fa) (by rw [val_neg fa, va]; nlinarith only [ha, hL1])
    (by rw [val_neg fa, va]; nlinarith only [h0, hL0])
  rw [va] at kp
  rw [val_neg fa, va, neg_div] at kn
  rcases chMidCRK_spec (acc := chAccF I D) kp kn (div_nonneg h0 hL0.le)
      (by rw [div_le_iff₀ hL0]; linarith only [ha, hL1]) with h | h
  · rw [h]; exact chAccPathF_spec hI hD hL hx hw1 (by omega)
  · rw [cosh_two]; exact h

/-- The middle path, `2^-26 ≤ |x| < 26`. -/
theorem chMidCR_path {E : E64eWords} (hK : ChKerGood (efKer64F E)) {I : ℕ} (hI : AE64Inst I)
    {D : A64Data} (hD : A64DataOK D = true) (hL : A64LinOK D = true) :
    ChPathOK (chMidCRF E (chAccF I D)) 0x3e50000000000000 0x4039ffffffffffff := by
  rw [chMidCRF_eq]
  exact chMidCR_pathK hK hI hD hL

set_option maxRecDepth 100000 in
/-- The big path, `26 ≤ |x|` up to the overflow word, around any kernel and `sq`. -/
theorem chBigCR_pathK {ker : Ker64} {sq : Binary64 → Binary64} (hK : ChKerGood ker)
    (hsq : SqGood sq) {I : ℕ} (hI : AE64Inst I)
    {D : A64Data} (hD : A64DataOK D = true) (hL : A64LinOK D = true) :
    ChPathOK (chBigCRK ker sq (chAccF I D)) 0x403a000000000000 0x408633ce8fb9f87d := by
  intro x hx hw1 hw2
  have hL1 := chLog2_gt
  have hL2 := chLog2_lt
  have hL0 : 0 < Real.log 2 := by linarith only [hL1]
  have ha1 := word_ge hx (c := 0x403a000000000000) (by norm_num) hw1
  rw [wordAbs_mid] at ha1
  have ha2 := word_le hx (c := 0x408633ce8fb9f87d) (by norm_num) hw2
  rw [wordAbs_hiC'] at ha2
  have fa := abs_fin hx
  have va := val_abs hx
  obtain ⟨fh2, vh2⟩ := half64_spec
  have hb1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val (ExecFloat.Binary.abs x)| := by
    rw [va, abs_abs]; exact le_trans m1022_le (by linarith only [ha1])
  have hb2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val (ExecFloat.Binary.abs x) * 2 ^ (-1 : ℤ)| := by
    rw [va, abs_mul, abs_abs, abs_of_pos (two_zpow_pos _)]
    exact le_trans m1022_le (by norm_num; linarith only [ha1])
  have hmax : |val x| ≤ 711 := by linarith only [ha2]
  have fh : Fin64 (ExecFloat.Binary.abs x * d64 wHalf64) := mul_fin fa fh2 (by
    rw [vh2, va, abs_mul, abs_abs]
    refine le_trans ?_ (show (2 : ℝ) ^ 10 ≤ 2 ^ (1023 : ℤ) from le_of_eq_of_le (by norm_num)
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (10 : ℤ) ≤ 1023)))
    norm_num; linarith only [hmax])
  have vh : val (ExecFloat.Binary.abs x * d64 wHalf64) = |val x| / 2 := by
    rw [mul_val fh, vh2, show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num,
      roundAt_mul_two_zpow (-1) hb1 hb2, roundAt_of_onGrid (onGrid_val fa), va]
    norm_num; ring
  have h0 := abs_nonneg (val x)
  have kp := hK _ fh (by rw [vh]; nlinarith only [h0, hL0]) (by rw [vh]; nlinarith only [hmax, hL1])
  rw [vh, div_right_comm] at kp
  rcases chBigCRK_spec (acc := chAccF I D) hsq kp (by rw [le_div_iff₀ hL0]; nlinarith only [ha1, hL2])
      (by rw [div_le_iff₀ hL0]; linarith only [ha2, hiC_le]) with h | h
  · rw [h]; exact chAccPathF_spec hI hD hL hx (by omega) hw2
  · rw [cosh_two]; exact h

/-- The big path, `26 ≤ |x|` up to the overflow word. -/
theorem chBigCR_path {E : E64eWords} (hK : ChKerGood (efKer64F E)) {I : ℕ} (hI : AE64Inst I)
    {D : A64Data} (hD : A64DataOK D = true) (hL : A64LinOK D = true) :
    ChPathOK (chBigCRF E (chAccF I D)) 0x403a000000000000 0x408633ce8fb9f87d := by
  rw [chBigCRF_eq]
  exact chBigCR_pathK hK fmaSq_good hI hD hL

/-- **`cr` with its fast paths keeps its promise.** -/
theorem coshCRFn64_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hE : Ef64Inst E inv M l2l c3 c4) {I : ℕ} (hI : AE64Inst I) {D : A64Data}
    (hD : A64DataOK D = true) (hL : A64LinOK D = true) (name : String) :
    CoshSpec64CR (coshCRFn64 E I D name).run := by
  have hK : ChKerGood (efKer64F E) := fun _ hx hl hhi => efKer64F_spec hE hx hl hhi
  rw [show (coshCRFn64 E I D name).run = coshCRG (chMidCRF E (chAccF I D)) (chBigCRF E (chAccF I D))
    from funext (coshCRFn64_run E I D name)]
  exact coshCRG_spec (chMidCR_path hK hI hD hL) (chBigCR_path hK hI hD hL)

end Mathri.Sinh
