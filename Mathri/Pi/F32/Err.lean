/-
The binary32 `sinpi`, `cospi` and `tanpi` before their final rounding. At `a ≥ 0` the reduction
`Mathri.Pi.pfRed` gives exactly `t = 128·a - K`, the argument the kernel of `sinf_cr`
(`Mathri.Sin.crKer_spec`) takes at `x = π·a`, so with no reduction error:

* `crKerF(t, K)` is within `25·2^-54·|sin(πa)| + 2^-190` of `sin(πa)`;
* `crKerF(t, K + 64)` is within `25·2^-54·|cos(πa)| + 2^-190` of `cos(πa)`;
* their binary64 quotient is within `2^-48·|tan(πa)| + 2·2^-190·(1 + |tan(πa)|)/|cos(πa)|` of
  `tan(πa)`, when `|sin(πa)| ≥ 2^-148` and `|cos(πa)| ≥ 2^-61` (`tp_div`, the quotient lemma of
  `tanf` with a smaller lower bound on `|sin|`).
-/
module

public import Mathri.Pi.F32.Red
import Mathri.Pi.Spec
public import Mathri.Pi.F32.CR.TMD
public import Mathri.Tan.F32.Core
public import Mathri.Cos.F32.CR.Fn
import Mathri.Tan.Quot

@[expose] public section

namespace Mathri.Pi

set_option exponentiation.threshold 2000

open Mathri.Sin Mathri.Cos Mathri.Tan Mathri.TMD Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The value before the final rounding, from the reduced argument `t` and the index `i`. -/
def pfVal (W : CRWords) : PiFn → Binary64 → BitVec 32 → Binary64
  | .sin, t, i => crKerF W t i
  | .cos, t, i => crKerF W t (i + 64#32)
  | .tan, t, i => tfQ W t i

set_option maxHeartbeats 1000000 in
/-- **The quotient's error**, on real numbers (`Mathri.Tan.tf_real` for `|S| ≥ 2^-148`). -/
private theorem tp_real {S C s c q η : ℝ} (hSlo : 1 / 2 ^ 148 ≤ |S|) (hC0 : 0 < |C|) (hC1 : |C| ≤ 1)
    (hη0 : 0 ≤ η) (hηC : η ≤ 1 / 2 ^ 20 * |C|)
    (hs : |s - S| ≤ 25 / 2 ^ 54 * |S| + η) (hc : |c - C| ≤ 25 / 2 ^ 54 * |C| + η)
    (hq : |q - s / c| ≤ 1 / 9007199254740992 * |s / c| + 1 / 2 ^ 200) :
    c ≠ 0 ∧ |q - S / C| ≤ 1 / 2 ^ 48 * |S / C| + 2 * (η * (1 + |S / C|) / |C|) := by
  set a := |S| with ha
  set k := |C| with hk
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) hSlo
  have hCne : C ≠ 0 := abs_pos.1 hC0
  have hc1 : (1 - 1 / 2 ^ 19) * k ≤ |c| := by
    have := abs_sub_abs_le_abs_sub C c; rw [abs_sub_comm] at this; linarith
  have hcpos : 0 < |c| := lt_of_lt_of_le (by positivity) hc1
  have hcne : c ≠ 0 := abs_pos.1 hcpos
  refine ⟨hcne, ?_⟩
  set T := |S / C| with hT
  have hTe : T = a / k := abs_div S C
  have hTk : T * k = a := by rw [hTe]; field_simp
  have hT0 : 0 < T := by rw [hTe]; positivity
  have hTlo : 1 / 2 ^ 148 ≤ T := by
    rw [hTe, le_div_iff₀ hC0]; nlinarith
  set A := η * (1 + T) / k with hA
  have hA0 : 0 ≤ A := by positivity
  set D := s / c - S / C with hD
  set N := 50 / 2 ^ 54 * (a * k) + η * (a + k) with hN
  have hnum : |(s - S) * C - S * (c - C)| ≤ N := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hs hC0.le
    have h2 := mul_le_mul_of_nonneg_left hc ha0.le
    rw [hN]; nlinarith
  have hDe : D * (c * C) = (s - S) * C - S * (c - C) := by
    rw [hD]; field_simp; ring
  have hDc : |D| * (|c| * k) ≤ N := by
    rw [← abs_mul, ← abs_mul, hDe]; exact hnum
  have hNe : N = (50 / 2 ^ 54 * T + A) * (k * k) := by
    rw [hN, hA, ← hTk]; field_simp; ring
  have hD1 : |D| * (1 - 1 / 2 ^ 19) ≤ 50 / 2 ^ 54 * T + A := by
    have hkk : 0 < k * k := by positivity
    have h3 : |D| * ((1 - 1 / 2 ^ 19) * k * k) ≤ |D| * (|c| * k) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right hc1 hC0.le
    have h4 : |D| * (1 - 1 / 2 ^ 19) * (k * k) ≤ (50 / 2 ^ 54 * T + A) * (k * k) := by
      rw [← hNe]; nlinarith
    exact le_of_mul_le_mul_right h4 hkk
  have hD2 : |D| ≤ (1 + 1 / 2 ^ 18) * (50 / 2 ^ 54 * T + A) := by
    have := abs_nonneg D; nlinarith
  have hsc : |s / c| ≤ T + |D| := by
    have : s / c = S / C + D := by rw [hD]; ring
    rw [this]; exact abs_add_le _ _
  have e : q - S / C = (q - s / c) + D := by rw [hD]; ring
  rw [e]
  have := abs_add_le (q - s / c) D
  have hη : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 52 * T := by linarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The quotient's error**, for the binary64 division `s / c`. -/
private theorem tp_div {s c : Binary64} {S C η : ℝ} (fs : Fin64 s) (fc : Fin64 c)
    (hSlo : 1 / 2 ^ 148 ≤ |S|) (hS1 : |S| ≤ 1) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hη0 : 0 ≤ η) (hηC : η ≤ 1 / 2 ^ 20 * |C|)
    (hs : |val s - S| ≤ 25 / 2 ^ 54 * |S| + η) (hc : |val c - C| ≤ 25 / 2 ^ 54 * |C| + η) :
    Fin64 (s / c) ∧
      |val (s / c) - S / C| ≤ 1 / 2 ^ 48 * |S / C| + 2 * (η * (1 + |S / C|) / |C|) := by
  have hc1 : 1 / 2 ^ 62 ≤ |val c| := by
    have := abs_sub_abs_le_abs_sub C (val c); rw [abs_sub_comm] at this; linarith
  have hc0 : val c ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) hc1)
  have hs2 : |val s| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val s) S; linarith
  have hQ : |val s / val c| ≤ 2 ^ 63 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hc1)]
    calc |val s| ≤ 2 := hs2
      _ = 2 ^ 63 * (1 / 2 ^ 62) := by norm_num
      _ ≤ 2 ^ 63 * |val c| := by gcongr
  have fq : Fin64 (s / c) := div_fin fs fc hc0 (hQ.trans (by norm_num))
  have eq := tq_rnd (val s / val c)
  rw [← div_val fc fq] at eq
  exact ⟨fq, (tp_real hSlo (lt_of_lt_of_le (by norm_num) hClo) hC1 hη0 hηC hs hc eq).2⟩

theorem pi_red_arg {A : ℝ} {K : ℤ} : Real.pi * A * (128 / Real.pi) - K = 128 * A - K := by
  have := Real.pi_pos.ne'
  field_simp

set_option maxHeartbeats 1000000 in
/-- **The value before the final rounding** is within `pifB` of the exact value: for `tan` where
`|sin(πa)| ≥ 2^-148` and `|cos(πa)| ≥ 2^-61`. -/
theorem pfVal_spec {P : CRTab} {W : CRWords} (hI : CRInst P W) (fn : PiFn) {A : ℝ} {K : ℤ}
    {i : BitVec 32} (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64} (ht : Fin64 t)
    (htv : val t = 128 * A - K) (hT : |128 * A - K| ≤ 1 / 2)
    (hS : fn = .tan → 1 / 2 ^ 148 ≤ |Real.sin (Real.pi * A)|)
    (hC : fn = .tan → 1 / 2 ^ 61 ≤ |Real.cos (Real.pi * A)|) :
    Fin64 (pfVal W fn t i) ∧ |val (pfVal W fn t i) - pifR fn A| ≤ pifB fn A := by
  obtain ⟨hP, ⟨hard, hW⟩, hencl, hoc, hos⟩ := hI
  have hT' : |Real.pi * A * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20 := by
    rw [pi_red_arg]; linarith
  have htT : |val t - (Real.pi * A * (128 / Real.pi) - K)| ≤
      u * |Real.pi * A * (128 / Real.pi) - K| + 0 := by
    rw [pi_red_arg, htv, sub_self, abs_zero]; positivity
  obtain ⟨fs, es⟩ := crKer_spec hP hW hencl hoc hos (x := Real.pi * A) hi ht le_rfl (by norm_num)
    hT' htT
  obtain ⟨fc, ec⟩ := crKer_cos hP hW hencl hoc hos (x := Real.pi * A) hi ht le_rfl (by norm_num)
    hT' htT
  simp only [mul_zero, add_zero] at es ec
  cases fn with
  | sin => exact ⟨fs, es⟩
  | cos => exact ⟨fc, ec⟩
  | tan =>
    have hS' := hS rfl
    have hC' := hC rfl
    simp only [pfVal, pifR, pifB]; unfold tfQ
    rw [Real.tan_eq_sin_div_cos]
    exact tp_div fs fc hS' (Real.abs_sin_le_one _) hC' (Real.abs_cos_le_one _) (by positivity)
      (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hC' (by norm_num))) es ec

end Mathri.Pi
