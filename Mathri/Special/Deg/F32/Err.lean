/-
The binary32 `sind`, `cosd` and `tand` before their final rounding: the kernel of `sinf_cr`
(`Mathri.Sin.crKer_spec`) at the reduction `Mathri.Special.Deg.dgRed`, whose one rounding is the relative
error the kernel allows. With `A = a/180`:

* `crKerF(t, K)` is within `25·2^-54·|sin(πA)| + 2^-189` of `sin(πA)`;
* `crKerF(t, K + 64)` is within `25·2^-54·|cos(πA)| + 2^-189` of `cos(πA)`;
* their binary64 quotient is within `2^-48·|tan(πA)| + 2·2^-189·(1 + |tan(πA)|)/|cos(πA)|` of
  `tan(πA)`, when `|sin(πA)| ≥ 2^-156` and `|cos(πA)| ≥ 2^-61`.
-/
module

public import Mathri.Special.Deg.F32.Red
public import Mathri.Special.Deg.F32.CR.TMD
public import Mathri.Pi.F32.Err
import Mathri.Tan.Quot

@[expose] public section

namespace Mathri.Special.Deg

set_option exponentiation.threshold 2000

open Mathri.Pi Mathri.Sin Mathri.Cos Mathri.Tan Mathri.TMD Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- `D·(c·C)` is the numerator's error, and so `D` is small. -/
private theorem quot_diff {S C s c η : ℝ} (hC0 : 0 < |C|)
    (hη0 : 0 ≤ η) (hc1 : (1 - 1 / 2 ^ 19) * |C| ≤ |c|) (hcne : c ≠ 0)
    (hs : |s - S| ≤ 25 / 2 ^ 54 * |S| + η) (hc : |c - C| ≤ 25 / 2 ^ 54 * |C| + η) :
    |s / c - S / C| ≤ (1 + 1 / 2 ^ 18) * (50 / 2 ^ 54 * |S / C| + η * (1 + |S / C|) / |C|) := by
  have hCne : C ≠ 0 := abs_pos.1 hC0
  set k := |C| with hk
  set T := |S / C| with hT
  have hTk : T * k = |S| := by rw [hT, abs_div, ← hk]; field_simp
  have hT0 : 0 ≤ T := abs_nonneg _
  set A := η * (1 + T) / k with hA
  have hA0 : 0 ≤ A := by positivity
  set D := s / c - S / C with hD
  have hDe : D * (c * C) = (s - S) * C - S * (c - C) := by
    rw [hD]; field_simp; ring
  have hDc : |D| * (|c| * k) ≤ (50 / 2 ^ 54 * T + A) * (k * k) := by
    rw [← abs_mul, ← abs_mul, hDe]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hs hC0.le
    have h2 := mul_le_mul_of_nonneg_left hc (abs_nonneg S)
    have e : (50 / 2 ^ 54 * T + A) * (k * k) =
        (25 / 2 ^ 54 * |S| + η) * k + |S| * (25 / 2 ^ 54 * k + η) := by
      rw [hA, ← hTk]; field_simp; ring
    rw [e]; exact add_le_add h1 h2
  have hkk : 0 < k * k := by positivity
  have h3 : |D| * ((1 - 1 / 2 ^ 19) * k * k) ≤ |D| * (|c| * k) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc1 hC0.le) (abs_nonneg _)
  have h4 : |D| * (1 - 1 / 2 ^ 19) ≤ 50 / 2 ^ 54 * T + A := by
    refine le_of_mul_le_mul_right ?_ hkk
    calc |D| * (1 - 1 / 2 ^ 19) * (k * k) = |D| * ((1 - 1 / 2 ^ 19) * k * k) := by ring
      _ ≤ _ := h3.trans hDc
  have h5 : 0 ≤ 50 / 2 ^ 54 * T + A := by positivity
  linarith only [h4, h5, abs_nonneg D]

/-- **The quotient's error**, for the binary64 division `s / c` (`Mathri.Tan.tf_real`, with the
absolute rounding error of the division taken up by the kernel's, `η ≥ 2^-189`). -/
private theorem td_div {s c : Binary64} {S C η : ℝ} (fs : Fin64 s) (fc : Fin64 c)
    (hS1 : |S| ≤ 1) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hη0 : 1 / 2 ^ 189 ≤ η) (hηC : η ≤ 1 / 2 ^ 20 * |C|)
    (hs : |val s - S| ≤ 25 / 2 ^ 54 * |S| + η) (hc : |val c - C| ≤ 25 / 2 ^ 54 * |C| + η) :
    Fin64 (s / c) ∧
      |val (s / c) - S / C| ≤ 1 / 2 ^ 48 * |S / C| + 2 * (η * (1 + |S / C|) / |C|) := by
  have hC0 : 0 < |C| := lt_of_lt_of_le (by norm_num) hClo
  have hη : 0 ≤ η := le_trans (by norm_num) hη0
  have hc1 : (1 - 1 / 2 ^ 19) * |C| ≤ |val c| := by
    have := abs_sub_abs_le_abs_sub C (val c); rw [abs_sub_comm] at this
    linarith only [this, hc, hηC, hC0]
  have hc62 : 1 / 2 ^ 62 ≤ |val c| := by linarith only [hc1, hClo]
  have hc0 : val c ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) hc62)
  have hs2 : |val s| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val s) S; linarith only [this, hs, hS1, hηC, hC1]
  have hQ : |val s / val c| ≤ 2 ^ 63 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hc62)]
    calc |val s| ≤ 2 := hs2
      _ = 2 ^ 63 * (1 / 2 ^ 62) := by norm_num
      _ ≤ 2 ^ 63 * |val c| := by gcongr
  have fq : Fin64 (s / c) := div_fin fs fc hc0 (hQ.trans (by norm_num))
  have eq := tq_rnd (val s / val c)
  rw [← div_val fc fq] at eq
  refine ⟨fq, ?_⟩
  have hD := quot_diff hC0 hη hc1 hc0 hs hc
  set T := |S / C| with hT
  have hT0 : 0 ≤ T := abs_nonneg _
  set A := η * (1 + T) / |C| with hA
  have hAη : 1 / 2 ^ 189 ≤ A := by
    rw [hA, le_div_iff₀ hC0]
    have h1 : 1 / 2 ^ 189 * |C| ≤ 1 / 2 ^ 189 := by
      have := mul_le_mul_of_nonneg_left hC1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 189)
      linarith only [this]
    have h2 : 0 ≤ η * T := mul_nonneg hη hT0
    linarith only [h1, h2, hη0]
  have hsc : |val s / val c| ≤ T + |val s / val c - S / C| := by
    have := abs_sub_abs_le_abs_sub (val s / val c) (S / C); linarith only [this]
  have := abs_add_le (val (s / c) - val s / val c) (val s / val c - S / C)
  rw [show val (s / c) - val s / val c + (val s / val c - S / C) = val (s / c) - S / C by ring] at this
  linarith only [this, eq, hsc, hD, hAη, hT0]

private theorem deg_red_arg {A : ℝ} {K : ℤ} : Real.pi * A * (128 / Real.pi) - K = 128 * A - K := by
  have := Real.pi_pos.ne'
  field_simp

private theorem tiny_abs : 3 * (Real.pi / 128 * (1 / 2 ^ 200)) + 1 / 2 ^ 190 ≤ 1 / 2 ^ 189 := by
  linarith only [Real.pi_lt_four]

set_option maxHeartbeats 1000000 in
/-- **The value before the final rounding** is within `difB` of the exact value: for `tan` where
`|cos(πA)| ≥ 2^-61`. -/
theorem dgVal_spec {P : CRTab} {W : CRWords} (hI : CRInst P W) (fn : PiFn) {A : ℝ} {K : ℤ}
    {i : BitVec 32} (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64} (ht : Fin64 t)
    (htv : |val t - (128 * A - K)| ≤ u * |128 * A - K| + 1 / 2 ^ 200)
    (hT : |128 * A - K| ≤ 1 / 2 + 1 / 2 ^ 20)
    (hC : fn = .tan → 1 / 2 ^ 61 ≤ |Real.cos (Real.pi * A)|) :
    Fin64 (pfVal W fn t i) ∧ |val (pfVal W fn t i) - pifR fn A| ≤ difB fn A := by
  obtain ⟨hP, ⟨hard, hW⟩, hencl, hoc, hos⟩ := hI
  have hT' : |Real.pi * A * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20 := by
    rw [deg_red_arg]; exact hT
  have htT : |val t - (Real.pi * A * (128 / Real.pi) - K)| ≤
      u * |Real.pi * A * (128 / Real.pi) - K| + 1 / 2 ^ 200 := by
    rw [deg_red_arg]; exact htv
  obtain ⟨fs, es⟩ := crKer_spec hP hW hencl hoc hos (x := Real.pi * A) hi ht (by norm_num)
    (by norm_num) hT' htT
  obtain ⟨fc, ec⟩ := crKer_cos hP hW hencl hoc hos (x := Real.pi * A) hi ht (by norm_num)
    (by norm_num) hT' htT
  have es' := es.trans (show _ ≤ 25 / 2 ^ 54 * |Real.sin (Real.pi * A)| + 1 / 2 ^ 189 by
    rw [add_assoc]; exact add_le_add le_rfl tiny_abs)
  have ec' := ec.trans (show _ ≤ 25 / 2 ^ 54 * |Real.cos (Real.pi * A)| + 1 / 2 ^ 189 by
    rw [add_assoc]; exact add_le_add le_rfl tiny_abs)
  cases fn with
  | sin => exact ⟨fs, es'⟩
  | cos => exact ⟨fc, ec'⟩
  | tan =>
    have hC' := hC rfl
    simp only [pfVal, pifR, difB]; unfold tfQ
    rw [Real.tan_eq_sin_div_cos]
    exact td_div fs fc (Real.abs_sin_le_one _) hC' (Real.abs_cos_le_one _) le_rfl
      (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hC' (by norm_num))) es' ec'

end Mathri.Special.Deg
