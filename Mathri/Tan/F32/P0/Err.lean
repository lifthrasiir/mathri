/-
The binary64 quotient of `mathri_tanf_p0` in a rounding mode `m`, for any kernel with the
rounding error of `Mathri.Sin.crK_roundM` (`Mathri.Sin.KRoundOK`), with FMA or without. The kernel
in `m` (`Mathri.Sin.anyKerM_spec`) gives `s` within `200·2^-54·|S| + η` of `S = sin x` and `c` within
`200·2^-54·|C| + η` of `C = cos x`; the division in `m` errs by up to `2u·|s/c|`
(`Mathri.F64.divM_relErr`), so `q` is within `2^-45·|tan x| + 2·η·(1 + |tan x|)/|cos x|` of `tan x`
(`tf_realM`), once `η ≤ 2^-20·|cos x|`. With the reductions in `m` (`tfRedM_spec`,
`crPHM_spec`) the reduction's part stays within `Mathri.TMD.tanfH` (`tfMainQM_spec`).
-/
module

public import Mathri.Tan.F32.Core
public import Mathri.Sin.F32.P0.AnyKer
import Mathri.Tan.F32.AnyMode.Red
import Mathri.Sin.F32.AnyMode.Slow

@[expose] public section

namespace Mathri.Tan

set_option exponentiation.threshold 2000

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxHeartbeats 1000000 in
/-- **The quotient's error** in any mode, on real numbers. -/
private theorem tf_realM {S C s c q η : ℝ} (hSlo : 1 / 2 ^ 61 ≤ |S|) (hC0 : 0 < |C|)
    (hη0 : 0 ≤ η) (hηC : η ≤ 1 / 2 ^ 20 * |C|)
    (hs : |s - S| ≤ 200 / 2 ^ 54 * |S| + η) (hc : |c - C| ≤ 200 / 2 ^ 54 * |C| + η)
    (hq : |q - s / c| ≤ 1 / 4503599627370496 * |s / c|) :
    c ≠ 0 ∧ |q - S / C| ≤ 1 / 2 ^ 45 * |S / C| + 2 * (η * (1 + |S / C|) / |C|) := by
  set a := |S| with ha
  set k := |C| with hk
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) hSlo
  have hCne : C ≠ 0 := abs_pos.1 hC0
  have hc1 : (1 - 1 / 2 ^ 19) * k ≤ |c| := by
    have := abs_sub_abs_le_abs_sub C c; rw [abs_sub_comm] at this
    linarith only [this, hc, hηC, hC0]
  have hcpos : 0 < |c| := lt_of_lt_of_le (by positivity) hc1
  have hcne : c ≠ 0 := abs_pos.1 hcpos
  refine ⟨hcne, ?_⟩
  set T := |S / C| with hT
  have hTe : T = a / k := abs_div S C
  have hTk : T * k = a := by rw [hTe]; field_simp
  have hT0 : 0 < T := by rw [hTe]; positivity
  set A := η * (1 + T) / k with hA
  have hA0 : 0 ≤ A := by positivity
  set D := s / c - S / C with hD
  set N := 400 / 2 ^ 54 * (a * k) + η * (a + k) with hN
  have hnum : |(s - S) * C - S * (c - C)| ≤ N := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hs hC0.le
    have h2 := mul_le_mul_of_nonneg_left hc ha0.le
    rw [hN]; linarith only [h1, h2]
  have hDe : D * (c * C) = (s - S) * C - S * (c - C) := by
    rw [hD]; field_simp; ring
  have hDc : |D| * (|c| * k) ≤ N := by
    rw [← abs_mul, ← abs_mul, hDe]; exact hnum
  have hNe : N = (400 / 2 ^ 54 * T + A) * (k * k) := by
    rw [hN, hA, ← hTk]; field_simp; ring
  have hD1 : |D| * (1 - 1 / 2 ^ 19) ≤ 400 / 2 ^ 54 * T + A := by
    have hkk : 0 < k * k := by positivity
    have h3 : |D| * ((1 - 1 / 2 ^ 19) * k * k) ≤ |D| * (|c| * k) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right hc1 hC0.le
    have h4 : |D| * (1 - 1 / 2 ^ 19) * (k * k) ≤ (400 / 2 ^ 54 * T + A) * (k * k) := by
      rw [← hNe]; linarith only [h3, hDc]
    exact le_of_mul_le_mul_right h4 hkk
  have hD2 : |D| ≤ (1 + 1 / 2 ^ 18) * (400 / 2 ^ 54 * T + A) := by
    have := abs_nonneg D
    have h5 : (1 + 1 / 2 ^ 18) * (|D| * (1 - 1 / 2 ^ 19)) ≤
        (1 + 1 / 2 ^ 18) * (400 / 2 ^ 54 * T + A) := mul_le_mul_of_nonneg_left hD1 (by norm_num)
    linarith only [h5, this]
  have hsc : |s / c| ≤ T + |D| := by
    have : s / c = S / C + D := by rw [hD]; ring
    rw [this]; exact abs_add_le _ _
  have e : q - S / C = (q - s / c) + D := by rw [hD]; ring
  rw [e]
  have h6 := abs_add_le (q - s / c) D
  have h7 : 1 / 4503599627370496 * |s / c| ≤ 1 / 4503599627370496 * (T + |D|) :=
    mul_le_mul_of_nonneg_left hsc (by norm_num)
  generalize |D| = d at *
  linarith only [h6, h7, hD2, hq, hA0, hT0]

/-- `|s/c|` stays in the normal range. -/
private theorem tf_divM_range {s c S C : ℝ} (hSlo : 1 / 2 ^ 61 ≤ |S|) (hS1 : |S| ≤ 1)
    (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1) (hs : |s - S| ≤ |S| / 2) (hc : |c - C| ≤ |C| / 2) :
    c ≠ 0 ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ |s / c| ∧ |s / c| ≤ 2 ^ (1000 : ℤ) := by
  have hc1 : 1 / 2 ^ 62 ≤ |c| := by
    have := abs_sub_abs_le_abs_sub C c; rw [abs_sub_comm] at this
    linarith only [this, hc, hClo]
  have hc2 : |c| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub c C; linarith only [this, hc, hC1]
  have hs1 : 1 / 2 ^ 62 ≤ |s| := by
    have := abs_sub_abs_le_abs_sub S s; rw [abs_sub_comm] at this
    linarith only [this, hs, hSlo]
  have hs2 : |s| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub s S; linarith only [this, hs, hS1]
  have hcp : 0 < |c| := lt_of_lt_of_le (by norm_num) hc1
  refine ⟨abs_pos.1 hcp, ?_, ?_⟩
  · rw [abs_div, le_div_iff₀ hcp]
    calc (2 : ℝ) ^ (-1000 : ℤ) * |c| ≤ 2 ^ (-1000 : ℤ) * 2 :=
          mul_le_mul_of_nonneg_left hc2 (by positivity)
      _ ≤ 1 / 2 ^ 62 := by norm_num
      _ ≤ |s| := hs1
  · rw [abs_div, div_le_iff₀ hcp]
    calc |s| ≤ 2 := hs2
      _ ≤ 2 ^ (1000 : ℤ) * (1 / 2 ^ 62) := by norm_num
      _ ≤ 2 ^ (1000 : ℤ) * |c| := mul_le_mul_of_nonneg_left hc1 (by positivity)

/-- **The quotient's error** for the binary64 division `s / c` in the mode `m`. -/
private theorem tf_divM (m : Mode) {s c : Binary64} {S C η : ℝ} (fs : Fin64 s) (fc : Fin64 c)
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hS1 : |S| ≤ 1) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hη0 : 0 ≤ η) (hηC : η ≤ 1 / 2 ^ 20 * |C|) (hηS : η ≤ |S| / 4)
    (hs : |val s - S| ≤ 200 / 2 ^ 54 * |S| + η) (hc : |val c - C| ≤ 200 / 2 ^ 54 * |C| + η) :
    Fin64 (ExecFloat.Binary.div s c m) ∧
      |val (ExecFloat.Binary.div s c m) - S / C| ≤
        1 / 2 ^ 45 * |S / C| + 2 * (η * (1 + |S / C|) / |C|) := by
  have hηC' : η ≤ |C| / 4 := by linarith only [hηC, hClo]
  obtain ⟨hc0, hlo, hhi⟩ := tf_divM_range (s := val s) (c := val c) hSlo hS1 hClo hC1
    (by linarith only [hs, hηS, hS1, abs_nonneg S]) (by linarith only [hc, hηC', hC1, abs_nonneg C])
  obtain ⟨fq, eq⟩ := divM_relErr m fs fc hc0
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hlo)
    (hhi.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have hu : 2 * u = 1 / 4503599627370496 := by unfold u; norm_num
  rw [hu] at eq
  exact ⟨fq, (tf_realM hSlo (lt_of_lt_of_le (by norm_num) hClo) hη0 hηC hs hc eq).2⟩

/-- The quotient of the kernel `K` at the entries `i` and `i + 64`, in the mode `m`. -/
def tfQGM (m : Mode) (K : Ker7) (W : CRWords) (t : Binary64) (i : BitVec 32) : Binary64 :=
  ExecFloat.Binary.div (kerAt K W t i) (kerAt K W t (i + 64#32)) m

set_option maxHeartbeats 1000000 in
/-- **The quotient at a reduction** in the mode `m`. -/
theorem tfQGM_spec (m : Mode) {K7 : Ker7} (hKR : KRoundOK K7 (1 / 2 ^ 189)) {P : CRTab}
    {W : CRWords} (hI : CRInst P W) {x : ℝ} {K : ℤ}
    {i : BitVec 32} (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64} (ht : Fin64 t) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 40) (hT : |x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20)
    (htT : |val t - (x * (128 / Real.pi) - K)| ≤ 4 * u * |x * (128 / Real.pi) - K| + δ)
    {η : ℝ} (hη : 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 189 ≤ η)
    (hS : 1 / 2 ^ 61 ≤ |Real.sin x|) (hC : 1 / 2 ^ 61 ≤ |Real.cos x|)
    (hηC : η ≤ 1 / 2 ^ 20 * |Real.cos x|) (hηS : η ≤ |Real.sin x| / 4) :
    Fin64 (tfQGM m K7 W t i) ∧ |val (tfQGM m K7 W t i) - Real.tan x| ≤
      1 / 2 ^ 45 * |Real.tan x| + 2 * (η * (1 + |Real.tan x|) / |Real.cos x|) := by
  obtain ⟨hP, ⟨hard, hW⟩, hencl, hoc, hos⟩ := hI
  obtain ⟨fs, es⟩ := anyKerM_spec hKR hP hW hencl hoc hos (x := x) hi ht hδ0 hδ hT htT
  have hi' : (i + 64#32).toNat % 256 = ((K + 64) % 256).toNat := by
    rw [BitVec.toNat_add, show (64#32).toNat = 64 from rfl]
    have := i.isLt
    have h0 := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
    have h2 := Int.emod_nonneg (K + 64) (by norm_num : (256 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos (K + 64) (by norm_num : (0 : ℤ) < 256)
    omega
  have eT : (x + Real.pi / 2) * (128 / Real.pi) - ((K + 64 : ℤ) : ℝ) = x * (128 / Real.pi) - K := by
    have := Real.pi_pos.ne'
    push_cast; field_simp; ring
  obtain ⟨fc, ec⟩ := anyKerM_spec hKR hP hW hencl hoc hos (x := x + Real.pi / 2) hi' ht hδ0 hδ
    (by rw [eT]; exact hT) (by rw [eT]; exact htT)
  rw [Real.sin_add_pi_div_two] at ec
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  unfold tfQGM
  rw [Real.tan_eq_sin_div_cos]
  exact tf_divM m fs fc hS (Real.abs_sin_le_one x) hC (Real.abs_cos_le_one x) hη0 hηC hηS
    (es.trans (by linarith only [hη])) (ec.trans (by linarith only [hη]))

end Mathri.Tan
