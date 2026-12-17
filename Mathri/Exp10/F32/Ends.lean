/-
The ends of the binary32 `exp10` range: the thresholds `wHiT32` and `wLoT32` against
`128·log10 2` and `-150·log10 2`, through `x·log2 10`, and a value near `2^X` with `X` just below
`128` in the finite range.

`x < 0x1.344136p5` is `x < 128·log10 2`: the binary32 below, `0x1.344134p5`, has
`x·log2 10 ≤ 128 - 2^-18`. `x < -0x1.693c6ap5` is `x ≤ -150·log10 2`.
-/
module

public import Mathri.Exp10.F32.Fn
public import Mathri.Exp10.Real
import Mathri.Exp2.F32.Spec
import Mathri.F32.Decode
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp10

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem wHiT_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits wHiT32 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32) = 10100891 / 2 ^ 18 := by
  have := Mathri.F32.of_decodes (w := wHiT32) (q := 10100891 / 2 ^ 18) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem wLoT_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits wLoT32 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wLoT32 : Binary32) = -11836981 / 2 ^ 18 := by
  have := Mathri.F32.of_decodes (w := wLoT32) (q := -11836981 / 2 ^ 18) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- A binary32 below `m·2^-18`, `2^23 < m`, is at most `(m - 1)·2^-18`. -/
theorem f32_pred18 {x : Binary32} (hx : F32.Fin32 x) {m : ℤ} (hm : 2 ^ 23 < m)
    (h : F32.val x < m / 2 ^ 18) : F32.val x ≤ (m - 1) / 2 ^ 18 := by
  have hm' : (2 : ℝ) ^ 23 + 1 ≤ m := by exact_mod_cast hm
  by_cases h32 : (2 : ℝ) ^ (5 : ℤ) ≤ |F32.val x|
  · obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 5 h32
    have e : (2 : ℝ) ^ ((5 : ℤ) - 23) = 1 / 2 ^ 18 := by norm_num
    rw [hn, e] at h ⊢
    have : (n : ℝ) < m := by
      have := (mul_lt_mul_iff_of_pos_right (by positivity : (0 : ℝ) < 1 / 2 ^ 18)).1
        (h.trans_eq (by ring : (m : ℝ) / 2 ^ 18 = m * (1 / 2 ^ 18)))
      exact this
    have : (n : ℝ) ≤ m - 1 := by
      have : n < m := by exact_mod_cast this
      have : n ≤ m - 1 := by omega
      exact_mod_cast this
    rw [show (m - 1 : ℝ) / 2 ^ 18 = (m - 1) * (1 / 2 ^ 18) by ring]
    exact mul_le_mul_of_nonneg_right this (by norm_num)
  · push Not at h32
    have := (abs_lt.1 h32).2
    rw [le_div_iff₀ (by norm_num)]
    norm_num at this; linarith only [hm', this]

/-- A binary32 below `-m·2^-18`, `2^23 ≤ m`, is at most `-(m + 1)·2^-18`. -/
theorem f32_succ18 {x : Binary32} (hx : F32.Fin32 x) {m : ℤ} (hm : 2 ^ 23 ≤ m)
    (h : F32.val x < -m / 2 ^ 18) : F32.val x ≤ -(m + 1) / 2 ^ 18 := by
  have hm' : (2 : ℝ) ^ 23 ≤ m := by exact_mod_cast hm
  have h32 : (2 : ℝ) ^ (5 : ℤ) ≤ |F32.val x| := by
    rw [abs_of_neg (by have : (0 : ℝ) ≤ m / 2 ^ 18 := by positivity
                       linarith [show -(m : ℝ) / 2 ^ 18 = -(m / 2 ^ 18) by ring])]
    have : (2 : ℝ) ^ (5 : ℤ) = 2 ^ 23 / 2 ^ 18 := by norm_num
    rw [this]
    have : (2 : ℝ) ^ 23 / 2 ^ 18 ≤ m / 2 ^ 18 := div_le_div_of_nonneg_right hm' (by norm_num)
    linarith [show -(m : ℝ) / 2 ^ 18 = -(m / 2 ^ 18) by ring]
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 5 h32
  have e : (2 : ℝ) ^ ((5 : ℤ) - 23) = 1 / 2 ^ 18 := by norm_num
  rw [hn, e] at h ⊢
  have : (n : ℝ) < -m := by
    have := (mul_lt_mul_iff_of_pos_right (by positivity : (0 : ℝ) < 1 / 2 ^ 18)).1
      (h.trans_eq (by ring : -(m : ℝ) / 2 ^ 18 = -m * (1 / 2 ^ 18)))
    exact this
  have : (n : ℝ) ≤ -(m + 1) := by
    have : n < -m := by exact_mod_cast this
    have : n ≤ -(m + 1) := by omega
    exact_mod_cast this
  rw [show -(m + 1 : ℝ) / 2 ^ 18 = -(m + 1) * (1 / 2 ^ 18) by ring]
  exact mul_le_mul_of_nonneg_right this (by norm_num)

/-- Below the upper threshold, `x·log2 10 ≤ 128 - 2^-18`. -/
theorem e10_hi {x : Binary32} (hx : F32.Fin32 x)
    (h : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32)) :
    F32.val x * (Real.log 10 / Real.log 2) ≤ 128 - 1 / 2 ^ 18 := by
  rw [wHiT_spec.2] at h
  have h1 := f32_pred18 hx (m := 10100891) (by norm_num) (by push_cast; exact h)
  obtain ⟨-, l2⟩ := log2_10_lohi
  have hL0 : 0 < Real.log 10 / Real.log 2 := div_pos log10_pos Mathri.Real.log2_pos
  have : ((10100891 - 1 : ℝ) / 2 ^ 18) * (((ln10Hi / Mathri.Real.ln2Lo : ℚ) : ℝ)) ≤
      128 - 1 / 2 ^ 18 := by
    unfold ln10Hi Mathri.Real.ln2Lo; push_cast; norm_num
  push_cast at h1
  by_cases hs : F32.val x ≤ 0
  · nlinarith
  · push Not at hs
    calc F32.val x * (Real.log 10 / Real.log 2)
        ≤ ((10100891 - 1 : ℝ) / 2 ^ 18) * (((ln10Hi / Mathri.Real.ln2Lo : ℚ) : ℝ)) :=
          mul_le_mul h1 l2 hL0.le (by norm_num)
      _ ≤ _ := this

/-- From `128·log10 2` up, `x` is at or above the upper threshold. -/
theorem e10_hi' {x : Binary32} (hx : F32.Fin32 x)
    (h : 128 ≤ F32.val x * (Real.log 10 / Real.log 2)) :
    F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32) ≤ F32.val x := by
  by_contra hc
  push Not at hc
  have := e10_hi hx hc
  linarith only [h, this]

/-- Below the lower threshold, `x·log2 10 < -150`. -/
theorem e10_lo {x : Binary32} (hx : F32.Fin32 x)
    (h : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoT32 : Binary32)) :
    F32.val x * (Real.log 10 / Real.log 2) < -150 := by
  rw [wLoT_spec.2] at h
  have h1 := f32_succ18 hx (m := 11836981) (by norm_num) (by push_cast; linarith only [h])
  obtain ⟨l1, -⟩ := log2_10_lohi
  have hL0 : 0 < ((ln10Lo / Mathri.Real.ln2Hi : ℚ) : ℝ) := by
    unfold ln10Lo Mathri.Real.ln2Hi; push_cast; norm_num
  have : -(11836981 + 1 : ℝ) / 2 ^ 18 * (((ln10Lo / Mathri.Real.ln2Hi : ℚ) : ℝ)) < -150 := by
    unfold ln10Lo Mathri.Real.ln2Hi; push_cast; norm_num
  push_cast at h1
  have hx0 : F32.val x ≤ 0 := by linarith only [h1]
  nlinarith

/-- From the lower threshold up, `x·log2 10 > -150`. -/
theorem e10_lo' {x : Binary32}
    (h : F32.val (ExecFloat.Binary.ofNatBits wLoT32 : Binary32) ≤ F32.val x) :
    -150 < F32.val x * (Real.log 10 / Real.log 2) := by
  rw [wLoT_spec.2] at h
  obtain ⟨-, l2⟩ := log2_10_lohi
  have hL0 : 0 < Real.log 10 / Real.log 2 := div_pos log10_pos Mathri.Real.log2_pos
  have : -150 < (-11836981 : ℝ) / 2 ^ 18 * (((ln10Hi / Mathri.Real.ln2Lo : ℚ) : ℝ)) := by
    unfold ln10Hi Mathri.Real.ln2Lo; push_cast; norm_num
  by_cases hs : 0 ≤ F32.val x
  · nlinarith
  · push Not at hs
    nlinarith

/-- From the upper threshold up, `x·log2 10 ≥ 128`. -/
theorem e10_hi_ge {x : Binary32}
    (h : F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32) ≤ F32.val x) :
    128 ≤ F32.val x * (Real.log 10 / Real.log 2) := by
  rw [wHiT_spec.2] at h
  obtain ⟨l1, -⟩ := log2_10_lohi
  have : (128 : ℝ) ≤ 10100891 / 2 ^ 18 * (((ln10Lo / Mathri.Real.ln2Hi : ℚ) : ℝ)) := by
    unfold ln10Lo Mathri.Real.ln2Hi; push_cast; norm_num
  have hl0 : (0 : ℝ) ≤ ((ln10Lo / Mathri.Real.ln2Hi : ℚ) : ℝ) := by
    unfold ln10Lo Mathri.Real.ln2Hi; push_cast; norm_num
  nlinarith

theorem wLoT_lt_wHiT : F32.val (ExecFloat.Binary.ofNatBits wLoT32 : Binary32) <
    F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32) := by
  rw [wLoT_spec.2, wHiT_spec.2]; norm_num

/-- `2^(-2^-18) ≤ 1 - 2^-21`. -/
theorem two_rpow_m18 : (2 : ℝ) ^ (-(1 / 2 ^ 18 : ℝ)) ≤ 1 - 1 / 2 ^ 21 := by
  by_contra hc
  push Not at hc
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ 18 := ⟨_, rfl⟩
  have hnr : (n : ℝ) = 2 ^ 18 := by rw [hn]; norm_num
  have hp : ((2 : ℝ) ^ (-(1 / 2 ^ 18 : ℝ))) ^ n = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hnr]
    norm_num
  have h1 : (1 + -(1 / 2 ^ 21) : ℝ) ^ n < ((2 : ℝ) ^ (-(1 / 2 ^ 18 : ℝ))) ^ n :=
    pow_lt_pow_left₀ (by rw [← sub_eq_add_neg]; exact hc) (by norm_num) (by rw [hn]; norm_num)
  have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / 2 ^ 21) by norm_num) n
  rw [hp] at h1
  rw [hnr] at h2
  generalize (1 + -(1 / 2 ^ 21 : ℝ)) ^ n = P at h1 h2
  norm_num at h2
  linarith only [h1, h2]

/-- A value within `2^-45` of `2^X`, `X ≤ 128 - 2^-18`, is in binary32's finite range. -/
theorem e10_range45 {X y : ℝ} (hX : X ≤ 128 - 1 / 2 ^ 18)
    (hy : |y - (2 : ℝ) ^ X| ≤ 1 / 2 ^ 45 * (2 : ℝ) ^ X) :
    |y| ≤ (Model.posMaxFinite F32.fmt).toReal := by
  rw [F32.posMax_eq]
  have h1 : (2 : ℝ) ^ X ≤ 2 ^ (128 : ℝ) * (1 - 1 / 2 ^ 21) := by
    calc (2 : ℝ) ^ X ≤ 2 ^ ((128 : ℝ) + -(1 / 2 ^ 18)) := Mathri.Real.two_rpow_le (by linarith only [hX])
      _ = 2 ^ (128 : ℝ) * 2 ^ (-(1 / 2 ^ 18 : ℝ)) := Mathri.Real.two_rpow_add _ _
      _ ≤ 2 ^ (128 : ℝ) * (1 - 1 / 2 ^ 21) :=
          mul_le_mul_of_nonneg_left two_rpow_m18 (by positivity)
  have e : (2 : ℝ) ^ (128 : ℝ) = 2 ^ (128 : ℕ) := by
    rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e] at h1
  have h0 := Mathri.Real.two_rpow_pos X
  have hy1 := (abs_le.1 hy).1
  have hy2 := (abs_le.1 hy).2
  have hy0 : 0 ≤ y := by
    have : 1 / 2 ^ 45 * (2 : ℝ) ^ X ≤ 2 ^ X := by
      have : (1 : ℝ) / 2 ^ 45 ≤ 1 := by norm_num
      nlinarith
    linarith only [hy1, this]
  rw [abs_of_nonneg hy0]
  norm_num at h1 hy2 ⊢
  linarith only [h1, hy2]

/-- `RN(10^x) = 0` from `x·log2 10 ≤ -150` down. -/
theorem roundAt_exp10_tiny {X : ℝ} (h : X * (Real.log 10 / Real.log 2) ≤ -150) :
    Model.roundAt F32.fmt ((10 : ℝ) ^ X) = 0 := by
  rw [exp10_eq_two_rpow]
  exact roundAt_two_rpow_tiny h

end Mathri.Exp10
