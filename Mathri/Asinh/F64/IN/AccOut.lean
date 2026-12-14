/-
The output of the accurate paths of the binary64 `asinh_in`, `acosh_in` and `atanh_in`: `log2_in`'s
truncating output (`Mathri.Log2.l64OutTZ`) on the `T'` of `asinh_cr` (`Mathri.Asinh.asTo`), whose
word is `±RZ(T'/2^256)`.

`outTZ_truncOK`: when `±T'/2^256` is within `(2^-120 + 2^-180)·|Y|` of `Y` and no binary64 lies
within `2^-118·|Y|` of `|Y|` (what the strict axioms give), the word is a strict truncation of `Y`
(`Mathri.F64.TruncOK`). It is `sin_in`'s truncation (`Mathri.Sin.c64z_truncOKSh`) on
`N = ⌊T'/2^(k+32)⌋`, `k = 32` or `0` as `l64OutTZ` chooses, whose word has the same value.
-/
module

public import Mathri.Log2.F64.IN.AccOut
public import Mathri.Sin.F64.IN.AccOut

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 10000 in
/-- One case of the output: `N = ⌊T/2^(k+32)⌋` and the word `c64BitsZ N s + k·2^52`. -/
private theorem outZ_truncOK {T N k : ℕ} {s : Bool} {Y : ℝ} (hk : k ≤ 32) (hN : N = T / 2 ^ (k + 32))
    (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (hYl : 1 / 2 ^ 55 ≤ |Y|)
    (hzY : |(if s then -1 else 1) * ((T : ℝ) / 2 ^ 256) - Y| ≤ |Y| / 2 ^ 120 + |Y| / 2 ^ 180)
    (hfar : ∀ w : Binary64, Fin64 w → |Y| / 2 ^ 118 < abs (val w - |Y|)) :
    Mathri.Log2.c64BitsZ N s + k * 2 ^ 52 < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (Mathri.Log2.c64BitsZ N s + k * 2 ^ 52) : Binary64) Y := by
  obtain ⟨hw, hf, hv, -⟩ := Mathri.Log2.c64BitsZ_spec hlo hhi s hk
  refine ⟨hw, ?_⟩
  set σ : ℝ := if s then -1 else 1 with hσd
  have hσ : |σ| = 1 := by rw [hσd]; split_ifs <;> simp
  have hY0 : 0 < |Y| := lt_of_lt_of_le (by positivity) hYl
  -- `N·2^k/2^224` against `T/2^256`
  have hT1 : N * 2 ^ (k + 32) ≤ T := by rw [hN]; exact Nat.div_mul_le_self _ _
  have hT2 : T < (N + 1) * 2 ^ (k + 32) := by
    rw [hN, add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
  have hT1r : (N : ℝ) * 2 ^ (k + 32) ≤ T := by exact_mod_cast hT1
  have hT2r : (T : ℝ) < (N + 1) * 2 ^ (k + 32) := by exact_mod_cast hT2
  have hpk : (2 : ℝ) ^ ((k : ℤ) - ((0 : ℕ) : ℤ)) = 2 ^ k := by
    rw [Nat.cast_zero, sub_zero, zpow_natCast]
  have e1 : (N : ℝ) / 2 ^ 224 * 2 ^ k = N * 2 ^ (k + 32) / 2 ^ 256 := by
    rw [pow_add]; field_simp
  have hk2 : (2 : ℝ) ^ (k + 32) ≤ 2 ^ 64 := pow_le_pow_right₀ (by norm_num) (by omega)
  have d1 : |(N : ℝ) / 2 ^ 224 * 2 ^ k - T / 2 ^ 256| ≤ 1 / 2 ^ 192 := by
    rw [e1, show (N : ℝ) * 2 ^ (k + 32) / 2 ^ 256 - T / 2 ^ 256 = (N * 2 ^ (k + 32) - T) / 2 ^ 256
      by ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256), div_le_iff₀ (by positivity)]
    rw [abs_le]; constructor <;> nlinarith only [hT1r, hT2r, hk2]
  have hs : |σ * ((N : ℝ) / 2 ^ 224 * (2 : ℝ) ^ ((k : ℤ) - ((0 : ℕ) : ℤ))) - Y| ≤ |Y| / 2 ^ 119 := by
    rw [hpk]
    have e : σ * ((N : ℝ) / 2 ^ 224 * 2 ^ k) - Y =
        σ * ((N : ℝ) / 2 ^ 224 * 2 ^ k - T / 2 ^ 256) + (σ * ((T : ℝ) / 2 ^ 256) - Y) := by ring
    rw [e]
    have k1 := abs_add_le (σ * ((N : ℝ) / 2 ^ 224 * 2 ^ k - T / 2 ^ 256)) (σ * ((T : ℝ) / 2 ^ 256) - Y)
    rw [abs_mul, hσ, one_mul] at k1
    have : (1 : ℝ) / 2 ^ 192 ≤ |Y| / 2 ^ 137 := by
      have := div_le_div_of_nonneg_right hYl (by positivity : (0 : ℝ) ≤ 2 ^ 137)
      refine le_trans (le_of_eq (by norm_num)) this
    linarith only [k1, d1, hzY, this, hY0]
  have hz := Mathri.Sin.c64z_truncOKSh hlo hhi (p := k) (q := 0) (by omega) (by norm_num) (σ := s)
    (s := Y) hs (by linarith only [hY0]) (fun w hw => lt_trans
      (div_lt_div_of_pos_left hY0 (by positivity) (by norm_num)) (hfar w hw))
  obtain ⟨-, -, vz⟩ := Mathri.Sin.c64BitsZSh_spec hlo hhi s (p := k) (q := 0) (by omega) (by norm_num)
  refine truncOK_congr hz hf ?_
  rw [hv, vz, Nat.cast_zero, sub_zero]

set_option maxRecDepth 10000 in
/-- **The truncating output is a strict truncation of `Y`**: from `±T` within
`(2^-120 + 2^-180)·|Y|·2^256` of `Y·2^256` (`2^-55 ≤ |Y| ≤ 1100`), and no binary64 within
`2^-118·|Y|` of `|Y|`. -/
theorem outTZ_truncOK {T : ℕ} {s : Bool} {Y : ℝ} (hY : |Y| ≤ 1100) (hYl : 1 / 2 ^ 55 ≤ |Y|)
    (hD : |(if s then -1 else 1) * (T : ℝ) - Y * 2 ^ 256| ≤
      |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180)
    (hfar : ∀ w : Binary64, Fin64 w → |Y| / 2 ^ 118 < abs (val w - |Y|)) :
    Mathri.Log2.l64OutTZ T s < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (Mathri.Log2.l64OutTZ T s) : Binary64) Y := by
  set σ : ℝ := if s then -1 else 1 with hσd
  have hσ1 : |σ| = 1 := by rw [hσd]; split_ifs <;> simp
  have hY0' := abs_nonneg Y
  -- the range of `T`
  have hTY : |(T : ℝ) - |Y| * 2 ^ 256| ≤ |Y| * 2 ^ 137 := by
    have h1 := abs_abs_sub_abs_le_abs_sub (σ * (T : ℝ)) (Y * 2 ^ 256)
    rw [abs_mul σ, hσ1, one_mul, Nat.abs_cast, abs_mul Y,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)] at h1
    have h3 : |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180 ≤ |Y| * 2 ^ 137 := by
      rw [show |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180 = |Y| * (2 ^ 136 + 2 ^ 76) by ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) hY0'
    exact (h1.trans hD).trans h3
  obtain ⟨t1, t2⟩ := abs_le.1 hTY
  have hYlo : (1 / 2 ^ 55 : ℝ) * (2 ^ 256 - 2 ^ 137) ≤ |Y| * (2 ^ 256 - 2 ^ 137) :=
    mul_le_mul_of_nonneg_right hYl (by norm_num)
  have hTl : 2 ^ 200 ≤ T := by
    have h6 : (2 : ℝ) ^ 200 ≤ 1 / 2 ^ 55 * (2 ^ 256 - 2 ^ 137) := by norm_num
    have : (2 : ℝ) ^ 200 ≤ T := by linarith only [h6, hYlo, t1]
    exact_mod_cast this
  have hTh : T < 2 ^ 267 := by
    have h2 : |Y| * 2 ^ 256 + |Y| * 2 ^ 137 ≤ 1100 * 2 ^ 256 + 1100 * 2 ^ 137 := by
      have := mul_le_mul_of_nonneg_right hY (show (0 : ℝ) ≤ 2 ^ 256 + 2 ^ 137 by positivity)
      linarith only [this]
    have : (T : ℝ) < 2 ^ 267 := by
      have h7 : (1100 : ℝ) * 2 ^ 256 + 1100 * 2 ^ 137 < 2 ^ 267 := by norm_num
      linarith only [t2, h2, h7]
    exact_mod_cast this
  -- `±T/2^256` against `Y`
  have hzY : |σ * ((T : ℝ) / 2 ^ 256) - Y| ≤ |Y| / 2 ^ 120 + |Y| / 2 ^ 180 := by
    rw [show σ * ((T : ℝ) / 2 ^ 256) - Y = (σ * T - Y * 2 ^ 256) / 2 ^ 256 by ring, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256), div_le_iff₀ (by positivity)]
    refine hD.trans (le_of_eq ?_)
    ring
  have hTn : T ≠ 0 := by omega
  unfold Mathri.Log2.l64OutTZ
  simp only [hTn, ↓reduceIte]
  split_ifs with hbig
  · exact outZ_truncOK (k := 32) le_rfl rfl
      (by rw [Nat.le_div_iff_mul_le (by positivity)]; exact le_trans (by norm_num) hbig)
      (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le hTh (by norm_num))
      hYl hzY hfar
  · have := outZ_truncOK (T := T) (k := 0) (s := s) (by norm_num) rfl
      (by rw [Nat.le_div_iff_mul_le (by positivity)]; exact le_trans (by norm_num) hTl)
      (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le (not_le.1 hbig) (by norm_num))
      hYl hzY hfar
    simpa only [zero_mul, add_zero] using this

end Mathri.Asinh
