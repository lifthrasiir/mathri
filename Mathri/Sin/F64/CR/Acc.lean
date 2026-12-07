/-
The accurate path of the correctly rounded binary64 `sin`, on natural numbers: the reduction of
`Mathri.Sin.F64.CR.AccRed` and the kernel of `Mathri.Sin.F64.CR.AccKernel`, within `2^-126·|sin X|` of `sin X`.
-/
import Mathri.Sin.F64.CR.AccKernel

namespace Mathri.Sin

open Mathri.Sin.F64.CR.AccTableData

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The signed value of a kernel result. -/
noncomputable def c64Val (R : ℕ × Bool) : ℝ := (if R.2 then -(R.1 : ℝ) else R.1) / 2 ^ 224

/-- The accurate path on `X = m·2^(e-1075)`. -/
def c64Acc (e m : ℕ) : ℕ × Bool :=
  let R := c64Red e m
  c64Ker R.1 R.2.1 R.2.2

/-- Away from the multiples of `π`, unless the reduced argument is the distance to one:
either `|θ| ≤ (π/2)·|sin X|` or `|sin X| ≥ 1/129`. -/
theorem c64_sin_far {X φ : ℝ} {K : ℤ} (hKφ : X * (128 / Real.pi) = K + φ)
    (hφ : |φ| ≤ 1 / 2 + 1 / 2 ^ 227) :
    |φ * (Real.pi / 128)| ≤ Real.pi / 2 * |Real.sin X| ∨ 1 / 129 ≤ |Real.sin X| := by
  have hp := Real.pi_pos
  obtain ⟨k, hk, -⟩ := sin_ge_dist X
  have hX : X = (K + φ) * (Real.pi / 128) := by
    rw [← hKφ]; field_simp
  have hd : X - k * Real.pi = ((K - 128 * k : ℤ) + φ) * (Real.pi / 128) := by
    rw [hX]; push_cast; ring
  rw [hd] at hk
  by_cases h0 : K - 128 * k = 0
  · left
    rw [h0, Int.cast_zero, zero_add] at hk
    have e : Real.pi / 2 * (2 / Real.pi * |φ * (Real.pi / 128)|) = |φ * (Real.pi / 128)| := by
      field_simp
    have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    linarith
  · right
    have h1 : (1 : ℝ) ≤ |((K - 128 * k : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    have h2 : 1 / 2 - 1 / 2 ^ 227 ≤ |((K - 128 * k : ℤ) : ℝ) + φ| := by
      have := abs_sub_abs_le_abs_sub ((K - 128 * k : ℤ) : ℝ) (-φ)
      rw [sub_neg_eq_add, abs_neg] at this
      linarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 128)] at hk
    have h3 : 2 / Real.pi * ((1 / 2 - 1 / 2 ^ 227) * (Real.pi / 128)) ≤
        2 / Real.pi * (|((K - 128 * k : ℤ) : ℝ) + φ| * (Real.pi / 128)) := by gcongr
    have e : 2 / Real.pi * ((1 / 2 - 1 / 2 ^ 227) * (Real.pi / 128)) = (1 / 2 - 1 / 2 ^ 227) / 64 := by
      field_simp; ring
    have : (1 : ℝ) / 129 ≤ (1 / 2 - 1 / 2 ^ 227) / 64 := by norm_num
    linarith

/-- **The kernel on a reduction**: for `X·128/π = K + φ` with `K ≡ j (mod 256)`, `f` within
`2^-223` of `|φ|` with the sign `neg`, and `|sin X| ≥ 2^-61`, the kernel is within
`2^-126·|sin X|` of `sin X`. -/
theorem c64Ker_near {X : ℝ} {j : ℕ} {neg : Bool} {f : ℕ} {K : ℤ} {φ : ℝ} (hj : j < 256)
    (hK : K % 256 = j) (hKφ : X * (128 / Real.pi) = K + φ) (hφ : |φ| ≤ 1 / 2 + 1 / 2 ^ 227)
    (hfφ : |(if neg then -(f : ℝ) else f) / 2 ^ 224 - φ| ≤ 1 / 2 ^ 223)
    (hlo : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    |c64Val (c64Ker j neg f) - Real.sin X| ≤ |Real.sin X| / 2 ^ 126 := by
  have hker := c64Ker_spec hj hφ hfφ
  have hp := Real.pi_pos
  have hp2 := Real.pi_lt_d2
  set θ := φ * (Real.pi / 128) with hθ
  -- `sin X = sin(jπ/128 + θ)`
  have hsX : Real.sin X = Real.sin (j * Real.pi / 128 + θ) := by
    have hKj : (K : ℝ) = j + ((K / 256 : ℤ) : ℝ) * 256 := by
      have h := Int.emod_add_ediv_mul K 256
      rw [hK] at h
      have h' : ((K : ℤ) : ℝ) = (((j : ℕ) : ℤ) : ℝ) + ((K / 256 * 256 : ℤ) : ℝ) := by
        rw [← Int.cast_add, h]
      rw [h']; push_cast; ring
    have hX' : X = j * Real.pi / 128 + θ + ((K / 256 : ℤ) : ℝ) * (2 * Real.pi) := by
      have : X = X * (128 / Real.pi) * (Real.pi / 128) := by field_simp
      rw [this, hKφ, hKj, hθ]; ring
    rw [hX', Real.sin_add_int_mul_two_pi]
  rw [← hsX] at hker
  refine (show |c64Val (c64Ker j neg f) - Real.sin X| ≤ _ from hker).trans ?_
  set s := |Real.sin X|
  have hθ1 : |θ| ≤ 1 / 81 := by
    rw [hθ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 128)]
    calc |φ| * (Real.pi / 128) ≤ (1 / 2 + 1 / 2 ^ 227) * (3.15 / 128) :=
          mul_le_mul hφ (by linarith) (by positivity) (by positivity)
      _ ≤ 1 / 81 := by norm_num
  have hsa : |Real.sin (j * Real.pi / 128)| ≤ s + |θ| := by
    have h := Real.abs_sin_sub_sin_le (j * Real.pi / 128) (j * Real.pi / 128 + θ)
    rw [← hsX, show (j : ℝ) * Real.pi / 128 - (j * Real.pi / 128 + θ) = -θ by ring, abs_neg] at h
    have := abs_sub_abs_le_abs_sub (Real.sin (j * Real.pi / 128)) (Real.sin X)
    linarith
  rcases c64_sin_far hKφ hφ with hc | hc
  · -- near a multiple of `π`: everything scales with `|sin X|`
    have hs0 : 0 ≤ s := abs_nonneg _
    have hθs : |θ| ≤ 2 * s :=
      hc.trans (mul_le_mul_of_nonneg_right (by linarith : Real.pi / 2 ≤ 2) hs0)
    have h217 : (1 : ℝ) / 2 ^ 217 ≤ s / 2 ^ 156 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 : ℝ) / 2 ^ 61 * 2 ^ 217 ≤ s * 2 ^ 217 := by gcongr
      have e : (1 : ℝ) / 2 ^ 61 * 2 ^ 217 = 1 * 2 ^ 156 := by norm_num
      linarith
    have h145 : |Real.sin (j * Real.pi / 128)| / 2 ^ 145 ≤ 3 * s / 2 ^ 145 := by gcongr; linarith
    have h128 : |θ| / 2 ^ 128 ≤ 2 * s / 2 ^ 128 := by gcongr
    have : s / 2 ^ 156 + 3 * s / 2 ^ 145 + 2 * s / 2 ^ 128 ≤ s / 2 ^ 126 := by
      have : (1 : ℝ) / 2 ^ 156 + 3 / 2 ^ 145 + 2 / 2 ^ 128 ≤ 1 / 2 ^ 126 := by norm_num
      have := mul_le_mul_of_nonneg_left this hs0
      linarith [show s / 2 ^ 156 + 3 * s / 2 ^ 145 + 2 * s / 2 ^ 128 =
        s * (1 / 2 ^ 156 + 3 / 2 ^ 145 + 2 / 2 ^ 128) by ring, show s / 2 ^ 126 = s * (1 / 2 ^ 126) by ring]
    linarith
  · -- away from the multiples of `π`: the absolute error is small enough
    have h1 : |Real.sin (j * Real.pi / 128)| ≤ 1 := Real.abs_sin_le_one _
    have h145 : |Real.sin (j * Real.pi / 128)| / 2 ^ 145 ≤ 1 / 2 ^ 145 := by gcongr
    have h128 : |θ| / 2 ^ 128 ≤ 1 / 81 / 2 ^ 128 := by gcongr
    have h126 : 1 / 129 / 2 ^ 126 ≤ s / 2 ^ 126 := by gcongr
    have : (1 : ℝ) / 2 ^ 217 + 1 / 2 ^ 145 + 1 / 81 / 2 ^ 128 ≤ 1 / 129 / 2 ^ 126 := by norm_num
    linarith

/-- **The accurate path**: for `X = m·2^(e-1075)` with `|sin X| ≥ 2^-61`, the result is within
`2^-126·|sin X|` of `sin X`. -/
theorem c64Acc_spec {X : ℝ} {e m : ℕ} (hm : m < 2 ^ 53)
    (hX : X * 128 * 2 ^ (2046 - e) * 2 ^ 280 = m * 2 ^ 1258) (hlo : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    |c64Val (c64Acc e m) - Real.sin X| ≤ |Real.sin X| / 2 ^ 126 := by
  obtain ⟨hj, -, K, hK, φ, hKφ, hφ, hfφ⟩ := c64Red_spec hm hX
  exact c64Ker_near hj hK hKφ hφ hfφ hlo

end Mathri.Sin
