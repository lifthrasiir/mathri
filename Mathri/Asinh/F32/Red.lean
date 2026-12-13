/-
The arguments `u` of `L(u) ≈ log(1 + u)` in the binary32 `asinh`, `acosh` and `atanh` kernels
(`Mathri.Asinh.asinhKerF` and the like), computed in binary64: each is finite, within
`[2^-200, 2^130]`, and `log(1 + u)` is within a few `2^-53` of the function, relatively:

    asinh:  u = a + a²/(1 + √(1 + a²))           |log(1 + u) - asinh a|   ≤ 4·2^-53·asinh a
    acosh:  u = t + √(t·(t + 2)),  t = x - 1     |log(1 + u) - acosh x|   ≤ 6·2^-53·acosh x
    atanh:  u = (a + a)/(1 - a)                  |log(1 + u) - 2·atanh a| ≤ 3·2^-53·2·atanh a

Each rounding is relative within `v = 2^-53 + 2^-500` (every operand is above `2^-500`, so the
absolute `η` is absorbed), and the relative errors add up through the chains (`rn_step`,
`sqrt_step`, `mul_step`, `div_step`) to `3.54·v`, `4.04·v` and `2.02·v`; `log_step` turns a
relative error `δ` of `u` into `δ·(1 + 2δ)` of `log(1 + u)`. `x - 1` is exact up to `x = 2`
(Sterbenz), `a + a` always, and `1 - a` from `a = 1/2` on.
-/
module

public import Mathri.Asinh.F32.Fn
public import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-! ## Relative errors in reals -/

section Rel

variable {v : ℝ}

theorem rel_bounds {z Z k : ℝ} (hZ : 0 ≤ Z) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2 ^ 50) (hk : k ≤ 16)
    (h : |z - Z| ≤ k * v * Z) : Z / 2 ≤ z ∧ z ≤ (1 + 1 / 2 ^ 40) * Z := by
  have hkv : k * v ≤ 16 * (1 / 2 ^ 50) := mul_le_mul hk hv hv0 (by norm_num)
  have h2 : k * v * Z ≤ 16 * (1 / 2 ^ 50) * Z := mul_le_mul_of_nonneg_right hkv hZ
  obtain ⟨h3, h4⟩ := abs_le.1 h
  constructor <;> linarith only [h2, h3, h4, hZ]

/-- One rounding after a relative error `k·v`. -/
theorem rn_step {z Z y k k' : ℝ} (hZ : 0 ≤ Z) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2 ^ 50) (hk : k ≤ 16)
    (hkk : k + 1 + 1 / 2 ^ 30 ≤ k') (hz : |z - Z| ≤ k * v * Z)
    (hy : |y - z| ≤ v * |z|) : |y - Z| ≤ k' * v * Z := by
  obtain ⟨hz1, hz2⟩ := rel_bounds hZ hv0 hv hk hz
  have e1 : v * |z| ≤ v * ((1 + 1 / 2 ^ 40) * Z) :=
    mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith only [hz1, hZ])]; exact hz2) hv0
  have e2 : (k + 1 + 1 / 2 ^ 40) * (v * Z) ≤ k' * (v * Z) :=
    mul_le_mul_of_nonneg_right (by linarith only [hkk]) (mul_nonneg hv0 hZ)
  have e3 := abs_sub_le y z Z
  linarith only [e1, e2, e3, hy, hz]

/-- A square root halves a relative error. -/
theorem sqrt_step {s S k k' : ℝ} (hS : 0 ≤ S) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2 ^ 50) (hk0 : 0 ≤ k)
    (hk : k ≤ 16) (hkk : k / 2 + 1 / 2 ^ 30 ≤ k') (hs : |s - S| ≤ k * v * S) :
    |√s - √S| ≤ k' * v * √S := by
  have hc : k * v ≤ 16 * (1 / 2 ^ 50) := mul_le_mul hk hv hv0 (by norm_num)
  have hc0 : 0 ≤ k * v := mul_nonneg hk0 hv0
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have hs0 : (1 - k * v) * S ≤ s := by linarith only [h1]
  have hs0' : 0 ≤ s := le_trans (mul_nonneg (by linarith only [hc]) hS) hs0
  have hB0 : 0 ≤ √S := Real.sqrt_nonneg _
  have hA0 : 0 ≤ √s := Real.sqrt_nonneg _
  have hBB : √S * √S = S := Real.mul_self_sqrt hS
  have hAA : √s * √s = s := Real.mul_self_sqrt hs0'
  have hA : (1 - k * v) * √S ≤ √s := by
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    have e : (1 - k * v) * ((1 - k * v) * S) ≤ 1 * ((1 - k * v) * S) :=
      mul_le_mul_of_nonneg_right (by linarith only [hc0]) (mul_nonneg (by linarith only [hc]) hS)
    calc ((1 - k * v) * √S) ^ 2 = (1 - k * v) * ((1 - k * v) * (√S * √S)) := by ring
      _ ≤ s := by rw [hBB]; linarith only [e, hs0]
  set E := |√s - √S| with hE
  have key : E * (√s + √S) = |s - S| := by
    have e : (√s - √S) * (√s + √S) = s - S := by linear_combination hAA - hBB
    rw [hE, ← abs_of_nonneg (add_nonneg hA0 hB0), ← abs_mul, e]
  -- `E·(2 - kv) ≤ kv·√S`
  have hE1 : E * (2 - k * v) ≤ k * v * √S := by
    rcases hB0.lt_or_eq with hBp | hB
    · have e1 : E * ((2 - k * v) * √S) ≤ E * (√s + √S) :=
        mul_le_mul_of_nonneg_left (by linarith only [hA]) (abs_nonneg _)
      have e2 : k * v * √S * √S = k * v * S := by rw [mul_assoc, hBB]
      have e3 : E * (2 - k * v) * √S ≤ k * v * √S * √S := by linarith only [e1, e2, key, hs]
      exact le_of_mul_le_mul_right e3 hBp
    · have hS0 : S = 0 := by rw [← hBB, ← hB]; ring
      rw [hS0] at hs
      have hs00 : s = 0 := by simpa using hs
      rw [hE, hs00, hS0, Real.sqrt_zero]; simp
  have hEc : E ≤ k * v * √S := by
    have : E * 1 ≤ E * (2 - k * v) :=
      mul_le_mul_of_nonneg_left (by linarith only [hc]) (abs_nonneg _)
    linarith only [this, hE1]
  have e4 : E * (k * v) ≤ k * v * √S * (k * v) := mul_le_mul_of_nonneg_right hEc hc0
  have e5 : k * v * √S * (k * v) ≤ k * v * √S * (16 * (1 / 2 ^ 50)) :=
    mul_le_mul_of_nonneg_left hc (mul_nonneg hc0 hB0)
  have e6 : k * (v * √S) ≤ 16 * (v * √S) := mul_le_mul_of_nonneg_right hk (mul_nonneg hv0 hB0)
  have e7 : (k / 2 + 1 / 2 ^ 30) * (v * √S) ≤ k' * (v * √S) :=
    mul_le_mul_of_nonneg_right hkk (mul_nonneg hv0 hB0)
  linarith only [hE1, e4, e5, e6, e7, mul_nonneg hv0 hB0]

/-- A product of two values with relative errors `k₁·v` and `k₂·v`. -/
theorem mul_step {t T c C k1 k2 k' : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hv0 : 0 ≤ v)
    (hv : v ≤ 1 / 2 ^ 50) (hk1 : 0 ≤ k1) (hk1' : k1 ≤ 16) (hk2' : k2 ≤ 16)
    (hkk : k1 + k2 + 1 / 2 ^ 30 ≤ k') (ht : |t - T| ≤ k1 * v * T) (hc : |c - C| ≤ k2 * v * C) :
    |t * c - T * C| ≤ k' * v * (T * C) := by
  obtain ⟨hc1, hc2⟩ := rel_bounds hC hv0 hv hk2' hc
  have hc0 : 0 ≤ c := by linarith only [hc1, hC]
  have e1 : |t - T| * |c| ≤ k1 * v * T * ((1 + 1 / 2 ^ 40) * C) :=
    mul_le_mul ht (by rw [abs_of_nonneg hc0]; exact hc2) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hk1 hv0) hT)
  have e2 : |T| * |c - C| ≤ T * (k2 * v * C) := by
    rw [abs_of_nonneg hT]; exact mul_le_mul_of_nonneg_left hc hT
  have e3 : |t * c - T * C| ≤ |t - T| * |c| + |T| * |c - C| := by
    rw [← abs_mul, ← abs_mul]
    calc |t * c - T * C| = |(t - T) * c + T * (c - C)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have e4 : k1 * (v * (T * C)) ≤ 16 * (v * (T * C)) :=
    mul_le_mul_of_nonneg_right hk1' (mul_nonneg hv0 (mul_nonneg hT hC))
  have e5 : (k1 + k2 + 1 / 2 ^ 30) * (v * (T * C)) ≤ k' * (v * (T * C)) :=
    mul_le_mul_of_nonneg_right hkk (mul_nonneg hv0 (mul_nonneg hT hC))
  linarith only [e1, e2, e3, e4, e5, mul_nonneg hv0 (mul_nonneg hT hC)]

/-- A quotient of two values with relative errors `k₁·v` and `k₂·v`. -/
theorem div_step {p P d D k1 k2 k' : ℝ} (hP : 0 ≤ P) (hD : 0 < D) (hv0 : 0 ≤ v)
    (hv : v ≤ 1 / 2 ^ 50) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hk2' : k2 ≤ 16) (hk' : k' ≤ 16)
    (hkk : k1 + k2 + 1 / 2 ^ 30 ≤ k') (hp : |p - P| ≤ k1 * v * P) (hd : |d - D| ≤ k2 * v * D) :
    |p / d - P / D| ≤ k' * v * (P / D) := by
  obtain ⟨hd1, -⟩ := rel_bounds hD.le hv0 hv hk2' hd
  have hd0 : 0 < d := by linarith only [hd1, hD]
  have hQ0 : 0 ≤ P / D := div_nonneg hP hD.le
  have hQD : P / D * D = P := div_mul_cancel₀ P hD.ne'
  have hsplit : p / d - P / D = ((p - P) - P / D * (d - D)) / d := by
    field_simp; ring
  have e1 : |P / D * (d - D)| ≤ k2 * v * P := by
    rw [abs_mul, abs_of_nonneg hQ0]
    calc P / D * |d - D| ≤ P / D * (k2 * v * D) := mul_le_mul_of_nonneg_left hd hQ0
      _ = k2 * v * (P / D * D) := by ring
      _ = k2 * v * P := by rw [hQD]
  have e2 := abs_sub (p - P) (P / D * (d - D))
  rw [hsplit, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  -- `k'·v·Q·d ≥ k'·v·Q·D·(1 - k₂v) = k'·v·P - k'k₂v²P`
  obtain ⟨hd2, -⟩ := abs_le.1 hd
  have hk'0 : 0 ≤ k' := by linarith only [hk1, hk2, hkk]
  have e3 : k' * v * (P / D) * (D - k2 * v * D) ≤ k' * v * (P / D) * d :=
    mul_le_mul_of_nonneg_left (by linarith only [hd2]) (mul_nonneg (mul_nonneg hk'0 hv0) hQ0)
  have e4 : k' * v * (P / D) * (D - k2 * v * D) = k' * v * P - k' * k2 * v * v * P := by
    have : k' * v * (P / D) * (D - k2 * v * D)
        = k' * v * (P / D * D) - k' * k2 * v * v * (P / D * D) := by ring
    rw [this, hQD]
  have e5 : k' * k2 ≤ 16 * 16 := mul_le_mul hk' hk2' hk2 (by norm_num)
  have e6 : k' * k2 * v ≤ 16 * 16 * (1 / 2 ^ 50) := mul_le_mul e5 hv hv0 (by norm_num)
  have e7 : k' * k2 * v * (v * P) ≤ 16 * 16 * (1 / 2 ^ 50) * (v * P) :=
    mul_le_mul_of_nonneg_right e6 (mul_nonneg hv0 hP)
  have e8 : (k1 + k2 + 1 / 2 ^ 30) * (v * P) ≤ k' * (v * P) :=
    mul_le_mul_of_nonneg_right hkk (mul_nonneg hv0 hP)
  linarith only [e1, e2, e3, e4, e7, e8, hp, mul_nonneg hv0 hP]

/-- A relative error `δ` of `w ≈ U` is a relative error `δ·(1 + 2δ)` of `log(1 + w)`. -/
theorem log_step {w U δ : ℝ} (hU : 0 < U) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (h : |w - U| ≤ δ * U) :
    |Real.log (1 + w) - Real.log (1 + U)| ≤ δ * (1 + 2 * δ) * Real.log (1 + U) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hδU : δ * U ≤ U / 4 := by
    have := mul_le_mul_of_nonneg_right hδ hU.le; linarith only [this]
  have hw : 0 < 1 + w := by linarith only [h1, hδU, hU]
  have hU1 : 0 < 1 + U := by linarith only [hU]
  -- `U/(1 + U) ≤ log(1 + U)`
  have hm : U / (1 + U) ≤ Real.log (1 + U) := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hU1)
    rw [Real.log_inv] at this
    have e : U / (1 + U) = 1 - (1 + U)⁻¹ := by field_simp; ring
    linarith only [this, e]
  have hm0 : 0 ≤ U / (1 + U) := div_nonneg hU.le hU1.le
  have hk : 0 ≤ δ * (1 + 2 * δ) := by positivity
  have hfin : δ * (1 + 2 * δ) * (U / (1 + U)) ≤ δ * (1 + 2 * δ) * Real.log (1 + U) :=
    mul_le_mul_of_nonneg_left hm hk
  rw [abs_le]; constructor
  · -- `log(1 + U) - log(1 + w) ≤ (U - w)/(1 + w) ≤ δU/(1 + w)`
    have e1 := Real.log_le_sub_one_of_pos (div_pos hU1 hw)
    rw [Real.log_div hU1.ne' hw.ne'] at e1
    have e2 : (1 + U) / (1 + w) - 1 = (U - w) / (1 + w) := by field_simp; ring
    have e3 : (U - w) / (1 + w) ≤ δ * (1 + 2 * δ) * (U / (1 + U)) := by
      rw [div_le_iff₀ hw]
      have f1 : 2 * δ * (U - δ * U) ≤ 2 * δ * w := mul_le_mul_of_nonneg_left (by linarith only [h1])
        (by linarith only [hδ0])
      have f2 : δ * (δ * U) ≤ δ * (U / 4) := mul_le_mul_of_nonneg_left hδU hδ0
      have f3 : 1 + U ≤ (1 + 2 * δ) * (1 + w) := by
        nlinarith only [f1, f2, h1, hδ0, hU]
      have f4 : δ * U * (1 + U) ≤ δ * U * ((1 + 2 * δ) * (1 + w)) :=
        mul_le_mul_of_nonneg_left f3 (mul_nonneg hδ0 hU.le)
      have f5 : δ * (1 + 2 * δ) * (U / (1 + U)) * (1 + w) * (1 + U)
          = δ * U * ((1 + 2 * δ) * (1 + w)) := by field_simp
      have f6 : U - w ≤ δ * U := by linarith only [h1]
      have f7 : 0 < 1 + U := hU1
      by_contra hc; push Not at hc
      have := mul_lt_mul_of_pos_right hc f7
      nlinarith only [this, f4, f5, f6, f7]
    linarith only [e1, e2, e3, hfin]
  · -- `log(1 + w) - log(1 + U) ≤ (w - U)/(1 + U) ≤ δU/(1 + U)`
    have e1 := Real.log_le_sub_one_of_pos (div_pos hw hU1)
    rw [Real.log_div hw.ne' hU1.ne'] at e1
    have e2 : (1 + w) / (1 + U) - 1 = (w - U) / (1 + U) := by field_simp; ring
    have e3 : (w - U) / (1 + U) ≤ δ * (U / (1 + U)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h2 hU1.le
    have e4 : δ * 1 * (U / (1 + U)) ≤ δ * (1 + 2 * δ) * (U / (1 + U)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hδ0]) hδ0) hm0
    linarith only [e1, e2, e3, e4, hfin]

end Rel

/-! ## Binary64 roundings as relative errors -/

/-- The relative bound of one rounding, `η` absorbed above `2^-500`. -/
local notation "vv" => (1 / 2 ^ 53 + 1 / 2 ^ 500 : ℝ)

private theorem vv_nonneg : (0 : ℝ) ≤ vv := by norm_num
private theorem vv_le : vv ≤ 1 / 2 ^ 50 := by norm_num

private theorem rn_rel (z : ℝ) (hz : 1 / 2 ^ 500 ≤ |z|) : |Model.roundAt fmt z - z| ≤ vv * |z| := by
  have h := roundAt_err z
  have hη : η ≤ 1 / 2 ^ 1000 := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have e : 1 / 2 ^ 500 * (1 / 2 ^ 500) ≤ 1 / 2 ^ 500 * |z| :=
    mul_le_mul_of_nonneg_left hz (by norm_num)
  rw [hu] at h
  linarith only [h, hη, e]

private theorem rn_rel' {z : ℝ} (hz : 1 / 2 ^ 500 ≤ z) : |Model.roundAt fmt z - z| ≤ vv * |z| :=
  rn_rel z (by rwa [abs_of_nonneg (le_trans (by norm_num) hz)])

private theorem big_le : (2 : ℝ) ^ 300 ≤ 2 ^ (1023 : ℤ) := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem wOne_spec : Fin64 (f64w wOne) ∧ val (f64w wOne) = 1 := by
  have := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  push_cast at this; exact this

theorem wTwo_spec : Fin64 (f64w wTwo) ∧ val (f64w wTwo) = 2 := by
  have := of_decodes (w := wTwo) (q := 2) (by decide +kernel)
  push_cast at this; exact this

theorem roundAt_int (n : ℤ) (hn : |n| < 2 ^ 53) : Model.roundAt fmt (n : ℝ) = n :=
  roundAt_of_onGrid (onGrid_int n hn)

private theorem roundAt_zero : Model.roundAt fmt 0 = 0 := by simp
private theorem roundAt_one : Model.roundAt fmt 1 = 1 := by simp
private theorem roundAt_two : Model.roundAt fmt 2 = 2 := by simpa using roundAt_int 2 (by norm_num)

private theorem p300 :
    (2 : ℝ) ^ 256 ≤ 2 ^ 300 ∧ (2 : ℝ) ^ 128 ≤ 2 ^ 300 ∧ (2 : ℝ) ^ 130 ≤ 2 ^ 300 := by
  norm_num

/-! ## `asinh` -/

theorem sqrt_facts {A : ℝ} (hA : 0 ≤ A) :
    1 ≤ √(1 + A ^ 2) ∧ √(1 + A ^ 2) ≤ 1 + A ∧ A ≤ √(1 + A ^ 2) := by
  refine ⟨(Real.le_sqrt zero_le_one (by positivity)).2 (by linarith only [sq_nonneg A]),
    (Real.sqrt_le_left (by linarith only [hA])).2 (by linarith only [hA, sq_nonneg A]),
    (Real.le_sqrt hA (by positivity)).2 (by linarith only)⟩

/-- `a·a` within `v`, and `1 + √(1 + a·a)` within `3.03·v`. -/
private theorem asinh_d {a : Binary64} (ha : Fin64 a) (ha0 : 1 / 2 ^ 149 ≤ val a) (ha1 : val a < 2 ^ 128) :
    Fin64 (a * a) ∧ |val (a * a) - val a ^ 2| ≤ 1 * vv * val a ^ 2 ∧
      Fin64 (f64w wOne + ExecFloat.Binary.sqrt (f64w wOne + a * a)) ∧
      |val (f64w wOne + ExecFloat.Binary.sqrt (f64w wOne + a * a)) - (1 + √(1 + val a ^ 2))| ≤
        303 / 100 * vv * (1 + √(1 + val a ^ 2)) := by
  obtain ⟨f1, v1⟩ := wOne_spec
  have hv0 := vv_nonneg
  have hv := vv_le
  have hA0 : 0 ≤ val a := le_trans (by norm_num) ha0
  have hAl : 1 / 2 ^ 298 ≤ val a ^ 2 :=
    calc (1 : ℝ) / 2 ^ 298 = (1 / 2 ^ 149) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) ha0 2
  have hAu : val a ^ 2 ≤ 2 ^ 256 :=
    calc val a ^ 2 ≤ (2 ^ 128) ^ 2 := pow_le_pow_left₀ hA0 ha1.le 2
      _ = 2 ^ 256 := by norm_num
  obtain ⟨R1, RA, -⟩ := sqrt_facts hA0
  have hb := big_le
  have hp3 := p300
  set A := val a with hA
  -- `p = a·a`
  have hsq : A * A = A ^ 2 := (sq A).symm
  have fp : Fin64 (a * a) := mul_fin ha ha (by
    rw [hsq, abs_of_nonneg (by positivity)]; linarith only [hAu, hb, hp3.1])
  have hp : |val (a * a) - A ^ 2| ≤ 1 * vv * A ^ 2 := by
    rw [mul_val fp, hsq, one_mul]
    have := rn_rel' (z := A ^ 2) (by linarith only [hAl])
    rw [abs_of_nonneg (sq_nonneg A)] at this
    linarith only [this]
  obtain ⟨hp1, hp2⟩ := rel_bounds (sq_nonneg A) hv0 hv (by norm_num) hp
  refine ⟨fp, hp, ?_⟩
  -- `s = 1 + p`
  have fs : Fin64 (f64w wOne + a * a) := add_fin f1 fp (by
    rw [v1, abs_of_nonneg (by linarith only [hp1, sq_nonneg A])]
    linarith only [hp2, hAu, hb, hp3.1])
  have hs : |val (f64w wOne + a * a) - (1 + A ^ 2)| ≤ 201 / 100 * vv * (1 + A ^ 2) := by
    rw [add_val fs, v1]
    refine rn_step (k := 1) (by positivity) hv0 hv (by norm_num) (by norm_num) ?_
      (rn_rel' (by linarith only [hp1, sq_nonneg A]))
    have e : 1 * vv * A ^ 2 ≤ 1 * vv * (1 + A ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
    rw [show 1 + val (a * a) - (1 + A ^ 2) = val (a * a) - A ^ 2 by ring]
    linarith only [hp, e]
  obtain ⟨hs1, -⟩ := rel_bounds (by positivity) hv0 hv (by norm_num) hs
  -- `r = √s`
  set R := √(1 + A ^ 2) with hR
  have hs0 : 0 ≤ val (f64w wOne + a * a) := by linarith only [hs1, sq_nonneg A]
  have fr := sqrt_fin fs hs0
  have hq := sqrt_step (k' := 101 / 100) (by positivity) hv0 hv (by norm_num) (by norm_num)
    (by norm_num) hs
  rw [← hR] at hq
  obtain ⟨hq1, -⟩ := rel_bounds (by linarith only [R1]) hv0 hv (by norm_num) hq
  have hr : |val (ExecFloat.Binary.sqrt (f64w wOne + a * a)) - R| ≤ 202 / 100 * vv * R := by
    rw [sqrt_val fs hs0]
    exact rn_step (by linarith only [R1]) hv0 hv (by norm_num) (by norm_num) hq
      (rn_rel' (by linarith only [hq1, R1]))
  obtain ⟨hr1, hr2⟩ := rel_bounds (by linarith only [R1]) hv0 hv (by norm_num) hr
  -- `d = 1 + r`
  have fd : Fin64 (f64w wOne + ExecFloat.Binary.sqrt (f64w wOne + a * a)) := add_fin f1 fr (by
    rw [v1, abs_of_nonneg (by linarith only [hr1, R1])]
    linarith only [hr2, RA, ha1, hb, hp3.2.1])
  refine ⟨fd, ?_⟩
  rw [add_val fd, v1]
  refine rn_step (k := 202 / 100) (by linarith only [R1]) hv0 hv (by norm_num)
    (by norm_num) ?_ (rn_rel' (by linarith only [hr1, R1]))
  have e : 202 / 100 * vv * R ≤ 202 / 100 * vv * (1 + R) :=
    mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
  rw [show 1 + val (ExecFloat.Binary.sqrt (f64w wOne + a * a)) - (1 + R)
    = val (ExecFloat.Binary.sqrt (f64w wOne + a * a)) - R by ring]
  linarith only [hr, e]

/-- `q = p/d` within `5.05·v` of `a²/(1 + √(1 + a²))`. -/
private theorem asinh_q {p d : Binary64} {A R : ℝ} (ha0 : 1 / 2 ^ 149 ≤ A) (ha1 : A < 2 ^ 128)
    (hR1 : 1 ≤ R) (hRA : R ≤ 1 + A) (fp : Fin64 p) (hp : |val p - A ^ 2| ≤ 1 * vv * A ^ 2)
    (fd : Fin64 d) (hd : |val d - (1 + R)| ≤ 303 / 100 * vv * (1 + R)) :
    Fin64 (p / d) ∧ |val (p / d) - A ^ 2 / (1 + R)| ≤ 505 / 100 * vv * (A ^ 2 / (1 + R)) := by
  have hv0 := vv_nonneg
  have hv := vv_le
  have hA0 : 0 ≤ A := le_trans (by norm_num) ha0
  have hAl : 1 / 2 ^ 298 ≤ A ^ 2 :=
    calc (1 : ℝ) / 2 ^ 298 = (1 / 2 ^ 149) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) ha0 2
  have hAu : A ^ 2 ≤ 2 ^ 256 :=
    calc A ^ 2 ≤ (2 ^ 128) ^ 2 := pow_le_pow_left₀ hA0 ha1.le 2
      _ = 2 ^ 256 := by norm_num
  have hD : 0 < 1 + R := by linarith only [hR1]
  have hpd := div_step (k1 := 1) (k2 := 303 / 100) (k' := 404 / 100) (sq_nonneg A) hD hv0 hv
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp hd
  have hQu : A ^ 2 / (1 + R) ≤ A ^ 2 := by
    rw [div_le_iff₀ hD]; nlinarith only [hR1, sq_nonneg A]
  have hQl : 1 / 2 ^ 427 ≤ A ^ 2 / (1 + R) := by
    rw [le_div_iff₀ hD]
    have : 1 + R ≤ 2 ^ 129 := by linarith only [hRA, ha1]
    have e := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 427)
    linarith only [e, hAl]
  obtain ⟨z1, z2⟩ := rel_bounds (by linarith only [hQl]) hv0 hv (by norm_num) hpd
  obtain ⟨d1, -⟩ := rel_bounds hD.le hv0 hv (by norm_num) hd
  have fq : Fin64 (p / d) := div_fin fp fd (by linarith only [d1, hD]) (by
    rw [abs_of_nonneg (by linarith only [z1, hQl])]
    linarith only [z2, hQu, hAu, big_le, p300.1])
  refine ⟨fq, ?_⟩
  rw [div_val fd fq]
  exact rn_step (by linarith only [hQl]) hv0 hv (by norm_num) (by norm_num) hpd
    (rn_rel' (by linarith only [z1, hQl]))

theorem asinhArg_spec {a : Binary64} (ha : Fin64 a) (ha0 : 1 / 2 ^ 149 ≤ val a)
    (ha1 : val a < 2 ^ 128) :
    let w := a + (a * a) / (f64w wOne + ExecFloat.Binary.sqrt (f64w wOne + a * a))
    Fin64 w ∧ 1 / 2 ^ 200 ≤ val w ∧ val w ≤ 2 ^ 130 ∧
      |Real.log (1 + val w) - Real.arsinh (val a)| ≤ 4 / 2 ^ 53 * Real.arsinh (val a) := by
  intro w
  have hv0 := vv_nonneg
  have hv := vv_le
  have hA0 : 0 ≤ val a := le_trans (by norm_num) ha0
  obtain ⟨fp, hp, fd, hd⟩ := asinh_d ha ha0 ha1
  obtain ⟨R1, RA, AR⟩ := sqrt_facts hA0
  obtain ⟨fq, hq⟩ := asinh_q ha0 ha1 R1 RA fp hp fd hd
  set A := val a with hA
  set R := √(1 + A ^ 2) with hR
  set Q := A ^ 2 / (1 + R) with hQ
  have hD : 0 < 1 + R := by linarith only [R1]
  have hQ0 : 0 ≤ Q := div_nonneg (sq_nonneg A) hD.le
  have hQA : Q ≤ A := by
    rw [hQ, div_le_iff₀ hD]; nlinarith only [AR, hA0]
  have hQR : 1 + (A + Q) = A + R := by
    have hR2 : R ^ 2 = 1 + A ^ 2 := Real.sq_sqrt (by positivity)
    have : Q = R - 1 := by rw [hQ, div_eq_iff hD.ne']; linear_combination -hR2
    rw [this]; ring
  obtain ⟨q1, q2⟩ := rel_bounds hQ0 hv0 hv (by norm_num) hq
  have fw : Fin64 w := add_fin ha fq (by
    rw [abs_of_nonneg (by linarith only [q1, hQ0, hA0])]
    linarith only [q2, hQA, ha1, big_le, p300.2.1])
  have hw : |val w - (A + Q)| ≤ 354 / 100 * vv * (A + Q) := by
    show |val (a + (a * a) / (f64w wOne + ExecFloat.Binary.sqrt (f64w wOne + a * a))) - _| ≤ _
    rw [add_val fw]
    refine rn_step (k := 253 / 100) (by linarith only [hQ0, hA0]) hv0 hv (by norm_num)
      (by norm_num) ?_ (rn_rel' (by linarith only [q1, hQ0, ha0]))
    have e : vv * Q ≤ vv * A := mul_le_mul_of_nonneg_left hQA hv0
    rw [show A + val (a * a / (f64w wOne + ExecFloat.Binary.sqrt (f64w wOne + a * a))) - (A + Q)
      = val (a * a / (f64w wOne + ExecFloat.Binary.sqrt (f64w wOne + a * a))) - Q by ring]
    linarith only [hq, e, mul_nonneg hv0 hQ0]
  obtain ⟨w1, w2⟩ := rel_bounds (by linarith only [hQ0, hA0]) hv0 hv (by norm_num) hw
  refine ⟨fw, by linarith only [w1, hQ0, ha0], by linarith only [w2, hQA, ha1, hQ0], ?_⟩
  have hl := log_step (by linarith only [hQ0, ha0]) (by positivity) (by norm_num) hw
  rw [hQR] at hl
  have hL : 0 ≤ Real.log (A + R) := Real.log_nonneg (by linarith only [R1, hA0])
  have hk : 354 / 100 * vv * (1 + 2 * (354 / 100 * vv)) ≤ 4 / 2 ^ 53 := by norm_num
  show |Real.log (1 + val w) - Real.log (A + R)| ≤ 4 / 2 ^ 53 * Real.log (A + R)
  exact hl.trans (mul_le_mul_of_nonneg_right hk hL)

private theorem asinhArg_zero {a : Binary64} (ha : Fin64 a) (h0 : val a = 0) :
    let w := a + (a * a) / (f64w wOne + ExecFloat.Binary.sqrt (f64w wOne + a * a))
    Fin64 w ∧ val w = 0 := by
  intro w
  obtain ⟨f1, v1⟩ := wOne_spec
  have fp : Fin64 (a * a) := mul_fin ha ha (by rw [h0]; norm_num)
  have vp : val (a * a) = 0 := by rw [mul_val fp, h0, mul_zero, roundAt_zero]
  have fs : Fin64 (f64w wOne + a * a) := add_fin f1 fp (by rw [v1, vp]; norm_num)
  have vs : val (f64w wOne + a * a) = 1 := by rw [add_val fs, v1, vp, add_zero, roundAt_one]
  have fr := sqrt_fin fs (by rw [vs]; norm_num)
  have vr : val (ExecFloat.Binary.sqrt (f64w wOne + a * a)) = 1 := by
    rw [sqrt_val fs (by rw [vs]; norm_num), vs, Real.sqrt_one, roundAt_one]
  have fd : Fin64 (f64w wOne + ExecFloat.Binary.sqrt (f64w wOne + a * a)) :=
    add_fin f1 fr (by rw [v1, vr]; norm_num)
  have vd : val (f64w wOne + ExecFloat.Binary.sqrt (f64w wOne + a * a)) = 2 := by
    rw [add_val fd, v1, vr, show (1 : ℝ) + 1 = 2 by norm_num, roundAt_two]
  have fq := div_fin fp fd (by rw [vd]; norm_num) (by rw [vp, vd]; norm_num)
  have vq : val (a * a / (f64w wOne + ExecFloat.Binary.sqrt (f64w wOne + a * a))) = 0 := by
    rw [div_val fd fq, vp, zero_div, roundAt_zero]
  have fw : Fin64 w := add_fin ha fq (by rw [h0, vq]; norm_num)
  refine ⟨fw, ?_⟩
  show val (a + a * a / (f64w wOne + ExecFloat.Binary.sqrt (f64w wOne + a * a))) = 0
  rw [add_val fw, h0, vq, add_zero, roundAt_zero]

/-! ## `acosh` -/

/-- `t = x - 1` within `v` (exact up to `x = 2`), and `x - 1 ≥ 2^-52`. -/
private theorem acosh_t {x : Binary64} (hx : Fin64 x) (hx1 : 1 < val x) (hx2 : val x < 2 ^ 128) :
    Fin64 (x - f64w wOne) ∧ |val (x - f64w wOne) - (val x - 1)| ≤ 1 * vv * (val x - 1) ∧
      1 / 2 ^ 52 ≤ val x - 1 := by
  obtain ⟨f1, v1⟩ := wOne_spec
  have ft : Fin64 (x - f64w wOne) := sub_fin hx f1 (by
    rw [v1, abs_of_pos (by linarith only [hx1])]; linarith only [hx2, big_le, p300.2.1])
  refine ⟨ft, ?_⟩
  rcases le_or_gt (val x) 2 with h2 | h2
  · have ex : val (x - f64w wOne) = val x - 1 := by
      rw [sub_val ft, v1]
      exact sterbenz (onGrid_val hx) (by rw [← v1]; exact onGrid_val f1) (by linarith only [h2])
        (by linarith only [hx1])
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) 0
      (by rw [abs_of_pos (by linarith only [hx1])]; norm_num; exact hx1.le)
    rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 4503599627370496 by norm_num] at hn
    have hn1 : (4503599627370496 : ℝ) < n := by linarith only [hn, hx1]
    have hn2 : (4503599627370496 : ℤ) < n := by exact_mod_cast hn1
    have hn3 : (4503599627370497 : ℝ) ≤ n := by
      exact_mod_cast (show (4503599627370497 : ℤ) ≤ n by omega)
    refine ⟨?_, by linarith only [hn, hn3]⟩
    rw [ex, sub_self, abs_zero]; exact mul_nonneg (by norm_num) (by linarith only [hx1])
  · refine ⟨?_, by linarith only [h2]⟩
    rw [sub_val ft, v1]
    have := rn_rel' (z := val x - 1) (by linarith only [h2])
    rw [abs_of_pos (show (0 : ℝ) < val x - 1 by linarith only [h2])] at this
    linarith only [this]

/-- `m = t·(t + 2)` within `4.03·v`. -/
private theorem acosh_m {t : Binary64} {T : ℝ} (ft : Fin64 t) (ht : |val t - T| ≤ 1 * vv * T)
    (hT0 : 1 / 2 ^ 52 ≤ T) (hT1 : T < 2 ^ 128) :
    Fin64 (t * (t + f64w wTwo)) ∧
      |val (t * (t + f64w wTwo)) - T * (T + 2)| ≤ 403 / 100 * vv * (T * (T + 2)) := by
  obtain ⟨f2, v2⟩ := wTwo_spec
  have hv0 := vv_nonneg
  have hv := vv_le
  have hT : 0 ≤ T := le_trans (by norm_num) hT0
  obtain ⟨t1, t2⟩ := rel_bounds hT hv0 hv (by norm_num) ht
  have fc : Fin64 (t + f64w wTwo) := add_fin ft f2 (by
    rw [v2, abs_of_nonneg (by linarith only [t1, hT])]; linarith only [t2, hT1, big_le, p300.2.2])
  have hc : |val (t + f64w wTwo) - (T + 2)| ≤ 201 / 100 * vv * (T + 2) := by
    rw [add_val fc, v2]
    refine rn_step (k := 1) (by linarith only [hT]) hv0 hv (by norm_num)
      (by norm_num) ?_ (rn_rel' (by linarith only [t1, hT]))
    have e : 1 * vv * T ≤ 1 * vv * (T + 2) :=
      mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
    rw [show val t + 2 - (T + 2) = val t - T by ring]
    linarith only [ht, e]
  obtain ⟨c1, c2⟩ := rel_bounds (by linarith only [hT]) hv0 hv (by norm_num) hc
  have hm := mul_step (k' := 302 / 100) hT (by linarith only [hT]) hv0 hv (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ht hc
  have hTT : T * (T + 2) ≤ 2 ^ 128 * (2 ^ 128 + 2) :=
    mul_le_mul hT1.le (by linarith only [hT1]) (by linarith only [hT]) (by norm_num)
  have hTl : 2 * T ≤ T * (T + 2) := by nlinarith only [hT]
  obtain ⟨m1, m2⟩ := rel_bounds (by linarith only [hTl, hT]) hv0 hv (by norm_num) hm
  have fm : Fin64 (t * (t + f64w wTwo)) := mul_fin ft fc (by
    rw [abs_of_nonneg (by linarith only [m1, hTl, hT])]
    linarith only [m2, hTT, big_le])
  refine ⟨fm, ?_⟩
  rw [mul_val fm]
  exact rn_step (by linarith only [hTl, hT]) hv0 hv (by norm_num) (by norm_num) hm
    (rn_rel' (by linarith only [m1, hTl, hT0]))

theorem acoshArg_spec {x : Binary64} (hx : Fin64 x) (hx1 : 1 < val x) (hx2 : val x < 2 ^ 128) :
    let t := x - f64w wOne
    let w := t + ExecFloat.Binary.sqrt (t * (t + f64w wTwo))
    Fin64 w ∧ 1 / 2 ^ 200 ≤ val w ∧ val w ≤ 2 ^ 130 ∧
      |Real.log (1 + val w) - Real.arcosh (val x)| ≤ 6 / 2 ^ 53 * Real.arcosh (val x) := by
  intro t w
  have hv0 := vv_nonneg
  have hv := vv_le
  obtain ⟨ft, ht, hT0⟩ := acosh_t hx hx1 hx2
  obtain ⟨fm, hm⟩ := acosh_m ft ht hT0 (by linarith only [hx2])
  set T := val x - 1 with hT
  have hT' : 0 ≤ T := le_trans (by norm_num) hT0
  have hM : 0 ≤ T * (T + 2) := mul_nonneg hT' (by linarith only [hT'])
  set S := √(T * (T + 2)) with hS
  have TS : T ≤ S := (Real.le_sqrt hT' hM).2 (by nlinarith only [hT'])
  have ST : S ≤ T + 1 := (Real.sqrt_le_left (by linarith only [hT'])).2 (by nlinarith only)
  obtain ⟨m1, -⟩ := rel_bounds hM hv0 hv (by norm_num) hm
  have hm0 : 0 ≤ val (t * (t + f64w wTwo)) := by linarith only [m1, hM]
  have hq := sqrt_step (k' := 202 / 100) hM hv0 hv (by norm_num) (by norm_num) (by norm_num) hm
  rw [← hS] at hq
  obtain ⟨q1, -⟩ := rel_bounds (by linarith only [TS, hT']) hv0 hv (by norm_num) hq
  have fr := sqrt_fin fm hm0
  have hr : |val (ExecFloat.Binary.sqrt (t * (t + f64w wTwo))) - S| ≤ 303 / 100 * vv * S := by
    rw [sqrt_val fm hm0]
    exact rn_step (by linarith only [TS, hT']) hv0 hv (by norm_num) (by norm_num) hq
      (rn_rel' (by linarith only [q1, TS, hT0]))
  obtain ⟨r1, r2⟩ := rel_bounds (by linarith only [TS, hT']) hv0 hv (by norm_num) hr
  obtain ⟨t1, t2⟩ := rel_bounds hT' hv0 hv (by norm_num) ht
  have fw : Fin64 w := add_fin ft fr (by
    rw [abs_of_nonneg (by linarith only [t1, r1, TS, hT'])]
    linarith only [t2, r2, ST, hx2, big_le, p300.2.2, hT'])
  have hw : |val w - (T + S)| ≤ 404 / 100 * vv * (T + S) := by
    show |val (t + ExecFloat.Binary.sqrt (t * (t + f64w wTwo))) - _| ≤ _
    rw [add_val fw]
    refine rn_step (k := 303 / 100) (by linarith only [TS, hT']) hv0 hv (by norm_num)
      (by norm_num) ?_ (rn_rel' (by linarith only [t1, r1, TS, hT0]))
    have e1 := abs_add_le (val t - T) (val (ExecFloat.Binary.sqrt (t * (t + f64w wTwo))) - S)
    rw [show val t - T + (val (ExecFloat.Binary.sqrt (t * (t + f64w wTwo))) - S)
      = val t + val (ExecFloat.Binary.sqrt (t * (t + f64w wTwo))) - (T + S) by ring] at e1
    linarith only [e1, ht, hr, mul_nonneg hv0 hT']
  obtain ⟨w1, w2⟩ := rel_bounds (by linarith only [TS, hT']) hv0 hv (by norm_num) hw
  refine ⟨fw, by linarith only [w1, TS, hT0], by linarith only [w2, ST, hx2, hT'], ?_⟩
  have hl := log_step (by linarith only [TS, hT0]) (by positivity) (by norm_num) hw
  have hid : 1 + (T + S) = val x + √(val x ^ 2 - 1) := by
    rw [hS, show T * (T + 2) = val x ^ 2 - 1 by rw [hT]; ring, hT]; ring
  rw [hid] at hl
  have hL : 0 ≤ Real.log (val x + √(val x ^ 2 - 1)) :=
    Real.log_nonneg (by linarith only [hx1, Real.sqrt_nonneg (val x ^ 2 - 1)])
  have hk : 404 / 100 * vv * (1 + 2 * (404 / 100 * vv)) ≤ 6 / 2 ^ 53 := by norm_num
  show |Real.log (1 + val w) - Real.log (val x + √(val x ^ 2 - 1))| ≤
    6 / 2 ^ 53 * Real.log (val x + √(val x ^ 2 - 1))
  exact hl.trans (mul_le_mul_of_nonneg_right hk hL)

theorem acoshArg_one {x : Binary64} (hx : Fin64 x) (h1 : val x = 1) :
    let t := x - f64w wOne
    let w := t + ExecFloat.Binary.sqrt (t * (t + f64w wTwo))
    Fin64 w ∧ val w = 0 := by
  intro t w
  obtain ⟨f1, v1⟩ := wOne_spec
  obtain ⟨f2, v2⟩ := wTwo_spec
  have ft : Fin64 t := sub_fin hx f1 (by rw [h1, v1]; norm_num)
  have vt : val t = 0 := by
    show val (x - f64w wOne) = 0; rw [sub_val ft, h1, v1, sub_self, roundAt_zero]
  have fc : Fin64 (t + f64w wTwo) := add_fin ft f2 (by rw [vt, v2]; norm_num)
  have vc : val (t + f64w wTwo) = 2 := by rw [add_val fc, vt, v2, zero_add, roundAt_two]
  have fm : Fin64 (t * (t + f64w wTwo)) := mul_fin ft fc (by rw [vt, vc]; norm_num)
  have vm : val (t * (t + f64w wTwo)) = 0 := by rw [mul_val fm, vt, zero_mul, roundAt_zero]
  have fr := sqrt_fin fm (by rw [vm])
  have vr : val (ExecFloat.Binary.sqrt (t * (t + f64w wTwo))) = 0 := by
    rw [sqrt_val fm (by rw [vm]), vm, Real.sqrt_zero, roundAt_zero]
  have fw : Fin64 w := add_fin ft fr (by rw [vt, vr]; norm_num)
  refine ⟨fw, ?_⟩
  show val (t + ExecFloat.Binary.sqrt (t * (t + f64w wTwo))) = 0
  rw [add_val fw, vt, vr, add_zero, roundAt_zero]

/-! ## `atanh` -/

/-- `d = 1 - a` within `v` (exact from `a = 1/2` on), and `1 - a ≥ 2^-53`. -/
private theorem atanh_d {a : Binary64} (ha : Fin64 a) (ha0 : 0 ≤ val a) (ha1 : val a < 1) :
    Fin64 (f64w wOne - a) ∧ |val (f64w wOne - a) - (1 - val a)| ≤ 1 * vv * (1 - val a) ∧
      1 / 2 ^ 53 ≤ 1 - val a := by
  obtain ⟨f1, v1⟩ := wOne_spec
  have fd : Fin64 (f64w wOne - a) := sub_fin f1 ha (by
    rw [v1, abs_of_pos (by linarith only [ha1])]; linarith only [ha0, big_le, p300.2.1])
  refine ⟨fd, ?_⟩
  rcases le_or_gt (1 / 2) (val a) with h2 | h2
  · have ex : val (f64w wOne - a) = 1 - val a := by
      rw [sub_val fd, v1]
      exact sterbenz (by rw [← v1]; exact onGrid_val f1) (onGrid_val ha) (by linarith only [h2])
        (by linarith only [ha1])
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val ha) (-1)
      (by rw [abs_of_nonneg ha0]; norm_num; linarith only [h2])
    rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 9007199254740992 by norm_num] at hn
    have hn1 : (n : ℝ) < 9007199254740992 := by linarith only [hn, ha1]
    have hn2 : n < (9007199254740992 : ℤ) := by exact_mod_cast hn1
    have hn3 : (n : ℝ) ≤ 9007199254740991 := by
      exact_mod_cast (show n ≤ (9007199254740991 : ℤ) by omega)
    refine ⟨?_, by linarith only [hn, hn3]⟩
    rw [ex, sub_self, abs_zero]; exact mul_nonneg (by norm_num) (by linarith only [ha1])
  · refine ⟨?_, by linarith only [h2]⟩
    rw [sub_val fd, v1]
    have := rn_rel' (z := 1 - val a) (by linarith only [h2])
    rw [abs_of_pos (show (0 : ℝ) < 1 - val a by linarith only [h2])] at this
    linarith only [this]

theorem atanhArg_spec {a : Binary64} (ha : Fin64 a) (ha0 : 1 / 2 ^ 149 ≤ val a) (ha1 : val a < 1) :
    let w := (a + a) / (f64w wOne - a)
    Fin64 w ∧ 1 / 2 ^ 200 ≤ val w ∧ val w ≤ 2 ^ 130 ∧
      |Real.log (1 + val w) - 2 * Real.artanh (val a)| ≤
        3 / 2 ^ 53 * (2 * Real.artanh (val a)) := by
  intro w
  have hv0 := vv_nonneg
  have hv := vv_le
  have hA0 : 0 ≤ val a := le_trans (by norm_num) ha0
  obtain ⟨fd, hd, hD0⟩ := atanh_d ha hA0 ha1
  have fn : Fin64 (a + a) := add_fin ha ha (by
    rw [abs_of_nonneg (by linarith only [hA0])]; linarith only [ha1, big_le, p300.2.1])
  have vn : val (a + a) = 2 * val a := by
    rw [add_exact fn ?_]; · ring
    obtain ⟨m, e, hx, hm, he⟩ := onGrid_val ha
    exact ⟨m, e + 1, by rw [hx, zpow_add_one₀ two_ne_zero]; ring, hm, by omega⟩
  set A := val a with hA
  set D := 1 - A with hD
  have hDp : 0 < D := lt_of_lt_of_le (by norm_num) hD0
  have hn : |val (a + a) - 2 * A| ≤ 0 * vv * (2 * A) := by rw [vn]; simp
  have hq := div_step (k' := 101 / 100) (by linarith only [hA0]) hDp hv0 hv (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hd
  have hQl : 1 / 2 ^ 148 ≤ 2 * A / D := by
    rw [le_div_iff₀ hDp]; linarith only [ha0, hD0, ha1, hD]
  have hQu : 2 * A / D ≤ 2 ^ 54 := by
    rw [div_le_iff₀ hDp]; linarith only [hD0, ha1]
  obtain ⟨q1, q2⟩ := rel_bounds (by linarith only [hQl]) hv0 hv (by norm_num) hq
  obtain ⟨d1, -⟩ := rel_bounds hDp.le hv0 hv (by norm_num) hd
  have fw : Fin64 w := div_fin fn fd (by linarith only [d1, hDp]) (by
    rw [abs_of_nonneg (by linarith only [q1, hQl])]; linarith only [q2, hQu, big_le, p300.2.1])
  have hw : |val w - 2 * A / D| ≤ 202 / 100 * vv * (2 * A / D) := by
    show |val ((a + a) / (f64w wOne - a)) - _| ≤ _
    rw [div_val fd fw]
    exact rn_step (by linarith only [hQl]) hv0 hv (by norm_num) (by norm_num) hq
      (rn_rel' (by linarith only [q1, hQl]))
  obtain ⟨w1, w2⟩ := rel_bounds (by linarith only [hQl]) hv0 hv (by norm_num) hw
  refine ⟨fw, by linarith only [w1, hQl], by linarith only [w2, hQu], ?_⟩
  have hl := log_step (by linarith only [hQl]) (by positivity) (by norm_num) hw
  have hid : 1 + 2 * A / D = (1 + A) / (1 - A) := by
    rw [hD]; field_simp; ring
  have hat : 2 * Real.artanh A = Real.log ((1 + A) / (1 - A)) := by
    rw [Real.artanh_eq_half_log ⟨by linarith only [hA0], by linarith only [ha1]⟩]; ring
  rw [hid] at hl
  rw [hat]
  have hL : 0 ≤ Real.log ((1 + A) / (1 - A)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith only [ha1])]; linarith only [hA0])
  have hk : 202 / 100 * vv * (1 + 2 * (202 / 100 * vv)) ≤ 3 / 2 ^ 53 := by norm_num
  exact hl.trans (mul_le_mul_of_nonneg_right hk hL)

private theorem atanhArg_zero {a : Binary64} (ha : Fin64 a) (h0 : val a = 0) :
    let w := (a + a) / (f64w wOne - a)
    Fin64 w ∧ val w = 0 := by
  intro w
  obtain ⟨f1, v1⟩ := wOne_spec
  have fn : Fin64 (a + a) := add_fin ha ha (by rw [h0]; norm_num)
  have vn : val (a + a) = 0 := by rw [add_val fn, h0, add_zero, roundAt_zero]
  have fd : Fin64 (f64w wOne - a) := sub_fin f1 ha (by rw [v1, h0]; norm_num)
  have vd : val (f64w wOne - a) = 1 := by rw [sub_val fd, v1, h0, sub_zero, roundAt_one]
  have fw : Fin64 w := div_fin fn fd (by rw [vd]; norm_num) (by rw [vn, vd]; norm_num)
  refine ⟨fw, ?_⟩
  show val ((a + a) / (f64w wOne - a)) = 0
  rw [div_val fd fw, vn, vd, zero_div, roundAt_zero]

end Mathri.Asinh
