/-
Facts about `10^x` used by `exp10m1`: `10^x = exp(x·log 10)`, and `log 10` enclosed to 256 bits
(`ln10_256`), from FloatLib's `log 2` and its series of `log (5/4)`, through
`log 10 = 3·log 2 + log (5/4)`.
-/
module

public import Mathri.Real.Exp2
import Mathri.Real.Log2
public import FloatLib.Numerics.Enclosure.Elementary.Proof

@[expose] public section

namespace Mathri.Exp10m1

set_option exponentiation.threshold 2000

/-- `10^x = exp (x·log 10)`. -/
theorem rpow10_eq (x : ℝ) : (10 : ℝ) ^ x = Real.exp (x * Real.log 10) := by
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm]

theorem rpow10_pos (x : ℝ) : 0 < (10 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x

/-- `log 10 = 3·log 2 + log (5/4)`. -/
theorem log10_eq : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
  rw [show (10 : ℝ) = 2 ^ 3 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast; ring

/-- `⌊log (5/4)·2^256⌋ - 1`. -/
def l54N : ℕ := 25838258006506621635551746796252375827942222605749632217633140907385599018821

private theorem l54_mem : (l54N : ℝ) ≤ Real.log (5 / 4) * 2 ^ 256 ∧
    Real.log (5 / 4) * 2 ^ 256 ≤ l54N + 2 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.log_mem_logSeries (5 / 4) (by norm_num) 110
  have a : ((25838258006506621635551746796252375827942222605749632217633140907385599018821 : ℚ) / 2 ^ 256) ≤ (FloatLib.Numerics.Enclosure.logSeries (5 / 4) 110).lo := by
    decide +kernel
  have b : (FloatLib.Numerics.Enclosure.logSeries (5 / 4) 110).hi ≤ ((25838258006506621635551746796252375827942222605749632217633140907385599018821 + 2 : ℚ) / 2 ^ 256) := by
    decide +kernel
  have a' := (Rat.cast_le (K := ℝ)).2 a
  have b' := (Rat.cast_le (K := ℝ)).2 b
  push_cast at a' b'
  push_cast at h1 h2
  unfold l54N
  have hp : (0 : ℝ) < 2 ^ 256 := by positivity
  constructor
  · rw [div_le_iff₀ hp] at a'
    exact a'.trans (mul_le_mul_of_nonneg_right h1 hp.le)
  · rw [le_div_iff₀ hp] at b'
    exact (mul_le_mul_of_nonneg_right h2 hp.le).trans b'

/-- `3·⌊log 2·2^256⌋ + ⌊log (5/4)·2^256⌋ - 1`. -/
def l10N : ℕ := 3 * Mathri.Real.ln2N256 + l54N

/-- `log 10` to 256 bits: `l10N ≤ log 10·2^256 ≤ l10N + 8`. -/
theorem ln10_256 : (l10N : ℝ) ≤ Real.log 10 * 2 ^ 256 ∧ Real.log 10 * 2 ^ 256 ≤ l10N + 8 := by
  obtain ⟨a1, a2⟩ := Mathri.Real.ln2_256
  obtain ⟨b1, b2⟩ := l54_mem
  rw [log10_eq]
  unfold l10N
  push_cast
  constructor <;> linarith only [a1, b1, a2, b2]

/-- The rational ends of `log 10`. -/
def ln10Lo : ℚ := l10N / 2 ^ 256
def ln10Hi : ℚ := (l10N + 8) / 2 ^ 256

theorem ln10_mem : (ln10Lo : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ ln10Hi := by
  obtain ⟨h1, h2⟩ := ln10_256
  have hp : (0 : ℝ) < 2 ^ 256 := by positivity
  unfold ln10Lo ln10Hi
  push_cast
  constructor
  · rw [div_le_iff₀ hp]; exact h1
  · rw [le_div_iff₀ hp]; exact h2

theorem ln10_gt : 2302585 / 1000000 < Real.log 10 := by
  have := ln10_mem.1
  have h : (2302585 / 1000000 : ℝ) < ln10Lo := by
    unfold ln10Lo l10N l54N Mathri.Real.ln2N256; norm_num
  linarith only [this, h]

theorem ln10_lt : Real.log 10 < 2302586 / 1000000 := by
  have := ln10_mem.2
  have h : (ln10Hi : ℝ) < 2302586 / 1000000 := by
    unfold ln10Hi l10N l54N Mathri.Real.ln2N256; norm_num
  linarith only [this, h]

/-- `|e^t - 1| ≥ |t|/(1 + |t|)`. -/
theorem exp_sub_one_abs_ge (t : ℝ) : |t| / (1 + |t|) ≤ |Real.exp t - 1| := by
  rcases le_or_gt 0 t with ht | ht
  · have h := Real.add_one_le_exp t
    rw [abs_of_nonneg ht, abs_of_nonneg (by linarith only [h, ht])]
    have : t / (1 + t) ≤ t := div_le_self ht (by linarith only [ht])
    linarith only [this, h]
  · have h := Real.add_one_le_exp (-t)
    have hp := Real.exp_pos t
    have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have hlt : Real.exp t < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 ht
    rw [abs_of_neg ht, abs_of_neg (by linarith only [hlt])]
    rw [div_le_iff₀ (by linarith only [ht])]
    nlinarith only [h, hp, he]

/-- Near `0`: `|10^z - 1| ≥ 2|z|` for `|z| ≤ 1/64`. -/
theorem e10_abs_ge_small {z : ℝ} (hz : |z| ≤ 1 / 64) : 2 * |z| ≤ |(10 : ℝ) ^ z - 1| := by
  rw [rpow10_eq]
  have h := exp_sub_one_abs_ge (z * Real.log 10)
  have hl1 := ln10_gt
  have hl2 := ln10_lt
  have hL0 : 0 < Real.log 10 := by linarith only [hl1]
  rw [abs_mul, abs_of_pos hL0] at h
  have hz0 := abs_nonneg z
  have ht : |z| * Real.log 10 ≤ 1 / 16 := by nlinarith only [hz, hl2, hz0]
  have : 2 * |z| ≤ |z| * Real.log 10 / (1 + |z| * Real.log 10) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hl1, ht, hz0]
  linarith only [this, h]

/-- Away from `0`: `|10^z - 1| ≥ 1/32` for `|z| ≥ 1/64`. -/
theorem e10_abs_ge_big {z : ℝ} (hz : 1 / 64 ≤ |z|) : 1 / 32 ≤ |(10 : ℝ) ^ z - 1| := by
  rw [rpow10_eq]
  have h := exp_sub_one_abs_ge (z * Real.log 10)
  have hl1 := ln10_gt
  have hL0 : 0 < Real.log 10 := by linarith only [hl1]
  rw [abs_mul, abs_of_pos hL0] at h
  have ht : 1 / 64 * (2302585 / 1000000) ≤ |z| * Real.log 10 :=
    mul_le_mul hz hl1.le (by norm_num) (abs_nonneg _)
  have : 1 / 32 ≤ |z| * Real.log 10 / (1 + |z| * Real.log 10) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [ht]
  linarith only [this, h]

/-- The sign of `10^z - 1` is that of `z`. -/
theorem e10_neg_iff (z : ℝ) : (10 : ℝ) ^ z - 1 < 0 ↔ z < 0 := by
  rw [sub_neg]
  constructor
  · intro h
    by_contra h'
    have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 10) (not_lt.1 h')
    linarith only [this, h]
  · intro h
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) h

end Mathri.Exp10m1
