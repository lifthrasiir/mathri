/-
Facts about `log10 x = logb 10 x` used by the base-10 logarithms: `log10 x = log2 x · log10 2`,
and `log10 2` enclosed to 256 bits (`lg2_256`), from FloatLib's `log 2` and its series of
`log (5/4)`, through `log 10 = 3·log 2 + log (5/4)`.
-/
module

public import Mathri.Real.Log2
import Mathri.Real.Exp2
public import FloatLib.Numerics.Enclosure.Constants.Proof

@[expose] public section

namespace Mathri.Log10

set_option exponentiation.threshold 2000

/-- `log10 x = log2 x · log10 2`. -/
theorem logb10_eq (x : ℝ) : Real.logb 10 x = Real.logb 2 x * Real.logb 10 2 := by
  unfold Real.logb
  have h2 : Real.log 2 ≠ 0 := Mathri.Real.log2_pos.ne'
  field_simp

/-- `log 2·2^320`, from below within two units. -/
private def l2N : ℕ := FloatLib.Numerics.Enclosure.Constants.ln2Fixed 320

private def l2V : ℕ :=
  1480553391661173448385607439722553250922680800745876974795605978609098082859138712941075737848984

private theorem l2N_eq : l2N = l2V := by decide +kernel

/-- `⌊log (5/4)·2^320⌋ - 1`. -/
private def l54N : ℕ :=
  476631732756504395814009463194771557407165358651614385837095370553116399452012144614732545735593

private theorem l54_mem : (l54N : ℝ) ≤ Real.log (5 / 4) * 2 ^ 320 ∧
    Real.log (5 / 4) * 2 ^ 320 ≤ l54N + 2 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.log_mem_logSeries (5 / 4) (by norm_num) 110
  have a : ((l54N : ℚ) / 2 ^ 320) ≤ (FloatLib.Numerics.Enclosure.logSeries (5 / 4) 110).lo := by
    decide +kernel
  have b : (FloatLib.Numerics.Enclosure.logSeries (5 / 4) 110).hi ≤ ((l54N + 2 : ℚ) / 2 ^ 320) := by
    decide +kernel
  have a' := (Rat.cast_le (K := ℝ)).2 a
  have b' := (Rat.cast_le (K := ℝ)).2 b
  push_cast at a' b'
  push_cast at h1 h2
  have hp : (0 : ℝ) < 2 ^ 320 := by positivity
  constructor
  · rw [div_le_iff₀ hp] at a'
    exact a'.trans (mul_le_mul_of_nonneg_right h1 hp.le)
  · rw [le_div_iff₀ hp] at b'
    exact (mul_le_mul_of_nonneg_right h2 hp.le).trans b'

/-- `log 10 = 3·log 2 + log (5/4)`. -/
theorem log10_eq : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
  rw [show (10 : ℝ) = 2 ^ 3 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast; ring

/-- `⌊log10 2·2^256⌋` or one below. -/
def lg2N256 : ℕ := 34856892121032617929865715700930417996503484368953595585544346596340580889061

/-- `log10 2` to 256 bits: `lg2N256 ≤ log10 2·2^256 < lg2N256 + 2`. -/
theorem lg2_256 : (lg2N256 : ℝ) ≤ Real.logb 10 2 * 2 ^ 256 ∧
    Real.logb 10 2 * 2 ^ 256 < lg2N256 + 2 := by
  obtain ⟨a1, a2⟩ := FloatLib.Numerics.Enclosure.Constants.ln2Fixed_spec 320
  rw [show FloatLib.Numerics.Enclosure.Constants.ln2Fixed 320 = l2V from l2N_eq] at a1 a2
  obtain ⟨b1, b2⟩ := l54_mem
  set A := Real.log 2 * 2 ^ 320 with hA
  set B := Real.log (5 / 4) * 2 ^ 320 with hB
  have hq : Real.logb 10 2 * 2 ^ 256 = A * 2 ^ 256 / (3 * A + B) := by
    unfold Real.logb
    rw [log10_eq, hA, hB]
    have : 0 < 3 * Real.log 2 + Real.log (5 / 4) := by
      have := Mathri.Real.log2_pos
      have : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
      linarith
    field_simp
  rw [hq]
  have hD : 0 < 3 * A + B := by
    have : (0 : ℝ) ≤ l54N := Nat.cast_nonneg _
    have : (0 : ℝ) < l2V := by unfold l2V; norm_num
    linarith
  constructor
  · rw [le_div_iff₀ hD]
    have k : (lg2N256 : ℝ) * (3 * ((l2V : ℝ) + 2) + ((l54N : ℝ) + 2)) ≤ (l2V : ℝ) * 2 ^ 256 := by
      unfold lg2N256 l2V l54N; norm_num
    have h0 : (0 : ℝ) ≤ lg2N256 := Nat.cast_nonneg _
    nlinarith
  · rw [div_lt_iff₀ hD]
    have k : ((l2V : ℝ) + 2) * 2 ^ 256 < ((lg2N256 : ℝ) + 2) * (3 * (l2V : ℝ) + l54N) := by
      unfold lg2N256 l2V l54N; norm_num
    have h0 : (0 : ℝ) ≤ (lg2N256 : ℝ) + 2 := by positivity
    nlinarith

theorem lg2_pos : 0 < Real.logb 10 2 := Real.logb_pos (by norm_num) (by norm_num)

theorem lg2_gt : 30102 / 100000 < Real.logb 10 2 := by
  have h := lg2_256.1
  have : (30102 / 100000 : ℝ) * 2 ^ 256 < lg2N256 := by unfold lg2N256; norm_num
  have hp : (0 : ℝ) < 2 ^ 256 := by positivity
  nlinarith

theorem lg2_lt : Real.logb 10 2 < 30104 / 100000 := by
  have h := lg2_256.2
  have : (lg2N256 : ℝ) + 2 < 30104 / 100000 * 2 ^ 256 := by unfold lg2N256; norm_num
  have hp : (0 : ℝ) < 2 ^ 256 := by positivity
  nlinarith

end Mathri.Log10
