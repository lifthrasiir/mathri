/-
Phase 0.5, item 1: approximation error of an f64 degree-13 sin kernel.

The polynomial is fdlibm's `__kernel_sin` (S1..S6, |x| ≤ π/4), the standard degree-13
odd minimax-like polynomial.  We prove the relative approximation error

  ∀ x, |x| ≤ π/4 → |P(x) - sin x| ≤ 3.49e-18 · |x|      (≈ 2^-57.99)

with the three standard axioms only.  Route (Taylor model, no subdivision):

  P(x) - sin x = x · q(x²) + (T₂₁(x) - sin x)

where T₂₁ is the degree-21 Taylor polynomial (Lagrange remainder ≤ |x|²²/22!) and q is an explicit
degree-10 rational polynomial in t = x², bounded on [0, 0.7854²] by one SOS certificate per side
(`interval`, coefficient route, `Coeff.power_sos`).
-/
import FloatLib
import FloatLib.Tactic.Interval
import MathriSpike.SinTaylor

namespace MathriSpike.Sin13

open Finset

/-- fdlibm `__kernel_sin` coefficients S1..S6, exact values of the binary64 words
`BFC5555555555549 3F8111111110F8A6 BF2A01A019C161D5 3EC71DE357B1FE7D BE5AE5E68A2B9CEB
3DE5D93A5ACFD57C` (linked to the words by `S_words`). -/
def S : List ℚ := [
    -6004799503160649/36028797018963968,
    2401919801261139/288230376151711744,
    -7320136532976085/36893488147419103232,
    6506786730409597/2361183241434822606848,
    -7571127717829867/302231454903657293676544,
    1537454791456095/9671406556917033397649408]

/-- The binary64 words of the C code. -/
def Swords : List FloatLib.Floats.Binary64 :=
  [0xBFC5555555555549, 0x3F8111111110F8A6, 0xBF2A01A019C161D5,
   0x3EC71DE357B1FE7D, 0xBE5AE5E68A2B9CEB, 0x3DE5D93A5ACFD57C].map (.ofNatBits ·)

/-- `S` is exactly the decoded words, checked by the kernel. -/
theorem S_words : Swords.map FloatLib.Floats.ExecFloat.Binary.toRat? = S.map some := by
  decide +kernel

/-- The kernel polynomial, written as the C code evaluates it up to rounding:
`x + x³·(S1 + t·(S2 + … ))`, here in expanded form `x · (1 + Σ Sₖ t^(k+1))`. -/
noncomputable def P (x : ℝ) : ℝ := x * (1 + ∑ k ∈ range 6, (S.getD k 0 : ℝ) * (x ^ 2) ^ (k + 1))

/-- `(P(x) - T₂₁(x)) / x` as a polynomial in `t = x²` (`tools/sin_residual.py f64 10 0.7854 …`). -/
def q : List ℚ := [
    0,
    37/108086391056891904,
    -46883/4323455642275676160,
    1326227177/11621448766437017518080,
    -3692998344121/6693954489467722090414080,
    63531314789291449/47125439605852763516515123200,
    -95355069785417525267/58812548628104248868610873753600,
    1/1307674368000,
    -1/355687428096000,
    1/121645100408832000,
    -1/51090942171709440000]

/-- Layer 1a: one SOS certificate per side, no subdivision. -/
theorem q_bound : ∀ t ∈ Set.Icc (0 : ℝ) 0.61685316,
    |∑ k ∈ range 11, (q.getD k 0 : ℝ) * t ^ k| ≤ 3.489e-18 := by
  interval (lower := "certs/sin13_q_lower.txt") (upper := "certs/sin13_q_upper.txt")

/-- Layer 1b: the Taylor polynomial through degree 21 in closed form. -/
theorem taylor21_eq (x : ℝ) :
    ∑ i ∈ range 22, iteratedDeriv i Real.sin 0 * x ^ i / (i.factorial : ℝ) =
      x * ∑ j ∈ range 11, ((-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ)) * (x ^ 2) ^ j := by
  simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
  simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial]
  ring

/-- Layer 1c: the residual identity `P(x) - T₂₁(x) = x · q(x²)`, exact rational algebra. -/
theorem P_sub_taylor (x : ℝ) :
    P x - x * ∑ j ∈ range 11, ((-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ)) * (x ^ 2) ^ j =
      x * ∑ k ∈ range 11, (q.getD k 0 : ℝ) * (x ^ 2) ^ k := by
  simp [P, S, q, Finset.sum_range_succ, Nat.factorial]
  ring

/-- **Item 1.** Relative approximation error of the f64 degree-13 kernel on [-π/4, π/4]. -/
theorem approx_error (x : ℝ) (hx : |x| ≤ Real.pi / 4) :
    |P x - Real.sin x| ≤ 3.49e-18 * |x| := by
  have hB : |x| ≤ 0.7854 := by linarith [Real.pi_lt_d4]
  have ht : x ^ 2 ∈ Set.Icc (0 : ℝ) 0.61685316 :=
    ⟨sq_nonneg x, by nlinarith [sq_abs x, abs_nonneg x]⟩
  have hq := q_bound _ ht
  have hT := MathriSpike.abs_sin_sub_taylor_le x 21
  rw [taylor21_eq] at hT
  have hrem : |x| ^ 22 / ((22 : ℕ).factorial : ℝ) ≤ 6e-24 * |x| := by
    have h21 : |x| ^ 21 ≤ 0.7854 ^ 21 := pow_le_pow_left₀ (abs_nonneg x) hB 21
    rw [div_le_iff₀ (by positivity), pow_succ]
    norm_num [Nat.factorial]
    nlinarith [abs_nonneg x, pow_nonneg (abs_nonneg x) 21]
  have key : P x - Real.sin x =
      x * ∑ k ∈ range 11, (q.getD k 0 : ℝ) * (x ^ 2) ^ k +
        (x * ∑ j ∈ range 11, ((-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ)) * (x ^ 2) ^ j -
          Real.sin x) := by
    rw [← P_sub_taylor]; ring
  rw [key]
  calc _ ≤ |x * ∑ k ∈ range 11, (q.getD k 0 : ℝ) * (x ^ 2) ^ k| +
        |x * ∑ j ∈ range 11, ((-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ)) * (x ^ 2) ^ j -
          Real.sin x| := abs_add_le _ _
    _ ≤ |x| * 3.489e-18 + 6e-24 * |x| := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hq (abs_nonneg x))
          (by rw [abs_sub_comm]; exact hT.trans hrem)
    _ ≤ 3.49e-18 * |x| := by nlinarith [abs_nonneg x]

/-- fdlibm's comment claims `|sin x / x - P(x)/x| ≤ 2^-58` on [-π/4, π/4]; it is false. -/
theorem fdlibm_claim_false :
    ¬ ∀ x : ℝ, |x| ≤ Real.pi / 4 → |P x - Real.sin x| ≤ |x| / 2 ^ 58 := by
  intro h
  have hx : |(0.765446297 : ℝ)| ≤ Real.pi / 4 := by
    rw [abs_of_pos (by norm_num)]; linarith [Real.pi_gt_d4]
  have h1 := h _ hx
  rw [abs_of_pos (by norm_num : (0:ℝ) < 0.765446297)] at h1
  have h2 : (0.765446297 : ℝ) / 2 ^ 58 < Real.sin 0.765446297 - P 0.765446297 := by
    simp only [P, S, sum_range_succ, sum_range_zero, List.getD]
    norm_num
    interval (precision := 96) (degree := 40) (depth := 0)
  have := (abs_le.mp h1).1
  linarith

end MathriSpike.Sin13

#print axioms MathriSpike.Sin13.approx_error
#print axioms MathriSpike.Sin13.fdlibm_claim_false

