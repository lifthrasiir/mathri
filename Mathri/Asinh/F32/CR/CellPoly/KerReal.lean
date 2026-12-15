/-
The real-number steps of the CellPoly logarithm's error (`Mathri.Asinh.cpLog_spec`): `log(1 + x)`
is `(1 + 2^-48)`-Lipschitz above `-2^-49`, `log(1 + u) = k·log 2 + log t_j + log(1 + ρ)`, the
regimes of `k` (`cp_regime`), and the final sum (`cp_final`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000

/-- `log(1 + x)` is `(1 + 2^-48)`-Lipschitz above `-2^-49`. -/
theorem cp_log_lip {a b : ℝ} (ha : -(1 / 2 ^ 49) ≤ a) (hb : -(1 / 2 ^ 49) ≤ b) :
    |Real.log (1 + a) - Real.log (1 + b)| ≤ |a - b| * (1 + 1 / 2 ^ 48) := by
  have ha0 : 0 < 1 + a := by linarith only [ha]
  have hb0 : 0 < 1 + b := by linarith only [hb]
  have k1 : Real.log (1 + a) - Real.log (1 + b) ≤ (a - b) / (1 + b) := by
    rw [← Real.log_div ha0.ne' hb0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [show (1 + a) / (1 + b) - 1 = (a - b) / (1 + b) by field_simp; ring] at this
    exact this
  have k2 : Real.log (1 + b) - Real.log (1 + a) ≤ (b - a) / (1 + a) := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [show (1 + b) / (1 + a) - 1 = (b - a) / (1 + a) by field_simp; ring] at this
    exact this
  have q : ∀ {c d : ℝ}, -(1 / 2 ^ 49) ≤ d → (c - d) / (1 + d) ≤ |c - d| * (1 + 1 / 2 ^ 48) := by
    intro c d hd
    have hd0 : 0 < 1 + d := by linarith only [hd]
    rw [div_le_iff₀ hd0]
    have h1 := le_abs_self (c - d)
    have h2 := abs_nonneg (c - d)
    nlinarith only [h1, h2, hd]
  rw [abs_le]
  constructor
  · have := q (c := b) (d := a) ha
    rw [abs_sub_comm] at this
    linarith only [k2, this]
  · exact k1.trans (q hb)

/-- The last step, on real numbers. -/
theorem cp_final {y AB L D R ρ eδ : ℝ} (hy : |y - AB| ≤ |AB| / 2 ^ 52 + 1 / 2 ^ 1000)
    (hD : |AB - L| ≤ D)
    (hDd : D = 132 / 2 ^ 80 + 1 / 2 ^ 87 + (21 / 10 * |R| / 2 ^ 52 + 1 / 2 ^ 990) +
      |R - ρ| * (1 + 1 / 2 ^ 48) + (134 / 2 ^ 44 + 102 / 100 * |R| + 1 / 2 ^ 990) / 2 ^ 52 +
      1 / 2 ^ 1000)
    (hR : |R - ρ| ≤ 31 / 10 / 2 ^ 53 * |ρ| + 1001 / 1000 * eδ + 1 / 2 ^ 999)
    (hreg : (eδ = 0 ∧ |ρ| ≤ 65 / 64 * L ∧ 1 / 2 ^ 14 ≤ L) ∨
      (0 ≤ eδ ∧ eδ ≤ 2 / 2 ^ 52 ∧ |ρ| ≤ 1 / 128 ∧ 49 / 100 ≤ L)) :
    |y - L| ≤ 13 / 2 / 2 ^ 52 * L := by
  have hRR : |R| ≤ |ρ| + |R - ρ| := by
    have := abs_sub_abs_le_abs_sub R ρ; linarith only [this]
  have hAB : |AB| ≤ |L| + D := by
    have := abs_sub_abs_le_abs_sub AB L; linarith only [this, hD]
  have t := abs_sub_le y AB L
  have h0 := abs_nonneg (R - ρ)
  have h1 := abs_nonneg ρ
  rcases hreg with ⟨he, hρ, hL⟩ | ⟨he0, he, hρ, hL⟩
  · rw [abs_of_pos (show (0 : ℝ) < L by linarith only [hL])] at hAB
    rw [he] at hR
    subst hDd
    linarith only [hy, hD, hR, hRR, hAB, t, h0, h1, hρ, hL]
  · rw [abs_of_pos (show (0 : ℝ) < L by linarith only [hL])] at hAB
    subst hDd
    linarith only [hy, hD, hR, hRR, hAB, t, h0, h1, hρ, hL, he, he0]

/-- The regimes of the final bound: `k = 0` (then `r` is relatively close to `ρ`), or `k ≥ 1`
(then `log(1 + u) ≥ 0.49`). -/
theorem cp_regime {U ρ eδ : ℝ} {k j : ℕ} (hj : j < 128) (hU0 : 1 / 2 ^ 13 ≤ U)
    (hρ : 1 + U = 2 ^ k * (1 + j / 128) * (1 + ρ)) (hρ1 : -(1 / 2 ^ 52) ≤ ρ) (hρ2 : ρ ≤ 1 / 128)
    (he0 : 0 ≤ eδ) (hek : k = 0 → eδ = 0) (he2 : eδ ≤ 2 / 2 ^ 52) :
    (eδ = 0 ∧ |ρ| ≤ 65 / 64 * Real.log (1 + U) ∧ 1 / 2 ^ 14 ≤ Real.log (1 + U)) ∨
      (0 ≤ eδ ∧ eδ ≤ 2 / 2 ^ 52 ∧ |ρ| ≤ 1 / 128 ∧ 49 / 100 ≤ Real.log (1 + U)) := by
  have hU1 : 0 < 1 + U := by linarith only [hU0]
  have hLb := (Mathri.Real.log_bounds hU1).1
  have hρa : |ρ| ≤ 1 / 128 := by rw [abs_le]; constructor <;> linarith only [hρ1, hρ2]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- `1 - 1/(1 + U)` from a lower bound of `1 + U`
  have low : ∀ X : ℝ, 0 < X → X ≤ 1 + U → 1 - 1 / X ≤ Real.log (1 + U) := by
    intro X hX hXU
    have := one_div_le_one_div_of_le hX hXU
    linarith only [this, hLb]
  by_cases hk0 : k = 0
  · left
    refine ⟨hek hk0, ?_⟩
    rw [hk0, pow_zero, one_mul] at hρ
    by_cases hj0' : j = 0
    · rw [hj0'] at hρ
      norm_num at hρ
      have hρU : ρ = U := by linarith only [hρ]
      rw [hρU] at hρ2 ⊢
      have hL := low (1 + U) hU1 le_rfl
      have e : 1 - 1 / (1 + U) = U / (1 + U) := by field_simp; ring
      rw [e] at hL
      have h1 : U * (128 / 129) ≤ U / (1 + U) := by
        rw [le_div_iff₀ hU1]; nlinarith only [hρ2, hU0]
      rw [abs_of_pos (by linarith only [hU0])]
      constructor
      · linarith only [h1, hL, hU0]
      · linarith only [h1, hL, hU0]
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      have hX : 1 + 1 / 129 ≤ 1 + U := by
        rw [hρ]
        have a : (1 : ℝ) + 1 / 128 ≤ 1 + j / 128 := by linarith only [hj1]
        have b : (1 : ℝ) - 1 / 2 ^ 52 ≤ 1 + ρ := by linarith only [hρ1]
        have := mul_le_mul a b (by norm_num) (by linarith only [hj0])
        linarith only [this]
      have hL := low (1 + 1 / 129) (by norm_num) hX
      constructor
      · linarith only [hL, hρa]
      · linarith only [hL]
  · right
    refine ⟨he0, he2, hρa, ?_⟩
    have hK : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hX : 2 * (1 - 1 / 2 ^ 52) ≤ 1 + U := by
      rw [hρ]
      have a : (2 : ℝ) * 1 ≤ 2 ^ k * (1 + j / 128) :=
        mul_le_mul hK (by linarith only [hj0]) (by norm_num) (by positivity)
      have b : (1 : ℝ) - 1 / 2 ^ 52 ≤ 1 + ρ := by linarith only [hρ1]
      have := mul_le_mul a b (by norm_num) (by positivity)
      linarith only [this]
    have hL := low (2 * (1 - 1 / 2 ^ 52)) (by norm_num) hX
    norm_num at hL ⊢
    linarith only [hL]

/-- `log(1 + u) = k·log 2 + log t_j + log(1 + ρ)`. -/
theorem cp_log_split {U ρ : ℝ} {k j : ℕ} (hρ : 1 + U = 2 ^ k * (1 + j / 128) * (1 + ρ))
    (hρ1 : -(1 / 2 ^ 52) ≤ ρ) :
    Real.log (1 + U) = k * Real.log 2 + Real.log (1 + j / 128) + Real.log (1 + ρ) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [hρ, Real.log_mul (by positivity) (by linarith only [hρ1]),
    Real.log_mul (by positivity) (by positivity), Real.log_pow]

/-- An integer multiple of `2^-44` of magnitude at most `M ≤ 2^8`, as an integer. -/
theorem cp_int44 {x : ℝ} {n : ℤ} (hn : x = n / 2 ^ 44) {M : ℕ} (hM : |x| ≤ M) :
    |n| ≤ M * 2 ^ 44 := by
  have : |(n : ℝ)| ≤ M * 2 ^ 44 := by
    rw [hn, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 44), div_le_iff₀ (by positivity)]
      at hM
    exact hM
  rw [← Int.cast_abs] at this
  exact_mod_cast this

end Mathri.Asinh
