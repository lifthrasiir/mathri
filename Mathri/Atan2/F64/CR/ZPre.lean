/-
The real facts of the two-stage binary64 `atan2` and `atan2pi` (`z2_pre`): the result is
`f = Cs + σ·κ·arctan Q`, `Q = A/B`; with the row's `t` and `H = σ·(Q - t)/(1 + t·Q)` it is
`Cs + σ·κ·arctan t + κ·arctan H`, `|H| ≤ 1/128`, and every part is bounded against `|f|`.
-/
module

public import Mathri.F64.Ops
import Mathri.Real.Atan
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan2

set_option exponentiation.threshold 2000

/-- What the row's words `h`, `l` and its `t` are, against the quotient `Q`: `σ·κ·arctan t` for
`t` close to `Q`, or all zero for a small `Q`. -/
def Z2At (κ σ Q t h l : ℝ) : Prop :=
  (t = 0 ∧ h = 0 ∧ l = 0 ∧ Q ≤ 1 / 128) ∨
    (1 / 2 ^ 10 ≤ t ∧ t ≤ 1 ∧ |Q - t| ≤ t / 65 ∧
      |h + l - σ * (κ * Real.arctan t)| ≤ Real.arctan t / 2 ^ 99 ∧ |l| ≤ |h| / 2 ^ 52)

private theorem arctan_lo {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : q / 2 ≤ Real.arctan q := by
  refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan h0)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith only [h0, h1]

theorem z2_pre {κ σ Q t h l Cs f : ℝ} (hκ0 : 3 / 10 ≤ κ) (hσ : σ = 1 ∨ σ = -1)
    (hQ0 : 1 / 2 ^ 60 ≤ Q) (hQ1 : Q ≤ 1) (hT : Z2At κ σ Q t h l)
    (hf : f = Cs + σ * (κ * Real.arctan Q)) (hAF : κ * Real.arctan Q ≤ |f|) :
    f = Cs + σ * (κ * Real.arctan t) + κ * Real.arctan (σ * (Q - t) / (1 + t * Q)) ∧
      |σ * (Q - t) / (1 + t * Q)| ≤ 1 / 128 ∧
      κ * |σ * (Q - t) / (1 + t * Q)| ≤ 101 / 100 * |f| ∧
      0 ≤ Real.arctan t ∧ Real.arctan t ≤ 79 / 100 ∧ κ * Real.arctan t ≤ 11 / 10 * |f| ∧
      |h + l - σ * (κ * Real.arctan t)| ≤ Real.arctan t / 2 ^ 99 ∧ |l| ≤ |h| / 2 ^ 52 ∧
      1 / 2 ^ 63 ≤ |f| ∧ Q ≤ 7 * |f| ∧
      ((t = 0 ∧ h = 0) ∨
        (1 / 2 ^ 15 ≤ |h| ∧ 2 * (κ * |σ * (Q - t) / (1 + t * Q)|) ≤ |h|)) := by
  have hq0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ0
  have hA := arctan_lo hq0.le hQ1
  have hAκ := mul_le_mul_of_nonneg_right hκ0 (show 0 ≤ Real.arctan Q by linarith only [hA, hq0])
  have hσa : ∀ v, |σ * v| = |v| := fun v => by rcases hσ with h | h <;> rw [h] <;> simp
  have hF0 : 1 / 2 ^ 63 ≤ |f| := by linarith only [hA, hAκ, hAF, hQ0]
  have hQF : Q ≤ 7 * |f| := by linarith only [hA, hAκ, hAF, abs_nonneg f]
  have ht : 0 ≤ t ∧ t ≤ 1 := by
    rcases hT with ⟨h0, -⟩ | ⟨h0, h1, -⟩
    · rw [h0]; norm_num
    · exact ⟨le_trans (by positivity) h0, h1⟩
  have htQ : 0 ≤ t * Q := mul_nonneg ht.1 hq0.le
  have hD : 0 < 1 + t * Q := by linarith only [htQ]
  have hsub := Mathri.Real.arctan_sub_eq (q := Q) (t := t) (by nlinarith only [htQ])
  rw [mul_comm Q t] at hsub
  set g := (Q - t) / (1 + t * Q) with hg
  have eH : σ * (Q - t) / (1 + t * Q) = σ * g := by rw [hg]; ring
  rw [eH, hσa]
  have hga : |g| = |Q - t| / (1 + t * Q) := by rw [hg, abs_div, abs_of_pos hD]
  have e1 : f = Cs + σ * (κ * Real.arctan t) + κ * Real.arctan (σ * g) := by
    have : Real.arctan (σ * g) = σ * Real.arctan g := by
      rcases hσ with h | h <;> rw [h] <;> simp [Real.arctan_neg]
    rw [this, ← hsub, hf]; ring
  have hθ0 : 0 ≤ Real.arctan t := Real.arctan_nonneg.2 ht.1
  have hθ1 : Real.arctan t ≤ 79 / 100 := by
    have h1 := Real.arctan_mono ht.2
    rw [Real.arctan_one] at h1
    have h2 := Real.pi_lt_d2
    linarith only [h1, h2]
  -- `|g|` against `arctan Q`
  have hgb : |g| ≤ 1 / 128 ∧ |g| ≤ 101 / 100 * Real.arctan Q := by
    rcases hT with ⟨h0, -, -, h3⟩ | ⟨h0, h1, h2, -⟩
    · have : |g| = Q := by rw [hga, h0]; simp [abs_of_pos hq0]
      rw [this]
      refine ⟨h3, ?_⟩
      have k := Mathri.Real.div_one_add_sq_le_arctan hq0.le
      rw [div_le_iff₀ (by positivity)] at k
      have k2 : Q ^ 2 ≤ 1 / 100 := by nlinarith only [h3, hq0]
      have k3 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ Real.arctan Q by linarith only [hA, hq0])
      linarith only [k, k3]
    · have k1 := (abs_le.1 h2).1
      have k2 : |g| ≤ t / 65 := by
        rw [hga, div_le_iff₀ hD]
        have := mul_nonneg ht.1 htQ
        linarith only [this, h2]
      refine ⟨?_, by linarith only [k2, k1, hA, ht.1]⟩
      rw [hga, div_le_iff₀ hD]
      have := mul_le_mul_of_nonneg_left (show 64 / 65 * t ≤ Q by linarith only [k1]) ht.1
      nlinarith only [this, h2, sq_nonneg (t - 1)]
  have hθQ : Real.arctan t ≤ Real.arctan Q + |g| := by
    have h1 := (abs_le.1 (Mathri.Real.abs_arctan_le g)).1
    linarith only [h1, hsub]
  have hκp : 0 ≤ κ := by linarith only [hκ0]
  have hκg : κ * |g| ≤ 101 / 100 * |f| := by
    have := mul_le_mul_of_nonneg_left hgb.2 hκp; linarith only [this, hAF]
  refine ⟨e1, hgb.1, hκg, hθ0, hθ1, ?_, ?_, ?_, hF0, hQF, ?_⟩
  · rcases hT with ⟨h0, -⟩ | ⟨h0, h1, h2, -⟩
    · rw [h0, Real.arctan_zero, mul_zero]; positivity
    · have k1 := (abs_le.1 h2).1
      have k2 : |g| ≤ t / 65 := by
        rw [hga, div_le_iff₀ hD]
        have := mul_nonneg ht.1 htQ
        linarith only [this, h2]
      have k3 : Real.arctan t ≤ 11 / 10 * Real.arctan Q := by linarith only [hθQ, k2, k1, hA, ht.1]
      have := mul_le_mul_of_nonneg_left k3 hκp
      linarith only [this, hAF]
  · rcases hT with ⟨h0, h1, h2, -⟩ | ⟨-, -, -, h3, -⟩
    · rw [h0, h1, h2]; simp
    · exact h3
  · rcases hT with ⟨h0, h1, h2, -⟩ | ⟨-, -, -, -, h3⟩
    · rw [h1, h2]; simp
    · exact h3
  · rcases hT with ⟨h0, h1, -⟩ | ⟨h0, h1, h2, h3, h4⟩
    · exact Or.inl ⟨h0, h1⟩
    · right
      have k2 : |g| ≤ t / 65 := by
        rw [hga, div_le_iff₀ hD]
        have := mul_nonneg ht.1 htQ
        linarith only [this, h2]
      have k3 := arctan_lo ht.1 ht.2
      have k4 : κ * Real.arctan t = |σ * (κ * Real.arctan t)| := by
        rw [hσa, abs_of_nonneg (mul_nonneg hκp hθ0)]
      have k5 := abs_sub (h + l) (h + l - σ * (κ * Real.arctan t))
      rw [sub_sub_cancel, ← k4] at k5
      have k6 := abs_add_le h l
      have k7 := mul_le_mul_of_nonneg_left k3 hκp
      have k8 := mul_le_mul_of_nonneg_left k2 hκp
      have k9 := mul_le_mul_of_nonneg_right hκ0 hθ0
      have k10 := mul_le_mul_of_nonneg_right hκ0 ht.1
      constructor <;> linarith only [k5, k6, k7, k8, k9, k10, h3, h4, h0, k3, ht.1, abs_nonneg h]

end Mathri.Atan2
