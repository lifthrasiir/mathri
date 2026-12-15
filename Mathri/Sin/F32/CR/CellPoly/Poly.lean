/-
The accuracy of the CellPoly polynomial of `sinf` and `cosf` (docs/cellpoly.md): `u·P(u²)` against
`sin(πu)`, where `P(S) = Σ ck·S^k` (`scpHornR`) approximates `sin(π√S)/√S`.

With a rational `p` near `π`, the Taylor polynomial of `sin(p·u)` through degree `2N+1` is
`u·Σ_{j≤N} (-1)^j p^(2j+1)/(2j+1)!·(u²)^j` (`scpTaylor`), so a bound `δ` on
`|P(S) - scpTaylor p N S|` for `S = u²` (which an instance proves with `interval`, on the difference
expanded into monomials of `S`) gives

    |u·P(u²) - sin(πu)| ≤ |u|·(δ + |p|^(2N+3)·B^(2N+2)/(2N+3)! + |π - p|)     for |u| ≤ B

(`scpPoly_err`): the Taylor remainder, and `|sin(πu) - sin(pu)| ≤ |π - p|·|u|`.
-/
module

public import Mathri.Sin.F32.CR.CellPoly.Ker
public import Mathri.Real.SinTaylor
import Mathri.Sin.OddPolyApprox

@[expose] public section

namespace Mathri.Sin

open Finset

/-- The Taylor polynomial of `sin(p·√S)/√S` through `S^N`. -/
noncomputable def scpTaylor (p : ℝ) (N : ℕ) (S : ℝ) : ℝ :=
  ∑ j ∈ range (N + 1), (-1 : ℝ) ^ j * p ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) * S ^ j

/-- **The polynomial against `sin(πu)`.** -/
theorem scpPoly_err (cs : List ℝ) (N : ℕ) {p ep B δ : ℝ} (hp : |Real.pi - p| ≤ ep) {u : ℝ}
    (hu : |u| ≤ B) (hob : |scpHornR (u ^ 2) cs - scpTaylor p N (u ^ 2)| ≤ δ) :
    |u * scpHornR (u ^ 2) cs - Real.sin (Real.pi * u)| ≤
      |u| * (δ + |p| ^ (2 * N + 3) * B ^ (2 * N + 2) / ((2 * N + 3).factorial : ℝ) + ep) := by
  have hT := Mathri.Real.abs_sin_sub_taylor_le (p * u) (2 * N + 2)
  rw [sum_range_succ, Mathri.Kernel.sin_taylor_odd] at hT
  have h0 : iteratedDeriv (2 * N + 2) Real.sin 0 = 0 := by
    rw [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    unfold FloatLib.Numerics.Enclosure.sinCoefficient; rw [ite_eq_left (by omega)]; simp
  rw [h0, zero_mul, zero_div, add_zero] at hT
  have hs : ∑ j ∈ range (N + 1), (-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ) * (p * u) ^ (2 * j + 1) =
      u * scpTaylor p N (u ^ 2) := by
    rw [scpTaylor, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [hs] at hT
  have hu0 := abs_nonneg u
  have hrem : |p * u| ^ (2 * N + 2 + 1) / ((2 * N + 2 + 1).factorial : ℝ) ≤
      |u| * (|p| ^ (2 * N + 3) * B ^ (2 * N + 2) / ((2 * N + 3).factorial : ℝ)) := by
    rw [show 2 * N + 2 + 1 = 2 * N + 3 by ring, abs_mul, mul_pow,
      show |u| ^ (2 * N + 3) = |u| * |u| ^ (2 * N + 2) by ring]
    have : |u| ^ (2 * N + 2) ≤ B ^ (2 * N + 2) := pow_le_pow_left₀ hu0 hu _
    have hf : (0 : ℝ) < ((2 * N + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [div_le_iff₀ hf]
    have hp0 : 0 ≤ |p| ^ (2 * N + 3) := by positivity
    have : |p| ^ (2 * N + 3) * (|u| * |u| ^ (2 * N + 2)) ≤ |p| ^ (2 * N + 3) * (|u| * B ^ (2 * N + 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hu0) hp0
    rw [mul_div_assoc', div_mul_cancel₀ _ hf.ne']
    linarith only [this]
  have hpi : |Real.sin (p * u) - Real.sin (Real.pi * u)| ≤ ep * |u| := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [← sub_mul, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hp hu0
  have e : u * scpHornR (u ^ 2) cs - Real.sin (Real.pi * u) =
      u * (scpHornR (u ^ 2) cs - scpTaylor p N (u ^ 2)) + (u * scpTaylor p N (u ^ 2) - Real.sin (p * u)) +
        (Real.sin (p * u) - Real.sin (Real.pi * u)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_sub_comm (u * _)]
  have h1 : |u| * |scpHornR (u ^ 2) cs - scpTaylor p N (u ^ 2)| ≤ |u| * δ :=
    mul_le_mul_of_nonneg_left hob hu0
  nlinarith [hT.trans hrem]

end Mathri.Sin
