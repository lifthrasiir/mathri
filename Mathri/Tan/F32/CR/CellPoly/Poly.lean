/-
The accuracy of the CellPoly polynomials of `tanf` (docs/cellpoly.md, docs/tanf.md):
`u·Ps(u²)` against `sin(πu/2)` and `Pc(u²)` against `cos(πu/2)`.

With a rational `p` near `π/2`, the Taylor polynomials of `sin(p·u)` through degree `2N+1`
(`u·scpTaylor p N (u²)`) and of `cos(p·u)` through degree `2N` (`tcpTaylorC p N (u²)`) give, from a
bound `δ` on the polynomial minus the Taylor polynomial at `S = u²` (proved with `interval`),

    |u·Ps(u²) - sin(πu/2)| ≤ |u|·(δ + |p|^(2N+3)·B^(2N+2)/(2N+3)! + |π/2 - p|)
    |Pc(u²) - cos(πu/2)| ≤ δ + (|p|·B)^(2N+2)/(2N+2)! + |π/2 - p|·B          for |u| ≤ B.
-/
module

public import Mathri.Sin.F32.CR.CellPoly.Poly
public import Mathri.Real.CosTaylor
import Mathri.Sin.OddPolyApprox

@[expose] public section

namespace Mathri.Tan

open Finset Mathri.Sin

/-- The Taylor polynomial of `cos(p·√S)` through `S^N`. -/
noncomputable def tcpTaylorC (p : ℝ) (N : ℕ) (S : ℝ) : ℝ :=
  ∑ j ∈ range (N + 1), (-1 : ℝ) ^ j * p ^ (2 * j) / ((2 * j).factorial : ℝ) * S ^ j

/-- **The odd polynomial against `sin(πu/2)`.** -/
theorem tcpPolyS_err (cs : List ℝ) (N : ℕ) {p ep B δ : ℝ} (hp : |Real.pi / 2 - p| ≤ ep) {u : ℝ}
    (hu : |u| ≤ B) (hob : |scpHornR (u ^ 2) cs - scpTaylor p N (u ^ 2)| ≤ δ) :
    |u * scpHornR (u ^ 2) cs - Real.sin (Real.pi / 2 * u)| ≤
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
    have : |p| ^ (2 * N + 3) * (|u| * |u| ^ (2 * N + 2)) ≤
        |p| ^ (2 * N + 3) * (|u| * B ^ (2 * N + 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hu0) hp0
    rw [mul_div_assoc', div_mul_cancel₀ _ hf.ne']
    linarith only [this]
  have hpi : |Real.sin (p * u) - Real.sin (Real.pi / 2 * u)| ≤ ep * |u| := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [← sub_mul, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hp hu0
  have e : u * scpHornR (u ^ 2) cs - Real.sin (Real.pi / 2 * u) =
      u * (scpHornR (u ^ 2) cs - scpTaylor p N (u ^ 2)) + (u * scpTaylor p N (u ^ 2) -
        Real.sin (p * u)) + (Real.sin (p * u) - Real.sin (Real.pi / 2 * u)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_sub_comm (u * _)]
  have h1 : |u| * |scpHornR (u ^ 2) cs - scpTaylor p N (u ^ 2)| ≤ |u| * δ :=
    mul_le_mul_of_nonneg_left hob hu0
  nlinarith [hT.trans hrem]

/-- **The even polynomial against `cos(πu/2)`.** -/
theorem tcpPolyC_err (cs : List ℝ) (N : ℕ) {p ep B δ : ℝ} (hp : |Real.pi / 2 - p| ≤ ep) {u : ℝ}
    (hu : |u| ≤ B) (hob : |scpHornR (u ^ 2) cs - tcpTaylorC p N (u ^ 2)| ≤ δ) :
    |scpHornR (u ^ 2) cs - Real.cos (Real.pi / 2 * u)| ≤
      δ + (|p| * B) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ) + ep * B := by
  have hT := Mathri.Real.abs_cos_sub_taylor_le (p * u) (2 * N + 1)
  rw [Mathri.Real.cos_taylor_even] at hT
  have hs : ∑ j ∈ range (N + 1), (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) * (p * u) ^ (2 * j) =
      tcpTaylorC p N (u ^ 2) := by
    rw [tcpTaylorC]
    exact sum_congr rfl fun j _ => by rw [mul_pow, pow_mul u]; ring
  rw [hs] at hT
  have hu0 := abs_nonneg u
  have hrem : |p * u| ^ (2 * N + 1 + 1) / ((2 * N + 1 + 1).factorial : ℝ) ≤
      (|p| * B) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ) := by
    rw [show 2 * N + 1 + 1 = 2 * N + 2 by ring, abs_mul]
    gcongr
  have hpi : |Real.cos (p * u) - Real.cos (Real.pi / 2 * u)| ≤ ep * B := by
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [← sub_mul, abs_mul, abs_sub_comm]
    exact mul_le_mul hp hu hu0 ((abs_nonneg _).trans hp)
  have e : scpHornR (u ^ 2) cs - Real.cos (Real.pi / 2 * u) =
      (scpHornR (u ^ 2) cs - tcpTaylorC p N (u ^ 2)) + (tcpTaylorC p N (u ^ 2) -
        Real.cos (p * u)) + (Real.cos (p * u) - Real.cos (Real.pi / 2 * u)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_sub_comm (tcpTaylorC p N (u ^ 2))]
  linarith only [hob, hT.trans hrem, hpi]

end Mathri.Tan
