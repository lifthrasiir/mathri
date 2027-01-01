/-
Rounded products of approximations (`mR`), and the reciprocals and the coefficients in a step of the series of the logarithmic form (`iv_ok`, `cf_ok`).
-/
module

public import Mathri.F64.Ops
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
/-- A rounded product of approximations, with `c` errors of its own. -/
theorem mR {X X' Y Y' Z α β p q c : ℝ} (hX : |X| ≤ p) (hY : |Y| ≤ q) (eX : |X' - X| ≤ α / 2 ^ 53) (eY : |Y' - Y| ≤ β / 2 ^ 53) (p1 : p ≤ 64)
    (q1 : q ≤ 64) (α0 : 0 ≤ α) (α1 : α ≤ 64) (β0 : 0 ≤ β) (β1 : β ≤ 64) (c0 : 0 ≤ c) (c1 : c ≤ 3) (h : |Z - X' * Y'| ≤ c / 2 ^ 53 * |X' * Y'| + 1 / 2 ^ 900) :
    |Z - X * Y| ≤ (α * q + β * p + c * (p * q) + 1 / 2 ^ 34) / 2 ^ 53 := by
  have p0 := (abs_nonneg _).trans hX
  have q0 := (abs_nonneg _).trans hY
  have d : |X' * Y' - X * Y| ≤ (α * q + β * p + 1 / 2 ^ 40) / 2 ^ 53 := by
    rw [show X' * Y' - X * Y = (X' - X) * Y + (Y' - Y) * X + (X' - X) * (Y' - Y) by ring]
    have t := abs_add_three ((X' - X) * Y) ((Y' - Y) * X) ((X' - X) * (Y' - Y))
    simp only [abs_mul] at t
    have m1 := mul_le_mul eX hY (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul eY hX (abs_nonneg _) (by positivity)
    have m3 := mul_le_mul eX eY (abs_nonneg _) (by positivity)
    have m4 : α / 2 ^ 53 * (β / 2 ^ 53) ≤ 64 / 2 ^ 53 * (64 / 2 ^ 53) := by gcongr
    rw [le_div_iff₀ (by positivity)]
    have p53 : (0 : ℝ) < 2 ^ 53 := by positivity
    have n1 : α / 2 ^ 53 * q * 2 ^ 53 = α * q := by field_simp
    have n2 : β / 2 ^ 53 * p * 2 ^ 53 = β * p := by field_simp
    have t' := mul_le_mul_of_nonneg_right t p53.le
    have m1' := mul_le_mul_of_nonneg_right m1 p53.le
    have m2' := mul_le_mul_of_nonneg_right m2 p53.le
    have m3' := mul_le_mul_of_nonneg_right (m3.trans m4) p53.le
    norm_num at t' m1' m2' m3' n1 n2 ⊢
    linarith only [t', m1', m2', m3', n1, n2]
  have m : |X * Y| ≤ p * q := by rw [abs_mul]; exact mul_le_mul hX hY (abs_nonneg _) p0
  have m' : |X' * Y'| ≤ p * q + 1 / 2 ^ 38 := by
    have := abs_sub_abs_le_abs_sub (X' * Y') (X * Y)
    have a1 := mul_le_mul α1 q1 q0 (by norm_num)
    have a2 := mul_le_mul β1 p1 p0 (by norm_num)
    have e : (α * q + β * p + 1 / 2 ^ 40) / 2 ^ 53 ≤ 1 / 2 ^ 38 := by
      rw [div_le_iff₀ (by positivity)]; norm_num at a1 a2 ⊢; linarith only [a1, a2]
    linarith only [this, d, m, e]
  have t := abs_sub_le Z (X' * Y') (X * Y)
  have k := mul_le_mul_of_nonneg_left m' (by positivity : 0 ≤ c / 2 ^ 53)
  have g : (α * q + β * p + c * (p * q) + 1 / 2 ^ 34) / 2 ^ 53 = (α * q + β * p + 1 / 2 ^ 40) / 2 ^ 53 + c / 2 ^ 53 * (p * q) + (1 / 2 ^ 34 - 1 / 2 ^ 40) / 2 ^ 53 := by ring
  have k3 : c / 2 ^ 53 * (1 / 2 ^ 38) = c * (1 / 2 ^ 38) / 2 ^ 53 := by ring
  have k4 : c * (1 / 2 ^ 38) / 2 ^ 53 ≤ 3 * (1 / 2 ^ 38) / 2 ^ 53 := by gcongr
  rw [mul_add, k3] at k
  rw [g]
  have k5 : 3 * (1 / 2 ^ 38) / 2 ^ 53 + 1 / 2 ^ 900 ≤ (1 / 2 ^ 34 - 1 / 2 ^ 40 : ℝ) / 2 ^ 53 := by norm_num
  linarith only [t, k, k4, k5, d, h]

/-- The reciprocal of a rounded sum. -/
theorem iv_ok {a k : Binary64} (fa : Fin64 a) (fk : Fin64 k) (a0 : 0 < val a) (a1 : val a ≤ 1) (k1 : 2 ≤ val k) (k2 : val k ≤ 64) :
    Fin64 (a + k) ∧ 1 ≤ val (a + k) ∧ val (a + k) ≤ 66 ∧ |1 / val (a + k) - 1 / (val a + val k)| ≤ (1 / val k + 1 / 2 ^ 34) / 2 ^ 53 := by
  have s0 : 0 < val a + val k := by linarith only [a0, k1]
  obtain ⟨f, -, h⟩ := op_add fa fk (by rw [abs_of_pos s0]; exact (show _ ≤ (65 : ℝ) by linarith only [a1, k2]).trans (by norm_num))
  rw [abs_of_pos s0] at h
  have h' := abs_le.1 h
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
  have l : 1 ≤ val (a + k) := by linarith only [h'.1, a0, a1, k1, k2, t]
  have u : val (a + k) ≤ 66 := by linarith only [h'.2, a1, k2, t]
  refine ⟨f, l, u, ?_⟩
  have v0 : 0 < val (a + k) := by linarith only [l]
  have k0 : 0 < val k := by linarith only [k1]
  rw [show 1 / val (a + k) - 1 / (val a + val k) = -((val (a + k) - (val a + val k)) / (val (a + k) * (val a + val k))) by field_simp; ring, abs_neg, abs_div,
    abs_of_pos (mul_pos v0 s0), div_le_iff₀ (mul_pos v0 s0)]
  have e : 1 / val k * (val a + val k) = 1 + val a / val k := by field_simp; ring
  have q : 0 < val a / val k := div_pos a0 k0
  have p : val (a + k) ≥ (val a + val k) * (1 - 1 / 2 ^ 52) := by linarith only [h'.1, t, a0, k1]
  have m1 : (val a + val k) * (1 - 1 / 2 ^ 52) ≤ val (a + k) * ((val a + val k) * (1 / val k)) := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (val a + val k) * (1 / val k) by linarith only [e, q]) v0.le
    linarith only [this, p]
  have m2 : val a + val k ≤ val (a + k) * (val a + val k) := le_mul_of_one_le_left s0.le l
  have g : (1 / val k + 1 / 2 ^ 34) / 2 ^ 53 * (val (a + k) * (val a + val k)) =
      1 / 2 ^ 53 * (val (a + k) * ((val a + val k) * (1 / val k))) + 1 / 2 ^ 87 * (val (a + k) * (val a + val k)) := by ring
  rw [g]
  linarith only [h, m1, m2, t, a0, k1]

/-- A coefficient `(k - b) x j`, `j` the value its constant is near. -/
theorem cf_ok {b x k c : Binary64} {S j : ℝ} (fb : Fin64 b) (fx : Fin64 x) (fk : Fin64 k) (fc : Fin64 c) (b0 : 0 < val b) (b1 : val b ≤ 2 ^ 300)
    (x0 : 0 < val x) (x1 : val x ≤ 1) (k1 : 2 ≤ val k) (k2 : val k ≤ 64) (j0 : 0 < j) (j1 : j ≤ 1 / 2) (hT : |(val k - val b) * val x| ≤ 64)
    (hS : |(val k - val b) * val x * j| ≤ S) (S1 : S ≤ 1) (hc : |val c - j| ≤ j / 2 ^ 53) :
    Fin64 ((k - b) * x * c) ∧ |val ((k - b) * x * c) - (val k - val b) * val x * j| ≤ (4 * S + 1 / 2 ^ 32) / 2 ^ 53 := by
  have k0 : 0 < val k := by linarith only [k1]
  have B : |val k - val b| ≤ 2 ^ 301 := abs_le.2 ⟨by linarith only [b1, k1], by linarith only [b0, k2, show (64 : ℝ) ≤ 2 ^ 301 by norm_num]⟩
  obtain ⟨f1, -, h1⟩ := op_sub fk fb (B.trans (by norm_num))
  obtain ⟨T, eT⟩ : ∃ T, T = (val k - val b) * val x := ⟨_, rfl⟩
  rw [← eT] at hT hS ⊢
  have n1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have d1 : |val (k - b) * val x - T| ≤ 1 / 2 ^ 53 * |T| + 1 / 2 ^ 1000 := by
    rw [eT, ← sub_mul, abs_mul, abs_mul, abs_of_pos x0]
    have := mul_le_mul_of_nonneg_right h1 x0.le
    have := mul_le_mul_of_nonneg_left x1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1000)
    linarith only [‹|val (k - b) - (val k - val b)| * val x ≤ _›, this]
  have a1 := abs_sub_abs_le_abs_sub (val (k - b) * val x) T
  have a2 : |val (k - b) * val x| ≤ 65 := by linarith only [a1, d1, hT, n1]
  obtain ⟨f2, -, h2⟩ := op_mul f1 fx (a2.trans (by norm_num))
  have d2 : |val ((k - b) * x) - T| ≤ (2 * |T| + 1 / 2 ^ 40) / 2 ^ 53 := by
    have := abs_sub_le (val ((k - b) * x)) (val (k - b) * val x) T
    linarith only [this, h2, d1, a1, hT, n1]
  have a3 := abs_sub_abs_le_abs_sub (val ((k - b) * x)) T
  have a4 : |val ((k - b) * x)| ≤ 65 := by linarith only [a3, d2, hT]
  have c1 : |val c| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val c) j
    rw [abs_of_pos j0] at this
    linarith only [this, hc, j1, j0]
  have a5 : |val ((k - b) * x) * val c| ≤ 65 := by
    rw [abs_mul]; have := mul_le_mul a4 c1 (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨f3, -, h3⟩ := op_mul f2 fc (a5.trans (by norm_num))
  refine ⟨f3, ?_⟩
  rw [abs_mul, abs_of_pos j0] at hS
  have D : |val ((k - b) * x) * val c - T * j| ≤ (3 * (|T| * j) + 1 / 2 ^ 34) / 2 ^ 53 := by
    rw [show val ((k - b) * x) * val c - T * j = (val ((k - b) * x) - T) * j + val ((k - b) * x) * (val c - j) by ring]
    have t := abs_add_le ((val ((k - b) * x) - T) * j) (val ((k - b) * x) * (val c - j))
    rw [abs_mul, abs_mul, abs_of_pos j0] at t
    have m1 := mul_le_mul_of_nonneg_right d2 j0.le
    have m2 := mul_le_mul (show |val ((k - b) * x)| ≤ |T| + 1 / 2 ^ 40 by linarith only [a3, d2, hT]) hc (abs_nonneg _) (by positivity)
    have z : 0 ≤ |T| * j := by positivity
    linarith only [t, m1, m2, j1, z]
  have A := abs_sub_abs_le_abs_sub (val ((k - b) * x) * val c) (T * j)
  rw [abs_mul T j, abs_of_pos j0] at A
  have := abs_sub_le (val ((k - b) * x * c)) (val ((k - b) * x) * val c) (T * j)
  linarith only [this, h3, D, A, hS, S1, n1]

end Mathri.Special.BetaincInv.F64
