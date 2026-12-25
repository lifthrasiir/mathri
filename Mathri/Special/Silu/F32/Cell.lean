/-
The statement of the table-maker's-dilemma axioms of `siluf` and `geluf` (`Mathri.TMD.siluf_cell`,
`Mathri.TMD.geluf_cell`), and the neighbours of `|x|` and `|x|/2` on the 25-bit grid of
`Mathri.F32.g25` for a binary32 `x`.
-/
module

public import Mathri.F32.Cell
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Special.Silu

open Mathri.F32 FloatLib.Floats

/-- For every finite binary32 `x` with `2^-26 ≤ |x|` and `lo < x < hi`: when `near` lists the word
of `x` with `n`, `|F(x)|` lies strictly between the points `n` and `n + 1` of the 25-bit grid;
otherwise some such cell holds it with the margin `2^-48·|F(x)|` on both sides. -/
def ActCell (F : ℝ → ℝ) (lo hi : ℝ) (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 2 ^ 26 ≤ |val x| → lo < val x → val x < hi →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < |F (val x)| ∧ |F (val x)| < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < |F (val x)| - 1 / 2 ^ 48 * |F (val x)| ∧
        |F (val x)| + 1 / 2 ^ 48 * |F (val x)| < g25 (n + 1)

/-- The spacing of the grid is at least `2^-25` of either end. -/
theorem g25_step (n : ℕ) :
    g25 n * (1 + 1 / 2 ^ 25) ≤ g25 (n + 1) ∧ g25 n ≤ g25 (n + 1) * (1 - 1 / 2 ^ 25) := by
  obtain ⟨N, K, -, hN, -, -, hg⟩ := g25_scale n
  have h0 := hg 0 (by norm_num) (by omega)
  have h1 := hg 1 (by norm_num) (by omega)
  simp only [Nat.add_zero] at h0
  have hK : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have hN' : (N : ℝ) + 1 ≤ 2 ^ 25 := by exact_mod_cast hN
  rw [h0, h1]
  push_cast
  constructor
  · have : (N : ℝ) * (1 + 1 / 2 ^ 25) ≤ N + 1 := by
      have : (N : ℝ) * (1 / 2 ^ 25) ≤ 1 := by linarith only [hN']
      linarith only [this]
    have := mul_le_mul_of_nonneg_right this hK.le
    linarith only [this]
  · have : (N : ℝ) ≤ (N + 1) * (1 - 1 / 2 ^ 25) := by linarith only [hN']
    have := mul_le_mul_of_nonneg_right this hK.le
    linarith only [this]

/-- The first three points are at most `2^-149`. -/
theorem g25_le2 {n : ℕ} (h : n ≤ 2) : g25 n ≤ 2 ^ (-149 : ℤ) := by
  unfold g25
  rw [ite_eq_left (by omega)]
  have : (n : ℝ) ≤ 2 := by exact_mod_cast h
  calc (n : ℝ) * 2 ^ (-150 : ℤ) ≤ 2 * 2 ^ (-150 : ℤ) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = 2 ^ (-149 : ℤ) := by norm_num

/-- The others are at least that. -/
theorem g25_ge2 {n : ℕ} (h : 2 ≤ n) : (2 : ℝ) ^ (-149 : ℤ) ≤ g25 n := by
  unfold g25
  by_cases hn : n < 2 ^ 24
  · rw [ite_eq_left hn]
    have : (2 : ℝ) ≤ n := by exact_mod_cast h
    calc (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by norm_num
      _ ≤ n * 2 ^ (-150 : ℤ) := mul_le_mul_of_nonneg_right this (by positivity)
  · rw [ite_eq_right hn]
    have h1 : (2 : ℝ) ^ 24 ≤ ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) := by
      have : 2 ^ 24 ≤ 2 ^ 24 + n % 2 ^ 24 := Nat.le_add_right _ _
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ (-150 : ℤ) ≤ 2 ^ (((n / 2 ^ 24 : ℕ) : ℤ) - 151) :=
      zpow_le_zpow_right₀ (by norm_num) (by have : 1 ≤ n / 2 ^ 24 := by omega
                                            omega)
    calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ 24 * 2 ^ (-150 : ℤ) := by norm_num
      _ ≤ ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) * 2 ^ (((n / 2 ^ 24 : ℕ) : ℤ) - 151) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)

/-- The magnitude of a subnormal word. -/
private theorem abs_val_sub {x : Binary32}
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 23) :
    |val x| = ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) * 2 ^ (-149 : ℤ) := by
  have hw := bits32_lt x
  rw [val_of_word_sub x (by omega), abs_mul, abs_mul]
  have e : ExecFloat.Binary.toNatBits x % 2 ^ 23 = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
  rw [e, Nat.abs_cast, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-149 : ℤ))]
  split_ifs
  · rw [abs_neg, abs_one, one_mul]
  · rw [abs_one, one_mul]

/-- `|x|` is a point of the grid, not the first. -/
theorem abs_on_g25 {x : Binary32} (hx : Fin32 x) (h0 : val x ≠ 0) : ∃ n, g25 (n + 1) = |val x| := by
  have hz := word_nonzero hx h0
  have hw := bits32_lt x
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 31 with hwd
  refine ⟨2 * w - 1, ?_⟩
  rw [show 2 * w - 1 + 1 = 2 * w by omega]
  unfold g25
  by_cases h : w < 2 ^ 23
  · rw [ite_eq_left (by omega), abs_val_sub h, ← hwd, show (-149 : ℤ) = -150 + 1 by norm_num,
      zpow_add_one₀ (by norm_num)]
    push_cast; ring
  · rw [ite_eq_right (by omega), abs_val_word hx (by omega), ← hwd]
    unfold wordAbs32
    have e1 : 2 * w / 2 ^ 24 = w / 2 ^ 23 := by omega
    have e2 : 2 ^ 24 + 2 * w % 2 ^ 24 = 2 * (2 ^ 23 + w % 2 ^ 23) := by omega
    rw [e1, e2, show ((w / 2 ^ 23 : ℕ) : ℤ) - 150 = ((w / 2 ^ 23 : ℕ) : ℤ) - 151 + 1 by ring,
      zpow_add_one₀ (by norm_num)]
    push_cast; ring

/-- `|x|/2` is a point of the grid, not the first. -/
theorem half_on_g25 {x : Binary32} (hx : Fin32 x) (h0 : val x ≠ 0) :
    ∃ n, g25 (n + 1) = |val x| / 2 := by
  have hz := word_nonzero hx h0
  have hw := bits32_lt x
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 31 with hwd
  by_cases h : w < 2 ^ 23
  · refine ⟨w - 1, ?_⟩
    rw [show w - 1 + 1 = w by omega]
    unfold g25
    rw [ite_eq_left (by omega), abs_val_sub h, ← hwd, show (-149 : ℤ) = -150 + 1 by norm_num,
      zpow_add_one₀ (by norm_num)]
    ring
  · have hv := abs_val_word hx (by omega : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    rw [← hwd] at hv
    rw [hv]
    unfold wordAbs32
    by_cases h' : w < 2 ^ 24
    · refine ⟨w - 1, ?_⟩
      rw [show w - 1 + 1 = w by omega]
      unfold g25
      rw [ite_eq_left (by omega), show w / 2 ^ 23 = 1 by omega,
        show 2 ^ 23 + w % 2 ^ 23 = w by omega,
        show (((1 : ℕ) : ℤ) - 150) = -150 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
      ring
    · refine ⟨2 * w - 2 ^ 24 - 1, ?_⟩
      rw [show 2 * w - 2 ^ 24 - 1 + 1 = 2 * w - 2 ^ 24 by omega]
      unfold g25
      have e1 : (2 * w - 2 ^ 24) / 2 ^ 24 = w / 2 ^ 23 - 1 := by omega
      have e2 : 2 ^ 24 + (2 * w - 2 ^ 24) % 2 ^ 24 = 2 * (2 ^ 23 + w % 2 ^ 23) := by omega
      have e3 : ((w / 2 ^ 23 - 1 : ℕ) : ℤ) = ((w / 2 ^ 23 : ℕ) : ℤ) - 1 := by omega
      rw [ite_eq_right (by omega), e1, e2, e3,
        show ((w / 2 ^ 23 : ℕ) : ℤ) - 150 = ((w / 2 ^ 23 : ℕ) : ℤ) - 1 - 151 + 1 + 1 by ring,
        zpow_add_one₀ (by norm_num), zpow_add_one₀ (by norm_num)]
      push_cast; ring

end Mathri.Special.Silu
