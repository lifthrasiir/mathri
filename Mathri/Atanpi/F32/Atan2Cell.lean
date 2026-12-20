/-
Cells of the 25-bit grid (`Mathri.F32.g25`) for the binary32 `atan2pi` programs: two reals in the
same open cell (`SameCell`) round alike in every mode. A cell of the grid in the normal range,
`(N·2^K, (N+1)·2^K)` with `2^24 ≤ N < 2^25`, scaled by any power of two, still holds no point of
the grid (`noPt_mult`): below `2^-126` the scaled grid is the finer one. So two reals inside a
scaled cell share a cell (`sameCell_of_mult`).
-/
module

public import Mathri.F32.Cell
public import Mathri.F32.CellReal

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `v` and `z` lie in the same open cell of the 25-bit grid. -/
def SameCell (v z : ℝ) : Prop :=
  ∃ n : ℕ, g25 n < v ∧ v < g25 (n + 1) ∧ g25 n < z ∧ z < g25 (n + 1)

theorem SameCell.symm {v z : ℝ} (h : SameCell v z) : SameCell z v := by
  obtain ⟨n, a, b, c, d⟩ := h
  exact ⟨n, c, d, a, b⟩

theorem g25_lt_succ (n : ℕ) : g25 n < g25 (n + 1) := by
  obtain ⟨N, K, -, hN, -, -, hg⟩ := g25_scale n
  have h0 := hg 0 (by norm_num) (by omega)
  have h1 := hg 1 (by norm_num) (by omega)
  rw [Nat.add_zero] at h0
  rw [h0, h1]
  have := zpow_pos (by norm_num : (0 : ℝ) < 2) K
  push_cast
  nlinarith only [this]

theorem g25_mono : StrictMono g25 := strictMono_nat_of_lt_succ g25_lt_succ

theorem g25_zero : g25 0 = 0 := by unfold g25; simp

private theorem g25_big : (2 : ℝ) < g25 (2 ^ 24 * 152) := by
  unfold g25
  rw [ite_eq_right (by norm_num)]
  norm_num

/-- **Every `x ∈ [0, 2)` lies in a cell** (closed below). -/
theorem cover {x : ℝ} (h0 : 0 ≤ x) (h2 : x < 2) : ∃ n : ℕ, g25 n ≤ x ∧ x < g25 (n + 1) := by
  have hex : ∃ m, x < g25 m := ⟨_, h2.trans g25_big⟩
  classical
  set m := Nat.find hex with hm
  have hm1 : x < g25 m := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro e; rw [e, g25_zero] at hm1; linarith only [hm1, h0]
  refine ⟨m - 1, ?_, by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]⟩
  have := Nat.find_min hex (show m - 1 < m by omega)
  exact not_lt.1 this

/-- **A scaled cell of the normal range holds no point of the grid.** -/
theorem noPt_mult {K : ℤ} {N : ℕ} (h1 : 2 ^ 24 ≤ N) (n : ℕ)
    (hlo : (N : ℝ) * 2 ^ K < g25 n) (hhi : g25 n < ((N : ℝ) + 1) * 2 ^ K) : False := by
  obtain ⟨M, J, -, hM, -, -, hg⟩ := g25_scale n
  have h0 := hg 0 (by norm_num) (by omega)
  rw [Nat.add_zero, Nat.add_zero] at h0
  rw [h0] at hlo hhi
  have hK := zpow_pos (by norm_num : (0 : ℝ) < 2) K
  have hN24 : (2 : ℝ) ^ 24 ≤ N := by exact_mod_cast h1
  rcases le_or_gt K J with hJ | hJ
  · -- `M·2^(J-K)` would be an integer strictly between `N` and `N + 1`
    obtain ⟨d, hd⟩ : ∃ d : ℕ, J = K + d := ⟨(J - K).toNat, by omega⟩
    have e : (M : ℝ) * 2 ^ J = ((M * 2 ^ d : ℕ) : ℝ) * 2 ^ K := by
      rw [hd, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
    rw [e] at hlo hhi
    have a1 : (N : ℝ) < ((M * 2 ^ d : ℕ) : ℝ) := lt_of_mul_lt_mul_right hlo hK.le
    have a2 : ((M * 2 ^ d : ℕ) : ℝ) < (N : ℝ) + 1 := lt_of_mul_lt_mul_right hhi hK.le
    have b1 : N < M * 2 ^ d := by exact_mod_cast a1
    have b2 : M * 2 ^ d < N + 1 := by exact_mod_cast a2
    omega
  · -- `M·2^J < 2^25·2^(K-1) = 2^24·2^K ≤ N·2^K`
    have hJK : (2 : ℝ) ^ J ≤ 2 ^ (K - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (K - 1) = 2 ^ K / 2 := by
      rw [zpow_sub₀ (by norm_num), zpow_one]
    have hM' : (M : ℝ) < 2 ^ 25 := by exact_mod_cast hM
    have hJ0 := zpow_pos (by norm_num : (0 : ℝ) < 2) J
    have c1 : (M : ℝ) * 2 ^ J ≤ 2 ^ 25 * 2 ^ J := by nlinarith only [hM', hJ0]
    have c2 : (2 : ℝ) ^ 25 * 2 ^ J ≤ 2 ^ 25 * (2 ^ K / 2) := by rw [← e]; nlinarith only [hJK]
    have c3 : (2 : ℝ) ^ 25 * (2 ^ K / 2) ≤ N * 2 ^ K := by nlinarith only [hN24, hK]
    linarith only [c1, c2, c3, hlo]

/-- **Two reals inside a scaled cell of the normal range share a cell.** -/
theorem sameCell_of_mult {K : ℤ} {N : ℕ} (h1 : 2 ^ 24 ≤ N) {v z : ℝ}
    (hv1 : (N : ℝ) * 2 ^ K < v) (hv2 : v < ((N : ℝ) + 1) * 2 ^ K) (hv : v < 2)
    (hz1 : (N : ℝ) * 2 ^ K < z) (hz2 : z < ((N : ℝ) + 1) * 2 ^ K) : SameCell v z := by
  have hK := zpow_pos (by norm_num : (0 : ℝ) < 2) K
  have hv0 : 0 ≤ v := le_trans (by positivity) hv1.le
  obtain ⟨n, hn1, hn2⟩ := cover hv0 hv
  -- `g25 n ≤ N·2^K` and `(N+1)·2^K ≤ g25 (n+1)`: neither is strictly inside
  have a1 : g25 n ≤ (N : ℝ) * 2 ^ K := by
    by_contra h; push Not at h
    exact noPt_mult h1 n h (lt_of_le_of_lt hn1 hv2)
  have a2 : ((N : ℝ) + 1) * 2 ^ K ≤ g25 (n + 1) := by
    by_contra h; push Not at h
    exact noPt_mult h1 (n + 1) (lt_trans hv1 hn2) h
  exact ⟨n, lt_of_le_of_lt a1 hv1, lt_of_lt_of_le hv2 a2, lt_of_le_of_lt a1 hz1,
    lt_of_lt_of_le hz2 a2⟩

/-- **Two reals in the same cell round alike** in every mode. -/
theorem SameCell.round {v z : ℝ} (h : SameCell v z) (m : Model.IEEERoundingMode) :
    Model.roundAt fmt v m = Model.roundAt fmt z m := by
  obtain ⟨n, a, b, c, d⟩ := h
  exact roundAt_eq_of_cell m n a b c d

/-- `N·2^K` and `(N+1)·2^K` with `2^24 ≤ N < 2^25`, `K ≥ -150`, are neighbours of the grid. -/
theorem g25_mult {K : ℤ} (hK : -150 ≤ K) {N : ℕ} (h1 : 2 ^ 24 ≤ N) (h2 : N < 2 ^ 25) :
    g25 (cellIdx K N) = N * 2 ^ K ∧ g25 (cellIdx K N + 1) = ((N : ℝ) + 1) * 2 ^ K :=
  g25_cellIdx hK h2 (.inr h1)

end Mathri.Atanpi
