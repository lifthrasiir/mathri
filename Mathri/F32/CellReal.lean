/-
What a passing `Mathri.LaneGeo.checkCell` says about real numbers and the cells of the 25-bit grid
(`Mathri.F32.g25`).

* `sepCell_cell`: a separated lane lies strictly between two neighbours of the grid `2^(s-P)`.
* `Region.cell`: a region of such checks keeps `y = A·ρ^j`, widened by its margin, strictly
  between `N·2^(s-P)` and `(N+1)·2^(s-P)`; `Region.cellHard`: the same for a lane checked by
  `cellHardOK`, with no margin.
* `cellIdx`, `g25_cellIdx`: the index of the cell `(N·2^K, (N+1)·2^K)` of the 25-bit grid.
-/
module

public import Mathri.F32.LaneCell
public import Mathri.F32.GeoReal
public import Mathri.F32.Cell

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.LaneGeo

/-! ## From the lanes to the reals -/

/-- **A lane separated from the points of the grid `2^s`**: `y - b` and `y + b` lie strictly
between `(Q - 1)·2^(s-P)` and `Q·2^(s-P)`, `Q = ⌊(hi + mg)/2^s⌋ + 1 ≥ 1`. -/
theorem sepCell_cell {s P lo hi mg : ℕ} (h : SepCell s lo hi mg) {y b : ℝ}
    (hlo : (lo : ℝ) ≤ 2 ^ P * y) (hhi : 2 ^ P * y ≤ hi) (hbm : 2 ^ P * b ≤ mg) :
    1 ≤ (hi + mg + 2 ^ s) / 2 ^ s ∧
      ((((hi + mg + 2 ^ s) / 2 ^ s - 1 : ℕ) : ℝ)) * 2 ^ ((s : ℤ) - P) < y - b ∧
      y + b < (((hi + mg + 2 ^ s) / 2 ^ s : ℕ) : ℝ) * 2 ^ ((s : ℤ) - P) := by
  obtain ⟨hm, he⟩ := h
  set Q := (hi + mg + 2 ^ s) / 2 ^ s with hQ
  have hp := Nat.two_pow_pos s
  have hQ1 : 1 ≤ Q := (Nat.le_div_iff_mul_le hp).2 (by omega)
  -- `(Q - 1)·2^s + mg + 1 ≤ lo` and `hi + mg + 1 ≤ Q·2^s`
  have a : (Q - 1) * 2 ^ s + mg + 1 ≤ lo := by
    have := Nat.div_mul_le_self (lo + (2 ^ s - 1) - mg) (2 ^ s)
    rw [he] at this
    have e : Q * 2 ^ s = (Q - 1) * 2 ^ s + 2 ^ s := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hQ1]
    omega
  have b' : hi + mg + 1 ≤ Q * 2 ^ s := by
    have := Nat.lt_mul_div_succ (hi + mg + 2 ^ s) hp
    rw [← hQ] at this
    have e : 2 ^ s * (Q + 1) = Q * 2 ^ s + 2 ^ s := by ring
    omega
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have e : ∀ N : ℕ, (N : ℝ) * 2 ^ ((s : ℤ) - P) = (N * 2 ^ s : ℕ) / 2 ^ P := fun N => by
    push_cast; rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]; ring
  refine ⟨hQ1, ?_, ?_⟩
  · rw [e, div_lt_iff₀ hP]
    have : (((Q - 1) * 2 ^ s : ℕ) : ℝ) + mg + 1 ≤ lo := by exact_mod_cast a
    linarith only [this, hlo, hbm]
  · rw [e, lt_div_iff₀ hP]
    have : (hi : ℝ) + mg + 1 ≤ ((Q * 2 ^ s : ℕ) : ℝ) := by exact_mod_cast b'
    linarith only [this, hhi, hbm]

private theorem cellOK_base {R : Region} (h : R.CellOK) : ({ R with parts := [], nb := 0 }).OK :=
  ⟨h.cs, h.r, h.a, h.len, h.s1, by simp [Region.covers], by simp⟩

/-- The lanes of a region checked by `checkCell` enclose `2^P·A·ρ^j`. -/
theorem _root_.Mathri.LaneGeo.Region.cellEnc {R : Region} (h : R.CellOK) (j : ℕ) :
    (blkLo R.C.P R.cLo R.aLo R.rLo (j / 2 ^ R.cLo.length) (j % 2 ^ R.cLo.length) : ℝ) ≤
        2 ^ R.C.P * (R.A * R.ρ ^ j) ∧
      2 ^ R.C.P * (R.A * R.ρ ^ j) ≤
        (blkHi R.C.P R.cHi R.aHi R.rHi (j / 2 ^ R.cLo.length) (j % 2 ^ R.cLo.length) : ℝ) :=
  Region.enc (cellOK_base h) j

/-- **The lanes of a region checked by `checkCell`**: for every `j` of the region whose lane is not
excepted, `y = A·ρ^j` widened by any `b ≤ K/2^M·y` lies strictly between two neighbours
`N·2^(s-P)` and `(N+1)·2^(s-P)`. -/
theorem _root_.Mathri.LaneGeo.Region.cell {R : Region} (h : R.CellOK) {j : ℕ}
    (hj : j < R.nb * 2 ^ R.cLo.length)
    (hexc : (j / 2 ^ R.cLo.length, j % 2 ^ R.cLo.length) ∉ R.exc) {b : ℝ}
    (hb : b ≤ R.C.K / 2 ^ R.C.M * (R.A * R.ρ ^ j)) :
    ∃ N : ℕ, (N : ℝ) * 2 ^ ((R.C.s : ℤ) - R.C.P) < R.A * R.ρ ^ j - b ∧
      R.A * R.ρ ^ j + b < ((N : ℝ) + 1) * 2 ^ ((R.C.s : ℤ) - R.C.P) := by
  set L := R.cLo.length
  have hblk : j / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hcov := h.cover
  unfold Region.covers at hcov
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq,
    Nat.blt_eq] at hcov
  obtain ⟨p, hp, hp1, hp2⟩ := hcov _ hblk
  have hchk := h.parts p hp
  obtain ⟨e1, e2⟩ := Region.cellEnc h j
  have hsep := checkCell_sound hchk (j / 2 ^ L - p.1) (by omega) (j % 2 ^ L)
    (Nat.mod_lt _ (Nat.two_pow_pos _)) (by rw [Nat.add_sub_cancel' hp1, mem_excAt]; exact hexc)
  rw [Nat.add_sub_cancel' hp1] at hsep
  have hM : (0 : ℝ) < 2 ^ R.C.M := by positivity
  have hbm : 2 ^ R.C.P * b ≤
      (cl R.C.M (blkHi R.C.P R.cHi R.aHi R.rHi (j / 2 ^ L) (j % 2 ^ L)) R.C.K : ℝ) :=
    calc 2 ^ R.C.P * b ≤ 2 ^ R.C.P * (R.C.K / 2 ^ R.C.M * (R.A * R.ρ ^ j)) := by gcongr
      _ = (2 ^ R.C.P * (R.A * R.ρ ^ j)) * R.C.K / 2 ^ R.C.M := by ring
      _ ≤ (blkHi R.C.P R.cHi R.aHi R.rHi (j / 2 ^ L) (j % 2 ^ L) : ℝ) * R.C.K / 2 ^ R.C.M := by
          gcongr
      _ ≤ _ := le_cl _ _ _
  obtain ⟨hQ1, c1, c2⟩ := sepCell_cell hsep e1 e2 hbm
  refine ⟨_, c1, ?_⟩
  rw [Nat.cast_sub hQ1, Nat.cast_one, sub_add_cancel]; exact c2

/-- **A lane checked by `cellHardOK`** lies strictly between `N·2^(s-P)` and `(N+1)·2^(s-P)`. -/
theorem _root_.Mathri.LaneGeo.Region.cellHard {R : Region} (h : R.CellOK) {j N : ℕ}
    (hh : R.cellHardOK j N = true) :
    (N : ℝ) * 2 ^ ((R.C.s : ℤ) - R.C.P) < R.A * R.ρ ^ j ∧
      R.A * R.ρ ^ j < ((N : ℝ) + 1) * 2 ^ ((R.C.s : ℤ) - R.C.P) := by
  simp only [Region.cellHardOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
  obtain ⟨hsep, hN⟩ := hh
  obtain ⟨e1, e2⟩ := Region.cellEnc h j
  obtain ⟨_, c1, c2⟩ := sepCell_cell hsep e1 e2 (b := 0) (by simp)
  rw [Nat.add_zero, hN] at c1 c2
  rw [sub_zero, Nat.add_sub_cancel] at c1
  rw [add_zero] at c2
  exact ⟨c1, by exact_mod_cast c2⟩

/-! ## The cells of the 25-bit grid -/

/-- The index of the cell `(N·2^K, (N+1)·2^K)` of `g25` (`g25_cellIdx`). -/
def cellIdx (K : ℤ) (N : ℕ) : ℕ := if 2 ^ 24 ≤ N then (K + 150).toNat * 2 ^ 24 + N else N

private theorem g25_of_ge {n a : ℕ} (h1 : 2 ^ 24 ≤ n) (ha : a = n / 2 ^ 24) :
    g25 n = ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) * 2 ^ ((a : ℤ) - 151) := by
  unfold g25; rw [ite_eq_right (by omega), ha]

/-- **The cell `(N·2^K, (N+1)·2^K)`** of the 25-bit grid, for `N < 2^25` on the scale of a binade
(`2^24 ≤ N`) or of the subnormals (`K = -150`). -/
theorem g25_cellIdx {K : ℤ} {N : ℕ} (hK : -150 ≤ K) (hN : N < 2 ^ 25)
    (h : K = -150 ∨ 2 ^ 24 ≤ N) :
    g25 (cellIdx K N) = N * 2 ^ K ∧ g25 (cellIdx K N + 1) = ((N : ℝ) + 1) * 2 ^ K := by
  unfold cellIdx
  split_ifs with hN24
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = K + 150 := ⟨(K + 150).toNat, by omega⟩
    have hta : (K + 150).toNat = a := by omega
    rw [hta]
    have eK : ((a + 1 : ℕ) : ℤ) - 151 = K := by push_cast; omega
    constructor
    · rw [g25_of_ge (by omega) (a := a + 1) (by omega), eK]
      congr 2; omega
    · by_cases hc : N + 1 < 2 ^ 25
      · rw [g25_of_ge (by omega) (a := a + 1) (by omega), eK]
        push_cast; congr 1; norm_cast; omega
      · rw [g25_of_ge (by omega) (a := a + 2) (by omega),
          show ((a + 2 : ℕ) : ℤ) - 151 = K + 1 by push_cast; omega, zpow_add_one₀ (by norm_num)]
        have : N + 1 = 2 ^ 25 := by omega
        rw [show (2 ^ 24 + (a * 2 ^ 24 + N + 1) % 2 ^ 24 : ℕ) = 2 ^ 24 by omega]
        rw [show (N : ℝ) + 1 = 2 ^ 25 by exact_mod_cast this]
        push_cast; ring
  · obtain rfl : K = -150 := h.resolve_right hN24
    constructor
    · unfold g25; rw [ite_eq_left (by omega)]
    · by_cases hc : N + 1 < 2 ^ 24
      · unfold g25; rw [ite_eq_left hc]; push_cast; ring
      · rw [g25_of_ge (by omega) (a := 1) (by omega)]
        rw [show (2 ^ 24 + (N + 1) % 2 ^ 24 : ℕ) = 2 ^ 24 by omega,
          show (N : ℝ) + 1 = 2 ^ 24 by exact_mod_cast (show N + 1 = 2 ^ 24 by omega)]
        push_cast; norm_num

end Mathri.F32
