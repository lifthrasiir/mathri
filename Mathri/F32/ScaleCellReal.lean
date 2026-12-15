/-
What a passing `Mathri.LaneGeo.checkCellS` says about real numbers and the cells of the 25-bit grid
(`Mathri.F32.g25`).

* `cell_of_binade`: a lane in the binade `dd` of its block, separated from the points of
  `gridC`, lies with its margin strictly inside the cell `cellIdx K N` of the 25-bit grid.
* `RegionS.cell`: a lane of a passing region keeps `V = A·ρ^J·2^(E0-150)`, widened by its margin,
  strictly inside one cell; `RegionS.cellNear_sound`: a lane checked by `cellNear` lies, with no
  margin, inside the given cell.
-/
module

public import Mathri.F32.ScaleCell
public import Mathri.F32.ScaleReal
public import Mathri.F32.CellReal

@[expose] public section

namespace Mathri.F32

open Mathri.LaneGeo FloatLib.Numerics.Packed

theorem sepCell_of_sepPt {s lo hi mg : ℕ} (h : SepPt s lo hi mg) : SepCell s lo hi mg :=
  ⟨lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by decide) (Nat.sub_le s 1)), h.2⟩

/-- `N·2^K` and `(N+1)·2^K` around `[lo, hi]`, `lo < 2^(K+25)` and `2^(K+24) ≤ hi` unless
`K = -150`, are neighbours of the 25-bit grid. -/
theorem g25_of_mult {K : ℤ} (hK : -150 ≤ K) {N : ℕ} {lo hi : ℝ}
    (c1 : (N : ℝ) * 2 ^ K < lo) (c2 : hi < ((N : ℝ) + 1) * 2 ^ K)
    (h1 : K = -150 ∨ (2 : ℝ) ^ (K + 24) ≤ hi) (h2 : lo < 2 ^ (K + 25)) :
    g25 (cellIdx K N) < lo ∧ hi < g25 (cellIdx K N + 1) := by
  have hp : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have e : ∀ i : ℕ, (2 : ℝ) ^ (K + i) = 2 ^ i * 2 ^ K := fun i => by
    rw [zpow_add₀ (by norm_num), zpow_natCast, mul_comm]
  have hN : N < 2 ^ 25 := by
    have : (N : ℝ) * 2 ^ K < 2 ^ 25 * 2 ^ K := by
      rw [← show (2 : ℝ) ^ (K + (25 : ℕ)) = 2 ^ 25 * 2 ^ K from e 25]
      push_cast; linarith only [c1, h2]
    exact_mod_cast lt_of_mul_lt_mul_right this hp.le
  have hN' : K = -150 ∨ 2 ^ 24 ≤ N := by
    refine h1.imp id fun h1 => ?_
    have : (2 : ℝ) ^ 24 * 2 ^ K < ((N : ℝ) + 1) * 2 ^ K := by
      rw [← show (2 : ℝ) ^ (K + (24 : ℕ)) = 2 ^ 24 * 2 ^ K from e 24]
      push_cast; linarith only [c2, h1]
    have := lt_of_mul_lt_mul_right this hp.le
    have : (2 ^ 24 : ℕ) < N + 1 := by exact_mod_cast this
    omega
  obtain ⟨g1, g2⟩ := g25_cellIdx hK hN hN'
  rw [g1, g2]; exact ⟨c1, c2⟩

/-- The scale `K` of the 25-bit grid of the binade `dd` of block exponent `E`, and its binade. -/
private theorem gridC_scale {P E dd : ℕ} (hP : 26 ≤ P) :
    -150 ≤ (gridC P E dd : ℤ) - P + E - 150 ∧
      ((gridC P E dd : ℤ) - P + E - 150 = -150 ∧ (E : ℤ) - 151 + dd + 1 ≤ -125 ∨
        (gridC P E dd : ℤ) - P + E - 150 + 24 = (E : ℤ) - 151 + dd) := by
  unfold gridC gridS; omega

/-- **A lane in the binade `dd` of its block**, separated from the points of the 25-bit grid: `V`,
widened by `b`, lies strictly inside the cell `cellIdx K N`, `K = s - P + E - 150`,
`N = ⌊(hi + mg)/2^s⌋`. -/
theorem cell_of_binade {P E dd lo hi mg : ℕ} (hP : 26 ≤ P) (hs : SepPt (gridC P E dd) lo hi mg)
    {V b : ℝ} (hlo : (lo : ℝ) ≤ 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)))
    (hhi : 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) ≤ hi) (hb0 : 0 ≤ b)
    (hbm : 2 ^ P * (b / 2 ^ ((E : ℤ) - 150)) ≤ mg)
    (h1 : (2 : ℝ) ^ (P + dd - 1) ≤ 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)))
    (h2 : 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) < 2 ^ (P + dd)) :
    g25 (cellIdx ((gridC P E dd : ℤ) - P + E - 150)
        ((hi + mg + 2 ^ gridC P E dd) / 2 ^ gridC P E dd - 1)) < V - b ∧
      V + b < g25 (cellIdx ((gridC P E dd : ℤ) - P + E - 150)
        ((hi + mg + 2 ^ gridC P E dd) / 2 ^ gridC P E dd - 1) + 1) := by
  set s := gridC P E dd
  set D : ℝ := 2 ^ ((E : ℤ) - 150) with hD
  have hD0 : 0 < D := two_zpow_pos' _
  obtain ⟨hQ1, c1, c2⟩ := sepCell_cell (sepCell_of_sepPt hs) (y := V / D) (b := b / D) hlo hhi hbm
  obtain ⟨b1, b2⟩ := binade_of dd h1 h2 (by omega)
  obtain ⟨hK, hKc⟩ := gridC_scale (P := P) (E := E) (dd := dd) hP
  set K : ℤ := (s : ℤ) - P + E - 150 with hKd
  have eK : (2 : ℝ) ^ K = 2 ^ ((s : ℤ) - P) * D := by
    rw [hD, ← zpow_add₀ (by norm_num)]; congr 1; rw [hKd]; ring
  set N := (hi + mg + 2 ^ s) / 2 ^ s - 1
  have hb := div_nonneg hb0 hD0.le
  have m1 : (N : ℝ) * 2 ^ K < V - b := by
    rw [eK]
    have := mul_lt_mul_of_pos_right c1 hD0
    calc _ = (N : ℝ) * 2 ^ ((s : ℤ) - P) * D := by ring
      _ < (V / D - b / D) * D := this
      _ = V - b := by field_simp
  have m2 : V + b < ((N : ℝ) + 1) * 2 ^ K := by
    rw [eK]
    have := mul_lt_mul_of_pos_right c2 hD0
    have eN : (((hi + mg + 2 ^ s) / 2 ^ s : ℕ) : ℝ) = (N : ℝ) + 1 := by
      rw [show (hi + mg + 2 ^ s) / 2 ^ s = N + 1 by omega]; push_cast; ring
    rw [eN] at this
    calc V + b = (V / D + b / D) * D := by field_simp
      _ < _ := this
      _ = _ := by ring
  refine g25_of_mult hK m1 m2 ?_ ?_
  · rcases hKc with ⟨h, -⟩ | h
    · exact Or.inl h
    · right; rw [h]; linarith only [b1, hb0]
  · have hV : V - b < 2 ^ ((E : ℤ) - 151 + dd + 1) := by linarith only [b2, hb0]
    refine lt_of_lt_of_le hV (zpow_le_zpow_right₀ (by norm_num) ?_)
    rcases hKc with ⟨h, h'⟩ | h <;> omega

/-- **A checked lane lies in one cell**: `V`, widened by its margin `b`. -/
theorem cell_of_laneOK {P E lo hi mg : ℕ} (hok : LaneCellOK P E lo hi mg) (hP : 26 ≤ P) {V b : ℝ}
    (hlo : (lo : ℝ) ≤ 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)))
    (hhi : 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) ≤ hi)
    (hb0 : 0 ≤ b) (hbm : 2 ^ P * (b / 2 ^ ((E : ℤ) - 150)) ≤ mg) :
    ∃ n : ℕ, g25 n < V - b ∧ V + b < g25 (n + 1) := by
  have hlo1 : (2 : ℝ) ^ (P - 1) ≤ lo := by exact_mod_cast hok.lo_ge
  have hhi1 : (hi : ℝ) < 2 ^ (P + 2) := by exact_mod_cast hok.hi_lt
  set y := 2 ^ P * (V / 2 ^ ((E : ℤ) - 150))
  have go : ∀ dd : ℕ, (2 : ℝ) ^ (P + dd - 1) ≤ y → y < 2 ^ (P + dd) →
      SepPt (gridC P E dd) lo hi mg → ∃ n : ℕ, g25 n < V - b ∧ V + b < g25 (n + 1) :=
    fun dd h1 h2 hs => ⟨_, cell_of_binade hP hs hlo hhi hb0 hbm h1 h2⟩
  have hly : (2 : ℝ) ^ (P - 1) ≤ y := hlo1.trans hlo
  have hyh : y < 2 ^ (P + 2) := lt_of_le_of_lt hhi hhi1
  rcases lt_or_ge y (2 ^ P) with h | h
  · refine go 0 (by simpa using hly) (by simpa using h) (hok.sep0 ?_)
    have : (lo : ℝ) < 2 ^ P := lt_of_le_of_lt hlo h
    exact_mod_cast this
  rcases lt_or_ge y (2 ^ (P + 1)) with h' | h'
  · refine go 1 (by simpa using h) h' (hok.sep1 ?_)
    have : (lo : ℝ) < 2 ^ (P + 1) := lt_of_le_of_lt hlo h'
    exact_mod_cast this
  · refine go 2 (by rwa [show P + 2 - 1 = P + 1 by omega]) hyh (hok.sep2 ?_)
    have : (2 : ℝ) ^ (P + 1) ≤ hi := h'.trans hhi
    exact_mod_cast this

/-- **A lane of a region checked by `checkCellS`**: `V = A·ρ^J·2^(E0-150)`, widened by any margin
`b ≤ K/2^M·V`, lies strictly inside one cell of the 25-bit grid. -/
theorem RegionS.cell {R : RegionS} (h : R.CellOK) {A ρ : ℝ}
    (hc : ConstEnc R.C.P R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi A ρ) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.cLo.length)
    (hexc : (J / 2 ^ R.cLo.length, J % 2 ^ R.cLo.length) ∉ R.exc) {V b : ℝ}
    (hV : V = A * ρ ^ J * 2 ^ ((R.E0 : ℤ) - 150)) (hb0 : 0 ≤ b)
    (hbK : b ≤ R.C.K / 2 ^ R.C.M * V) :
    ∃ n : ℕ, g25 n < V - b ∧ V + b < g25 (n + 1) := by
  set L := R.cLo.length
  have hblk : J / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hcov := h.cover
  unfold RegionS.covers at hcov
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq,
    Nat.blt_eq] at hcov
  obtain ⟨p, hp, hp1, hp2⟩ := hcov _ hblk
  have hchk := h.parts p hp
  obtain ⟨hP, hlen⟩ := checkCellS_facts hchk
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hok := checkCellS_sound hchk (J / 2 ^ L - p.1) (by omega) (J % 2 ^ L) hj
    (by rw [Nat.add_sub_cancel' hp1, mem_excAt]; exact hexc)
  rw [Nat.add_sub_cancel' hp1] at hok
  obtain ⟨e1, e2⟩ := lane_enc hc hlen (J / 2 ^ L) hj (E0 := R.E0)
  rw [Nat.div_add_mod', ← hV] at e1 e2
  set st := chainS R.C.P R.rLo R.rHi (J / 2 ^ L) (R.aLo, R.aHi, R.E0)
  refine cell_of_laneOK hok hP e1 e2 hb0 ?_
  have hD := two_zpow_pos' ((st.2.2 : ℤ) - 150)
  have hM : (0 : ℝ) < 2 ^ R.C.M := by positivity
  calc 2 ^ R.C.P * (b / 2 ^ ((st.2.2 : ℤ) - 150))
      ≤ 2 ^ R.C.P * (R.C.K / 2 ^ R.C.M * V / 2 ^ ((st.2.2 : ℤ) - 150)) := by gcongr
    _ = (2 ^ R.C.P * (V / 2 ^ ((st.2.2 : ℤ) - 150))) * R.C.K / 2 ^ R.C.M := by ring
    _ ≤ (laneHi R.C.P R.cHi st (J % 2 ^ L) : ℝ) * R.C.K / 2 ^ R.C.M := by gcongr
    _ ≤ _ := le_cl _ _ _

/-- `cellIdxS` is the index of `cellIdx`. -/
private theorem cellIdx_eq {P E dd N : ℕ} (hP : 26 ≤ P) :
    cellIdx ((gridC P E dd : ℤ) - P + E - 150) N = cellIdxS P E (gridC P E dd) N := by
  unfold cellIdx cellIdxS
  split_ifs
  · congr 2; unfold gridC gridS; omega
  · rfl

/-- **A listed input of a region**, from its lane checked with no margin: `V = A·ρ^J·2^(E0-150)`
lies strictly inside the cell `n`. -/
theorem RegionS.cellNear_sound {R : RegionS} {A ρ : ℝ}
    (hc : ConstEnc R.C.P R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi A ρ) (hlen : R.cLo.length = R.cHi.length)
    {J n : ℕ} (hh : R.cellNear J n = true) {V : ℝ}
    (hV : V = A * ρ ^ J * 2 ^ ((R.E0 : ℤ) - 150)) : g25 n < V ∧ V < g25 (n + 1) := by
  set L := R.cLo.length
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨e1, e2⟩ := lane_enc hc hlen (J / 2 ^ L) hj (E0 := R.E0)
  rw [Nat.div_add_mod', ← hV] at e1 e2
  simp only [RegionS.cellNear, List.any_eq_true] at hh
  obtain ⟨dd, -, hd⟩ := hh
  simp only [cellNearS, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq, beq_iff_eq,
    pow2_eq] at hd
  obtain ⟨⟨⟨⟨⟨-, hP⟩, hlo⟩, hhi⟩, hs⟩, hn⟩ := hd
  set st := chainS R.C.P R.rLo R.rHi (J / 2 ^ L) (R.aLo, R.aHi, R.E0)
  have h1 : (2 : ℝ) ^ (R.C.P + dd - 1) ≤ 2 ^ R.C.P * (V / 2 ^ ((st.2.2 : ℤ) - 150)) :=
    le_trans (by exact_mod_cast hlo) e1
  have h2 : 2 ^ R.C.P * (V / 2 ^ ((st.2.2 : ℤ) - 150)) < 2 ^ (R.C.P + dd) :=
    lt_of_le_of_lt e2 (by exact_mod_cast hhi)
  have := cell_of_binade hP hs e1 e2 le_rfl (by simp) h1 h2
  rw [Nat.add_zero, cellIdx_eq hP, hn] at this
  simpa only [sub_zero, add_zero] using this

end Mathri.F32
