/-
The cells of the binary64 grid and its midpoints (the 54-bit grid): every rounding of a real
strictly inside a cell is decided by the cell alone. The binary64 counterpart of
`Mathri/F32/Cell.lean`.

* `g54 n`: the `n`-th nonnegative point of the 54-bit grid; `g54 (2w)` is the value of the
  binary64 word `w`, `g54 (2w + 1)` the midpoint after it.
* `roundAt_cell`: a real strictly between `g54 n` and `g54 (n + 1)` rounds in the mode `m` to
  `g54 (cellSel m n)`, so two such reals round alike in every mode (`roundAt_eq_of_cell`).
  Rounding down or toward zero, so does the lower end; up or away, the upper end
  (`roundAt_cell_closed`).
-/
module

public import Mathri.F64.EFT

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq

/-- The `n`-th nonnegative point of the grid of binary64 values and midpoints: `n·2^-1075` below
`2^-1022`, then `2^53 + n mod 2^53` times `2^(⌊n/2^53⌋ - 1076)`. -/
noncomputable def g54 (n : ℕ) : ℝ :=
  if n < 2 ^ 53 then (n : ℝ) * 2 ^ (-1075 : ℤ)
  else ((2 ^ 53 + n % 2 ^ 53 : ℕ) : ℝ) * 2 ^ (((n / 2 ^ 53 : ℕ) : ℤ) - 1076)

/-- The point of the cell `n` that a rounding in the mode `m` selects: the binary64 value below
(down, toward zero), above (up, away), or the nearer one. -/
def cellSel (m : Model.IEEERoundingMode) (n : ℕ) : ℕ :=
  match m with
  | .down | .towardZero => n - n % 2
  | .up | .away => n - n % 2 + 2
  | .nearest | .nearestAway => n + n % 2

/-- The cell `n` as `(N·2^K, (N + 1)·2^K)`, with the points after it on the same scale. -/
theorem g54_scale (n : ℕ) : ∃ (N : ℕ) (K : ℤ), -1075 ≤ K ∧ N < 2 ^ 54 ∧ (K = -1075 ∨ 2 ^ 53 ≤ N) ∧
    N % 2 = n % 2 ∧ ∀ j ≤ 2, N + j ≤ 2 ^ 54 → g54 (n + j) = ((N + j : ℕ) : ℝ) * 2 ^ K := by
  by_cases hn : n < 2 ^ 53
  · refine ⟨n, -1075, le_rfl, by omega, Or.inl rfl, rfl, fun j hj _ => ?_⟩
    unfold g54
    split_ifs with h
    · rfl
    · -- n + j = 2^53 + i, i < 2: the first binade has the same spacing
      have h1 : (n + j) / 2 ^ 53 = 1 := by omega
      rw [h1, show ((2 ^ 53 + (n + j) % 2 ^ 53 : ℕ) : ℝ) = ((n + j : ℕ) : ℝ) by congr 1; omega]
      norm_num
  · refine ⟨2 ^ 53 + n % 2 ^ 53, ((n / 2 ^ 53 : ℕ) : ℤ) - 1076, by omega, by omega,
      Or.inr (by omega), by omega, fun j hj hN => ?_⟩
    unfold g54
    simp only [show ¬(n + j < 2 ^ 53) by omega, ite_false]
    by_cases hc : n % 2 ^ 53 + j < 2 ^ 53
    · have h1 : (n + j) / 2 ^ 53 = n / 2 ^ 53 := by omega
      have h2 : (n + j) % 2 ^ 53 = n % 2 ^ 53 + j := by omega
      rw [h1, h2, Nat.add_assoc]
    · -- the next binade: n + j = (E + 1)·2^53 exactly
      have h1 : (n + j) / 2 ^ 53 = n / 2 ^ 53 + 1 := by omega
      have h2 : (n + j) % 2 ^ 53 = 0 := by omega
      have h3 : 2 ^ 53 + n % 2 ^ 53 + j = 2 ^ 54 := by omega
      rw [h1, h2, h3, show (((n / 2 ^ 53 + 1 : ℕ) : ℤ) - 1076) = (((n / 2 ^ 53 : ℕ) : ℤ) - 1076) + 1 by
        push_cast; ring, zpow_add_one₀ (by norm_num)]
      push_cast; ring

/-- `n·2^e` is a binary64 value for `n ≤ 2^53`. -/
private theorem onGrid_nat (n : ℕ) (e : ℤ) (hn : n ≤ 2 ^ 53) (he : -1074 ≤ e) :
    OnGrid ((n : ℝ) * 2 ^ e) := by
  rcases Nat.lt_or_eq_of_le hn with h | h
  · exact onGrid_of_int n e (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h) he
  · refine ⟨2 ^ 52, e + 1, ?_, by norm_num, by omega⟩
    rw [h, zpow_add_one₀ (by norm_num)]; push_cast; ring

/-- In the scale of a cell, every binary64 value is a multiple of `2^(K+1)`. -/
private theorem onGrid_mul {g : ℝ} (hg : OnGrid g) {K : ℤ} (hK : -1075 ≤ K) (h : 0 < g)
    (hb : K = -1075 ∨ (2 : ℝ) ^ (K + 53) ≤ g) : ∃ n : ℤ, g = n * 2 ^ (K + 1) := by
  rcases hb with rfl | hb
  · obtain ⟨m, e, rfl, -, he⟩ := hg
    refine ⟨m * 2 ^ (e + 1074).toNat, ?_⟩
    push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 2; omega
  · obtain ⟨n, hn⟩ := exists_int_of_le hg (K + 53) (by rwa [abs_of_pos h])
    exact ⟨n, by rw [hn]; congr 2; ring⟩

/-- **The roundings inside a cell.** -/
theorem roundAt_cell (m : Model.IEEERoundingMode) (n : ℕ) {z : ℝ} (h1 : g54 n < z)
    (h2 : z < g54 (n + 1)) : Model.roundAt fmt z m = g54 (cellSel m n) := by
  obtain ⟨N, K, hK, hN, hNK, hpar, hg⟩ := g54_scale (n - n % 2)
  have hpar0 : (n - n % 2) % 2 = 0 := by omega
  have hNe : N % 2 = 0 := by omega
  -- the cell in the scale `2^K`, from the even point below it
  have hK0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have e0 := hg 0 (by norm_num) (by omega)
  have e2 := hg 2 le_rfl (by omega)
  simp only [Nat.add_zero] at e0
  set v0 := (N : ℝ) * 2 ^ K with hv0
  set v1 := ((N + 2 : ℕ) : ℝ) * 2 ^ K with hv1
  -- z between the binary64 values v0 < v1, on the side of the midpoint `v0 + 2^K` of `n`'s parity
  have hv1' : v1 = (N : ℝ) * 2 ^ K + 2 * 2 ^ K := by rw [hv1]; push_cast; ring
  have hz : v0 < z ∧ z < v1 ∧ (n % 2 = 0 → z < v0 + 2 ^ K) ∧ (n % 2 = 1 → v0 + 2 ^ K < z) := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
    · have hn : n - n % 2 = n := by omega
      have e1 := hg 1 (by norm_num) (by omega)
      rw [hn] at e0 e1 e2
      rw [e0] at h1; rw [e1] at h2
      push_cast at h2
      refine ⟨h1, by linarith, fun _ => by linarith, fun h => by omega⟩
    · have hn : n - n % 2 + 1 = n := by omega
      have e1 := hg 1 (by norm_num) (by omega)
      rw [hn] at e1
      have e3 : g54 (n + 1) = v1 := by
        rw [show n + 1 = n - n % 2 + 2 by omega]; exact e2
      rw [e1] at h1; rw [e3] at h2
      push_cast at h1
      refine ⟨by linarith, h2, fun h => by omega, fun _ => by linarith⟩
  obtain ⟨hz0, hz1, hzlo, hzhi⟩ := hz
  have hv00 : 0 ≤ v0 := by positivity
  have hzpos : 0 < z := lt_of_le_of_lt hv00 hz0
  -- v0 and v1 are binary64 values, with none between them
  have hNh : N / 2 < 2 ^ 53 := by omega
  have hrep0 : OnGrid v0 := by
    have := onGrid_nat (N / 2) (K + 1) hNh.le (by omega)
    rwa [show ((N / 2 : ℕ) : ℝ) * 2 ^ (K + 1) = v0 by
      rw [hv0, zpow_add_one₀ (by norm_num)]
      have : ((N : ℕ) : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) := by norm_cast; omega
      rw [this]; ring] at this
  have hrep1 : OnGrid v1 := by
    have := onGrid_nat (N / 2 + 1) (K + 1) (by omega) (by omega)
    rwa [show ((N / 2 + 1 : ℕ) : ℝ) * 2 ^ (K + 1) = v1 by
      rw [hv1, zpow_add_one₀ (by norm_num)]
      have : ((N + 2 : ℕ) : ℝ) = 2 * ((N / 2 + 1 : ℕ) : ℝ) := by norm_cast; omega
      rw [this]; ring] at this
  have hgap : ∀ g, OnGrid g → g ≤ v0 ∨ v1 ≤ g := by
    intro g hg
    by_contra hc
    simp only [not_or, not_le] at hc
    obtain ⟨hg0, hg1⟩ := hc
    have hgpos : 0 < g := lt_of_le_of_lt hv00 hg0
    obtain ⟨k, hk⟩ := onGrid_mul hg hK hgpos (by
      rcases hNK with h | h
      · exact Or.inl h
      · right
        have : (2 : ℝ) ^ (K + 53) ≤ v0 := by
          rw [hv0, zpow_add₀ (by norm_num), mul_comm]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h : ((2 : ℝ) ^ 53) ≤ (N : ℝ)) hK0.le
        linarith)
    have ha : (N : ℝ) * 2 ^ K = ((N / 2 : ℕ) : ℝ) * 2 ^ (K + 1) := by
      rw [zpow_add_one₀ (by norm_num)]
      have : ((N : ℕ) : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) := by norm_cast; omega
      rw [this]; ring
    have hb : ((N + 2 : ℕ) : ℝ) * 2 ^ K = ((N / 2 + 1 : ℕ) : ℝ) * 2 ^ (K + 1) := by
      rw [zpow_add_one₀ (by norm_num)]
      have : ((N + 2 : ℕ) : ℝ) = 2 * ((N / 2 + 1 : ℕ) : ℝ) := by norm_cast; omega
      rw [this]; ring
    have hK1 : (0 : ℝ) < 2 ^ (K + 1) := zpow_pos (by norm_num) _
    rw [hv0, ha, hk] at hg0
    rw [hv1, hb, hk] at hg1
    have l0 : ((N / 2 : ℕ) : ℝ) < k := lt_of_mul_lt_mul_right hg0 hK1.le
    have l1 : (k : ℝ) < ((N / 2 + 1 : ℕ) : ℝ) := lt_of_mul_lt_mul_right hg1 hK1.le
    have l0' : ((N / 2 : ℕ) : ℤ) < k := by
      rw [show ((N / 2 : ℕ) : ℝ) = (((N / 2 : ℕ) : ℤ) : ℝ) by norm_cast] at l0
      exact Int.cast_lt.mp l0
    have l1' : k < ((N / 2 + 1 : ℕ) : ℤ) := by
      rw [show ((N / 2 + 1 : ℕ) : ℝ) = (((N / 2 + 1 : ℕ) : ℤ) : ℝ) by norm_cast] at l1
      exact Int.cast_lt.mp l1
    push_cast at l1'
    omega
  have R : ∀ g, GenericRepresentable FloatLib.Numerics.binaryRadix (Model.fexpOf fmt) g ↔ OnGrid g :=
    onGrid_iff
  -- the round-down and round-up points
  have hdn : ∀ f, RoundDownPoint (GenericRepresentable FloatLib.Numerics.binaryRadix (Model.fexpOf fmt)) z f →
      f = v0 := by
    rintro f ⟨hf, hfz, hmax⟩
    have := hmax v0 ((R _).2 hrep0) hz0.le
    rcases hgap f ((R _).1 hf) with h | h
    · linarith
    · linarith
  have hup : ∀ f, RoundUpPoint (GenericRepresentable FloatLib.Numerics.binaryRadix (Model.fexpOf fmt)) z f →
      f = v1 := by
    rintro f ⟨hf, hzf, hmin⟩
    have := hmin v1 ((R _).2 hrep1) hz1.le
    rcases hgap f ((R _).1 hf) with h | h
    · linarith
    · linarith
  have hnear : ∀ f, RoundNearestPoint (GenericRepresentable FloatLib.Numerics.binaryRadix (Model.fexpOf fmt))
      z f → f = g54 (n + n % 2) := by
    rintro f ⟨hf, hmin⟩
    have m0 := hmin v0 ((R _).2 hrep0)
    have m1 := hmin v1 ((R _).2 hrep1)
    rw [abs_of_neg (by linarith : v0 - z < 0)] at m0
    rw [abs_of_pos (by linarith : 0 < v1 - z)] at m1
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
    · have hn : n + n % 2 = n - n % 2 := by omega
      rw [hn, e0]
      have := hzlo h0
      rcases hgap f ((R _).1 hf) with h | h
      · rw [abs_of_nonpos (by linarith)] at m0; linarith
      · rw [abs_of_nonneg (by linarith)] at m0; push_cast at m0 hv1; linarith
    · have hn : n + n % 2 = n - n % 2 + 2 := by omega
      rw [hn, e2]
      have := hzhi h0
      rcases hgap f ((R _).1 hf) with h | h
      · rw [abs_of_nonpos (by linarith)] at m1; push_cast at m1 hv1 ⊢; linarith
      · rw [abs_of_nonneg (by linarith)] at m1; linarith
  have hsm : 0 ≤ scaledMantissa FloatLib.Numerics.binaryRadix (Model.fexpOf fmt) z :=
    scaledMantissa_nonneg hzpos.le
  cases m with
  | down =>
    rw [show cellSel .down n = n - n % 2 by rfl, e0, Model.roundAt_eq_round]
    exact hdn _ (round_floor_point z)
  | towardZero =>
    rw [show cellSel .towardZero n = n - n % 2 by rfl, e0, Model.roundAt_towardZero,
      round_congr (rnd' := floorRound) (truncRound_eq_floor hsm)]
    exact hdn _ (round_floor_point z)
  | up =>
    rw [show cellSel .up n = n - n % 2 + 2 by rfl, e2, Model.roundAt_eq_round]
    exact hup _ (round_ceil_point z)
  | away =>
    rw [show cellSel .away n = n - n % 2 + 2 by rfl, e2, Model.roundAt_away,
      round_congr (rnd' := ceilRound) (awayRound_eq_ceil hsm)]
    exact hup _ (round_ceil_point z)
  | nearest =>
    rw [show cellSel .nearest n = n + n % 2 by rfl]
    exact hnear _ (round_nearestEven_point z)
  | nearestAway =>
    rw [show cellSel .nearestAway n = n + n % 2 by rfl, Model.roundAt_nearestAway]
    exact hnear _ (round_toNearest_point _ z)

/-- Two reals strictly inside one cell round alike in every mode. -/
theorem roundAt_eq_of_cell (m : Model.IEEERoundingMode) (n : ℕ) {a b : ℝ} (ha1 : g54 n < a)
    (ha2 : a < g54 (n + 1)) (hb1 : g54 n < b) (hb2 : b < g54 (n + 1)) :
    Model.roundAt fmt a m = Model.roundAt fmt b m := by
  rw [roundAt_cell m n ha1 ha2, roundAt_cell m n hb1 hb2]

/-- The points of the cell `n` and its selection, on one scale. -/
private theorem g54_order (n : ℕ) :
    g54 (n - n % 2) ≤ g54 n ∧ g54 n < g54 (n + 1) ∧
      g54 (n + 1) ≤ g54 (n - n % 2 + 2) := by
  obtain ⟨N, K, -, hN, -, hpar, hg⟩ := g54_scale (n - n % 2)
  have hNe : N % 2 = 0 := by omega
  have hK : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have g0 := hg 0 (by norm_num) (by omega)
  have g1 := hg 1 (by norm_num) (by omega)
  have g2 := hg 2 (by norm_num) (by omega)
  simp only [Nat.add_zero] at g0
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have e : n - n % 2 = n := by omega
    rw [e] at g0 g1 g2 ⊢
    rw [g0, g1, g2]
    refine ⟨le_rfl, ?_, ?_⟩ <;> gcongr <;> omega
  · have e1 : n - n % 2 + 1 = n := by omega
    have e2 : n - n % 2 + 2 = n + 1 := by omega
    rw [e1] at g1; rw [e2] at g2
    rw [e2, g0, g1, g2]
    refine ⟨?_, ?_, le_rfl⟩ <;> gcongr <;> omega

/-- **A half-closed cell**: rounding down or toward zero, the lower end of the cell `n` rounds as
its interior; rounding up or away, the upper end does. -/
theorem roundAt_cell_closed (m : Model.IEEERoundingMode) (n : ℕ) {z : ℝ} (h1 : g54 n ≤ z)
    (h2 : z ≤ g54 (n + 1)) (hlo : g54 n = z → m = .down ∨ m = .towardZero)
    (hhi : z = g54 (n + 1) → m = .up ∨ m = .away) :
    Model.roundAt fmt z m = g54 (cellSel m n) := by
  obtain ⟨o1, o2, o3⟩ := g54_order n
  obtain ⟨a, ha1, ha2⟩ : ∃ a, g54 n < a ∧ a < g54 (n + 1) :=
    ⟨(g54 n + g54 (n + 1)) / 2, by linarith only [o2], by linarith only [o2]⟩
  have ha := roundAt_cell m n ha1 ha2
  have hfix : Model.roundAt fmt (g54 (cellSel m n)) m = g54 (cellSel m n) := by
    rw [← ha]
    exact Model.roundAt_of_genericFormat fmt (Model.genericFormat_roundAt fmt a m) m
  rcases h1.lt_or_eq with h1 | h1
  · rcases h2.lt_or_eq with h2 | h2
    · exact roundAt_cell m n h1 h2
    · -- the upper end, rounding up or away: between the interior and the point selected
      have hm := hhi h2
      have hsel : cellSel m n = n - n % 2 + 2 := by rcases hm with rfl | rfl <;> rfl
      have hle : Model.roundAt fmt a m ≤ Model.roundAt fmt z m :=
        Model.roundAt_mono fmt (by linarith only [ha2, h2]) m
      have hge : Model.roundAt fmt z m ≤ Model.roundAt fmt (g54 (cellSel m n)) m :=
        Model.roundAt_mono fmt (by rw [hsel, h2]; exact o3) m
      rw [ha] at hle; rw [hfix] at hge
      exact le_antisymm hge hle
  · -- the lower end, rounding down or toward zero
    have hm := hlo h1
    have hsel : cellSel m n = n - n % 2 := by rcases hm with rfl | rfl <;> rfl
    have hle : Model.roundAt fmt z m ≤ Model.roundAt fmt a m :=
      Model.roundAt_mono fmt (by linarith only [ha1, h1]) m
    have hge : Model.roundAt fmt (g54 (cellSel m n)) m ≤ Model.roundAt fmt z m :=
      Model.roundAt_mono fmt (by rw [hsel, ← h1]; exact o1) m
    rw [ha] at hle; rw [hfix] at hge
    exact le_antisymm hle hge

end Mathri.F64
