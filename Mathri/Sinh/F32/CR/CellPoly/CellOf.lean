/-
From the checks to the cells of the 25-bit grid (`Mathri.F32.g25`).

* `cell_of_good_far`: a value `V ≥ 2^-126` such that `V ± b'` round alike to nearest (no midpoint of
  binary32 within `b'`, from a region of midpoints) and no binary32 number lies within `b'` (from its
  twin of points) lies, widened by `2^-48·V < b'`, inside one cell.
* `sinhIn_sound`, `coshIn_sound`, `tanhIn_sound`: what the checks of `Mathri.Sinh.F32.CR.CellPoly`
  say about an enclosed `E`.
* `near_sinh`, `near_cosh`, `near_tanh`: a listed input lies in its cell.
-/
module

public import Mathri.F32.Cell
public import Mathri.F32.CellReal
public import Mathri.F32.ExpEncReal
public import Mathri.Sinh.F32.CR.CellPoly.NearDefs
import Mathri.F32.RoundNear
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Sinh.F32.CR.CellPoly

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem two_add (K : ℤ) (n : ℕ) : (2 : ℝ) ^ (K + n) = 2 ^ n * 2 ^ K := by
  rw [zpow_add₀ (by norm_num), zpow_natCast, mul_comm]

/-- Every rounding of a real in `[2^(K+24), 2^(K+26))` is a multiple of `2^(K+1)`, `K ≥ -150`. -/
private theorem mul_two_ulp {K : ℤ} {z : ℝ} (h1 : (2 : ℝ) ^ 24 * 2 ^ K ≤ z)
    (h2 : z < 2 ^ 26 * 2 ^ K) : ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ (K + 1) := by
  by_cases hK1 : K + 1 ≤ -149
  · exact roundAt_mul_of_le z hK1
  · refine roundAt_mul_of_binade (by omega) ?_ ?_
    · rwa [show K + 1 + 23 = K + (24 : ℕ) by push_cast; ring, two_add]
    · rwa [show K + 1 + 25 = K + (26 : ℕ) by push_cast; ring, two_add]

/-- No midpoint `(2i + 1)·2^K` of binary32, `2^23 ≤ i < 2^24`, lies within `b < b'` of `V` when
`V ± b'` round alike. -/
private theorem no_mid {V b b' : ℝ} {K : ℤ} (hK : -150 ≤ K)
    (hgood : Model.roundAt fmt (V - b') = Model.roundAt fmt (V + b')) (hbb : b < b')
    (hbu : b + b' < 2 ^ K) {i : ℕ} (hi1 : 2 ^ 23 ≤ i) (hi2 : i < 2 ^ 24)
    (h1 : V - b ≤ (2 * i + 1) * 2 ^ K) (h2 : (2 * i + 1) * 2 ^ K ≤ V + b) : False := by
  set u : ℝ := 2 ^ K with hu
  have hu0 : 0 < u := zpow_pos (by norm_num) K
  have e1 : (2 : ℝ) ^ (K + 1) = 2 * u := by rw [zpow_add_one₀ (by norm_num), mul_comm]
  have hi1' : (2 : ℝ) ^ 23 ≤ i := by exact_mod_cast hi1
  have hi2' : (i : ℝ) + 1 ≤ 2 ^ 24 := by exact_mod_cast hi2
  have hiu1 : (2 : ℝ) ^ 23 * u ≤ i * u := mul_le_mul_of_nonneg_right hi1' hu0.le
  have hiu2 : ((i : ℝ) + 1) * u ≤ 2 ^ 24 * u := mul_le_mul_of_nonneg_right hi2' hu0.le
  have hz1a : (2 : ℝ) ^ 24 * u ≤ V - b' := by linarith only [h1, h2, hiu1, hbu, hbb]
  have hz1b : V - b' < 2 ^ 26 * u := by linarith only [h1, h2, hiu2, hbu, hu0, hbb]
  have hz2a : (2 : ℝ) ^ 24 * u ≤ V + b' := by linarith only [h1, h2, hiu1, hbu, hbb]
  have hz2b : V + b' < 2 ^ 26 * u := by linarith only [h1, h2, hiu2, hbu, hu0, hbb]
  have r1 : Model.roundAt fmt (V - b') = ((i : ℤ) : ℝ) * 2 ^ (K + 1) := by
    refine roundAt_eq_of_near (mul_two_ulp hz1a hz1b)
      (onGrid_of_int _ _ (by rw [Int.abs_natCast]; omega) (by omega)) ?_
    rw [e1, abs_lt]; push_cast; constructor <;> linarith only [h1, h2, hbb, hbu, hu0]
  have hg2 : OnGrid ((((i + 1 : ℕ) : ℤ) : ℝ) * 2 ^ (K + 1)) := by
    rcases Nat.lt_or_ge (i + 1) (2 ^ 24) with h | h
    · exact onGrid_of_int _ _ (by rw [Int.abs_natCast]; omega) (by omega)
    · have e : (((i + 1 : ℕ) : ℤ) : ℝ) * 2 ^ (K + 1) = (((2 ^ 23 : ℕ) : ℤ) : ℝ) * 2 ^ (K + 2) := by
        rw [show i + 1 = 2 ^ 24 by omega, show K + 2 = K + 1 + 1 by ring,
          zpow_add_one₀ (a := (2 : ℝ)) (by norm_num) (K + 1)]
        push_cast; ring
      rw [e]; exact onGrid_of_int _ _ (by rw [Int.abs_natCast]; norm_num) (by omega)
  have r2 : Model.roundAt fmt (V + b') = (((i + 1 : ℕ) : ℤ) : ℝ) * 2 ^ (K + 1) := by
    refine roundAt_eq_of_near (mul_two_ulp hz2a hz2b) hg2 ?_
    rw [e1, abs_lt]; push_cast; constructor <;> linarith only [h1, h2, hbb, hbu, hu0]
  rw [r1, r2, e1] at hgood
  push_cast at hgood
  nlinarith only [hgood, hu0]

/-- **A value in one cell**: `V ≥ 2^-126`, `V ± b'` round alike and no binary32 number lies within
`b'` of `V`, `2^-48·V < b' ≤ 2^-30·V`. -/
theorem cell_of_good_far {V b' : ℝ} (hV : (2 : ℝ) ^ (-126 : ℤ) ≤ V) (hb1 : 1 / 2 ^ 48 * V < b')
    (hb2 : b' ≤ V / 2 ^ 30) (hgood : Model.roundAt fmt (V - b') = Model.roundAt fmt (V + b'))
    (hfar : ∀ (n : ℕ) (e : ℤ), -149 ≤ e → n < 2 ^ 24 → |(n : ℝ) * 2 ^ e - V| ≤ b' → False) :
    ∃ n : ℕ, g25 n < V - 1 / 2 ^ 48 * V ∧ V + 1 / 2 ^ 48 * V < g25 (n + 1) := by
  have hV0 : 0 < V := lt_of_lt_of_le (zpow_pos (by norm_num) _) hV
  set KB := Int.log 2 V
  have hl1 : (2 : ℝ) ^ KB ≤ V := Int.zpow_log_le_self (by norm_num) hV0
  have hl2 : V < 2 ^ (KB + 1) := Int.lt_zpow_succ_log_self (by norm_num) V
  have hKB : -126 ≤ KB := by
    by_contra h
    have : (2 : ℝ) ^ (KB + 1) ≤ 2 ^ (-126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [hl2, this, hV]
  set K := KB - 24 with hKdef
  set u : ℝ := 2 ^ K with hu
  have hu0 : 0 < u := zpow_pos (by norm_num) K
  have hV1 : (2 : ℝ) ^ 24 * u ≤ V := by
    rwa [hu, ← two_add, show K + (24 : ℕ) = KB by push_cast; omega]
  have hV2 : V < 2 ^ 25 * u := by
    rwa [hu, ← two_add, show K + (25 : ℕ) = KB + 1 by push_cast; omega]
  set b := 1 / 2 ^ 48 * V with hb
  have hb0 : 0 ≤ b := by positivity
  have hbu : b + b' < u := by
    have : V / 2 ^ 30 ≤ u / 32 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hV2]
    linarith only [hb1, hb2, this, hu0]
  -- `a·u < c·u` gives `a < c`
  have cancel : ∀ a c : ℝ, a * u < c * u → a < c := fun a c h => lt_of_mul_lt_mul_right h hu0.le
  -- no multiple of `2^K` within `b` of `V`
  have nomult : ∀ k : ℕ, V - b ≤ k * u → (k : ℝ) * u ≤ V + b → False := by
    intro k h1 h2
    have hk1 : 2 ^ 24 ≤ k := by
      have e : ((k : ℝ) + 1) * u = k * u + u := by ring
      have : (2 : ℝ) ^ 24 < k + 1 := cancel _ _ (by linarith only [h1, hV1, hbu, hb0, hb1, e])
      have : ((2 ^ 24 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith only [this]
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have hk2 : k ≤ 2 ^ 25 := by
      have e : ((2 : ℝ) ^ 25 + 1) * u = 2 ^ 25 * u + u := by ring
      have : (k : ℝ) < 2 ^ 25 + 1 := cancel _ _ (by linarith only [h2, hV2, hbu, hb0, hb1, e])
      have : ((k : ℕ) : ℝ) < ((2 ^ 25 + 1 : ℕ) : ℝ) := by push_cast; linarith only [this]
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · have hab : |((2 * i : ℕ) : ℝ) * u - V| ≤ b' := by
        rw [abs_le]; constructor <;> linarith only [h1, h2, hb1]
      have hK1 : (2 : ℝ) ^ (K + 1) = 2 * u := by rw [zpow_add_one₀ (by norm_num), mul_comm]
      have hK2 : (2 : ℝ) ^ (K + 2) = 4 * u := by
        rw [show K + 2 = K + 1 + 1 by ring, zpow_add_one₀ (by norm_num), hK1]; ring
      rcases Nat.lt_or_ge i (2 ^ 24) with hi | hi
      · refine hfar i (K + 1) (by omega) hi ?_
        rw [hK1]; convert hab using 3; push_cast; ring
      · refine hfar (2 ^ 23) (K + 2) (by omega) (by norm_num) ?_
        rw [hK2]; convert hab using 3; rw [show i = 2 ^ 24 by omega]; push_cast; ring
    · exact no_mid (by omega) hgood hb1 hbu (i := i) (by omega) (by omega)
        (by push_cast at h1; linarith only [h1]) (by push_cast at h2; linarith only [h2])
  -- the cell `(N·2^K, (N+1)·2^K)`
  have hq0 : 0 ≤ (V - b) / u := div_nonneg (by rw [hb]; linarith only [hV0]) hu0.le
  set N := ⌊(V - b) / u⌋₊
  have hN1 : (N : ℝ) * u ≤ V - b := (le_div_iff₀ hu0).1 (Nat.floor_le hq0)
  have hN2 : V - b < ((N : ℝ) + 1) * u := (div_lt_iff₀ hu0).1 (Nat.lt_floor_add_one _)
  have c1 : (N : ℝ) * u < V - b :=
    lt_of_le_of_ne hN1 fun h => nomult N h.ge (by linarith only [hN1, hb0])
  have c2 : V + b < ((N : ℝ) + 1) * u := by
    by_contra h
    exact nomult (N + 1) (by push_cast; linarith only [hN2]) (by push_cast; linarith only [h])
  have hN24 : 2 ^ 24 ≤ N := by
    have : (2 : ℝ) ^ 24 < N + 1 := cancel _ _ (by linarith only [c2, hV1, hb0])
    have : ((2 ^ 24 : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith only [this]
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hN25 : N < 2 ^ 25 := by
    have : (N : ℝ) < 2 ^ 25 := cancel _ _ (by linarith only [c1, hV2, hb0])
    have : ((N : ℕ) : ℝ) < ((2 ^ 25 : ℕ) : ℝ) := by push_cast; linarith only [this]
    exact_mod_cast this
  obtain ⟨g1, g2⟩ := g25_cellIdx (K := K) (by omega) hN25 (Or.inr hN24)
  exact ⟨cellIdx K N, by rw [g1]; exact c1, by rw [g2]; exact c2⟩

/-! ## The listed inputs -/

theorem g25s_eq (n : ℕ) : (g25s n : ℝ) = g25 n * 2 ^ 200 := by
  unfold g25s g25
  split_ifs with h
  · push_cast
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) 200, ← zpow_add₀ (by norm_num)]; norm_num
  · push_cast
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) 200, ← zpow_add₀ (by norm_num), ← zpow_natCast]
    congr 2; push_cast; ring

private theorem g25_of_s {a : ℕ} : g25 a = (g25s a : ℝ) / 2 ^ 200 := by
  rw [g25s_eq]; field_simp

/-- `sinhIn`: `a < 2^200·(E - 1/E)/2 < b`. -/
theorem sinhIn_sound {P lo hi a b : ℕ} (h : sinhIn P lo hi a b = true) {E : ℝ}
    (h1 : (lo : ℝ) ≤ 2 ^ P * E) (h2 : 2 ^ P * E ≤ hi) :
    (a : ℝ) / 2 ^ 200 < (E - E⁻¹) / 2 ∧ (E - E⁻¹) / 2 < (b : ℝ) / 2 ^ 200 := by
  simp only [sinhIn, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨hp, ha⟩, hb⟩ := h
  have hlo : 2 ^ P * 2 ^ P ≤ lo * lo := Nat.mul_le_mul hp hp
  have hhi' : lo ≤ hi := by exact_mod_cast h1.trans h2
  have hhi : 2 ^ P * 2 ^ P ≤ hi * hi := Nat.mul_le_mul (hp.trans hhi') (hp.trans hhi')
  have dl : ((lo * lo - 2 ^ P * 2 ^ P : ℕ) : ℝ) = (lo : ℝ) * lo - 2 ^ P * 2 ^ P := by
    push_cast [Nat.cast_sub hlo]; ring
  have dh : ((hi * hi - 2 ^ P * 2 ^ P : ℕ) : ℝ) = (hi : ℝ) * hi - 2 ^ P * 2 ^ P := by
    push_cast [Nat.cast_sub hhi]; ring
  have ha' : (a : ℝ) * (2 * lo * 2 ^ P) < ((lo : ℝ) * lo - 2 ^ P * 2 ^ P) * 2 ^ 200 := by
    rw [← dl]; exact_mod_cast ha
  have hb' : ((hi : ℝ) * hi - 2 ^ P * 2 ^ P) * 2 ^ 200 < b * (2 * hi * 2 ^ P) := by
    rw [← dh]; exact_mod_cast hb
  have hp0 : (0 : ℝ) < 2 ^ P := by positivity
  have hl0 : (2 : ℝ) ^ P ≤ lo := by exact_mod_cast hp
  have hE0 : 0 < E := by nlinarith only [h1, hl0, hp0]
  set p : ℝ := 2 ^ P
  set l : ℝ := (lo : ℝ)
  set m : ℝ := (hi : ℝ)
  have hl : 0 < l := lt_of_lt_of_le hp0 hl0
  have hm : 0 < m := by nlinarith only [h1, h2, hl]
  -- `l/p ≤ E ≤ m/p`, and `t - 1/t` increases
  have hL : l / p ≤ E := by rw [div_le_iff₀ hp0]; linarith only [h1]
  have hM : E ≤ m / p := by rw [le_div_iff₀ hp0]; linarith only [h2]
  have mono : ∀ x y : ℝ, 0 < x → x ≤ y → x - x⁻¹ ≤ y - y⁻¹ := fun x y hx hxy => by
    have := inv_anti₀ hx hxy; linarith only [this, hxy]
  have eL : l / p - (l / p)⁻¹ = (l * l - p * p) / (l * p) := by field_simp
  have eM : m / p - (m / p)⁻¹ = (m * m - p * p) / (m * p) := by field_simp
  constructor
  · have := mono _ _ (by positivity) hL
    rw [eL] at this
    have : (a : ℝ) / 2 ^ 200 < (l * l - p * p) / (l * p) / 2 := by
      rw [div_div, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith only [ha']
    linarith
  · have := mono _ _ hE0 hM
    rw [eM] at this
    have : (m * m - p * p) / (m * p) / 2 < (b : ℝ) / 2 ^ 200 := by
      rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hb']
    linarith

/-- `coshIn`: `a < 2^200·(E + 1/E)/2 < b`. -/
theorem coshIn_sound {P lo hi a b : ℕ} (h : coshIn P lo hi a b = true) {E : ℝ}
    (h1 : (lo : ℝ) ≤ 2 ^ P * E) (h2 : 2 ^ P * E ≤ hi) :
    (a : ℝ) / 2 ^ 200 < (E + E⁻¹) / 2 ∧ (E + E⁻¹) / 2 < (b : ℝ) / 2 ^ 200 := by
  simp only [coshIn, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨hp, ha⟩, hb⟩ := h
  have ha' : (a : ℝ) * (2 * lo * 2 ^ P) < ((lo : ℝ) * lo + 2 ^ P * 2 ^ P) * 2 ^ 200 := by
    exact_mod_cast ha
  have hb' : ((hi : ℝ) * hi + 2 ^ P * 2 ^ P) * 2 ^ 200 < b * (2 * hi * 2 ^ P) := by
    exact_mod_cast hb
  have hp0 : (0 : ℝ) < 2 ^ P := by positivity
  have hl0 : (2 : ℝ) ^ P ≤ lo := by exact_mod_cast hp
  set p : ℝ := 2 ^ P
  set l : ℝ := (lo : ℝ)
  set m : ℝ := (hi : ℝ)
  have hl : 0 < l := lt_of_lt_of_le hp0 hl0
  have hm : 0 < m := by nlinarith only [h1, h2, hl]
  have hL : l / p ≤ E := by rw [div_le_iff₀ hp0]; linarith only [h1]
  have hM : E ≤ m / p := by rw [le_div_iff₀ hp0]; linarith only [h2]
  have hL1 : 1 ≤ l / p := by rw [le_div_iff₀ hp0]; linarith only [hl0]
  -- `t + 1/t` increases from `1`
  have mono : ∀ x y : ℝ, 1 ≤ x → x ≤ y → x + x⁻¹ ≤ y + y⁻¹ := fun x y hx hxy => by
    have hx0 : 0 < x := by linarith only [hx]
    have hy0 : 0 < y := by linarith only [hx, hxy]
    have e : y + y⁻¹ - (x + x⁻¹) = (y - x) * (x * y - 1) / (x * y) := by field_simp; ring
    have : 0 ≤ (y - x) * (x * y - 1) / (x * y) :=
      div_nonneg (mul_nonneg (by linarith only [hxy]) (by nlinarith only [hx, hxy])) (by positivity)
    linarith only [e, this]
  have eL : l / p + (l / p)⁻¹ = (l * l + p * p) / (l * p) := by field_simp
  have eM : m / p + (m / p)⁻¹ = (m * m + p * p) / (m * p) := by field_simp
  constructor
  · have := mono _ _ hL1 hL
    rw [eL] at this
    have : (a : ℝ) / 2 ^ 200 < (l * l + p * p) / (l * p) / 2 := by
      rw [div_div, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith only [ha']
    linarith
  · have := mono _ _ (hL1.trans hL) hM
    rw [eM] at this
    have : (m * m + p * p) / (m * p) / 2 < (b : ℝ) / 2 ^ 200 := by
      rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hb']
    linarith

/-- `tanhIn`: `a < 2^200·(E - 1)/(E + 1) < b`. -/
theorem tanhIn_sound {P lo hi a b : ℕ} (h : tanhIn P lo hi a b = true) {E : ℝ}
    (h1 : (lo : ℝ) ≤ 2 ^ P * E) (h2 : 2 ^ P * E ≤ hi) :
    (a : ℝ) / 2 ^ 200 < (E - 1) / (E + 1) ∧ (E - 1) / (E + 1) < (b : ℝ) / 2 ^ 200 := by
  simp only [tanhIn, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨hp, ha⟩, hb⟩ := h
  have hhi' : lo ≤ hi := by exact_mod_cast h1.trans h2
  have dl : ((lo - 2 ^ P : ℕ) : ℝ) = (lo : ℝ) - 2 ^ P := by push_cast [Nat.cast_sub hp]; ring
  have dh : ((hi - 2 ^ P : ℕ) : ℝ) = (hi : ℝ) - 2 ^ P := by
    push_cast [Nat.cast_sub (hp.trans hhi')]; ring
  have ha' : (a : ℝ) * (lo + 2 ^ P) < ((lo : ℝ) - 2 ^ P) * 2 ^ 200 := by
    rw [← dl]; exact_mod_cast ha
  have hb' : ((hi : ℝ) - 2 ^ P) * 2 ^ 200 < b * (hi + 2 ^ P) := by
    rw [← dh]; exact_mod_cast hb
  have hp0 : (0 : ℝ) < 2 ^ P := by positivity
  have hl0 : (2 : ℝ) ^ P ≤ lo := by exact_mod_cast hp
  set p : ℝ := 2 ^ P
  set l : ℝ := (lo : ℝ)
  set m : ℝ := (hi : ℝ)
  have hl : 0 < l := lt_of_lt_of_le hp0 hl0
  have hE0 : 0 < E := by nlinarith only [h1, hl, hp0]
  have hm : 0 < m := by nlinarith only [h1, h2, hl]
  have hL : l / p ≤ E := by rw [div_le_iff₀ hp0]; linarith only [h1]
  have hM : E ≤ m / p := by rw [le_div_iff₀ hp0]; linarith only [h2]
  have mono : ∀ x y : ℝ, 0 < x → x ≤ y → (x - 1) / (x + 1) ≤ (y - 1) / (y + 1) := fun x y hx hxy => by
    rw [div_le_div_iff₀ (by linarith only [hx]) (by linarith only [hx, hxy])]
    nlinarith only [hxy]
  have eL : (l / p - 1) / (l / p + 1) = (l - p) / (l + p) := by field_simp
  have eM : (m / p - 1) / (m / p + 1) = (m - p) / (m + p) := by field_simp
  constructor
  · have := mono _ _ (by positivity) hL
    rw [eL] at this
    have : (a : ℝ) / 2 ^ 200 < (l - p) / (l + p) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith only [ha']
    linarith
  · have := mono _ _ hE0 hM
    rw [eM] at this
    have : (m - p) / (m + p) < (b : ℝ) / 2 ^ 200 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hb']
    linarith

/-- The input and the enclosure of a listed check: `x = n·2^-48` and `lo ≤ 2^P·e^(m·x) ≤ hi`. -/
private theorem near_enc {fn : ℕ} {t : NearIn} (h : nearOK fn t = true) :
    Fin32 (ExecFloat.Binary.ofNatBits t.w : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits t.w : Binary32) = (t.n : ℝ) / 2 ^ 48 := by
  simp only [nearOK, Bool.and_eq_true] at h
  obtain ⟨hf, hv⟩ := of_decodes h.1
  exact ⟨hf, by rw [hv]; push_cast; ring⟩

private theorem exp_enc {n lo hi : ℕ} (h : expOK nearP false n 0 0 lo hi = true) :
    (lo : ℝ) ≤ 2 ^ nearP * Real.exp ((n : ℝ) / 2 ^ 48) ∧
      2 ^ nearP * Real.exp ((n : ℝ) / 2 ^ 48) ≤ (hi : ℝ) := by
  have := expOK_sound h
  simp only [expArg, Bool.false_eq_true, ↓reduceIte, one_mul, pow_zero, mul_one, div_one] at this
  exact this

/-- **A listed input of `sinh`** lies in its cell. -/
theorem near_sinh {t : NearIn} (h : nearOK 0 t = true) :
    g25 t.c < Real.sinh (val (ExecFloat.Binary.ofNatBits t.w : Binary32)) ∧
      Real.sinh (val (ExecFloat.Binary.ofNatBits t.w : Binary32)) < g25 (t.c + 1) := by
  rw [(near_enc h).2]
  simp only [nearOK, Bool.and_eq_true] at h
  obtain ⟨-, he, hs⟩ := h
  obtain ⟨e1, e2⟩ := exp_enc he
  have := sinhIn_sound hs e1 e2
  rw [Real.sinh_eq, Real.exp_neg, g25_of_s, g25_of_s]
  exact this

/-- **A listed input of `cosh`** lies in its cell. -/
theorem near_cosh {t : NearIn} (h : nearOK 1 t = true) :
    g25 t.c < Real.cosh (val (ExecFloat.Binary.ofNatBits t.w : Binary32)) ∧
      Real.cosh (val (ExecFloat.Binary.ofNatBits t.w : Binary32)) < g25 (t.c + 1) := by
  rw [(near_enc h).2]
  simp only [nearOK, Bool.and_eq_true] at h
  obtain ⟨-, he, hs⟩ := h
  obtain ⟨e1, e2⟩ := exp_enc he
  have := coshIn_sound hs e1 e2
  rw [Real.cosh_eq, Real.exp_neg, g25_of_s, g25_of_s]
  exact this

/-- **A listed input of `tanh`** lies in its cell. -/
theorem near_tanh {t : NearIn} (h : nearOK 2 t = true) :
    g25 t.c < Real.tanh (val (ExecFloat.Binary.ofNatBits t.w : Binary32)) ∧
      Real.tanh (val (ExecFloat.Binary.ofNatBits t.w : Binary32)) < g25 (t.c + 1) := by
  rw [(near_enc h).2]
  simp only [nearOK, Bool.and_eq_true] at h
  obtain ⟨-, he, hs⟩ := h
  obtain ⟨e1, e2⟩ := exp_enc (n := 2 * t.n) he
  have := tanhIn_sound hs e1 e2
  have e : Real.tanh ((t.n : ℝ) / 2 ^ 48) =
      (Real.exp (((2 * t.n : ℕ) : ℝ) / 2 ^ 48) - 1) / (Real.exp (((2 * t.n : ℕ) : ℝ) / 2 ^ 48) + 1) := by
    set y := (t.n : ℝ) / 2 ^ 48
    have ey : ((2 * t.n : ℕ) : ℝ) / 2 ^ 48 = y + y := by push_cast; ring
    rw [ey, Real.exp_add, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have := Real.exp_pos y
    field_simp
  rw [e, g25_of_s, g25_of_s]
  exact this

end Mathri.Sinh.F32.CR.CellPoly
