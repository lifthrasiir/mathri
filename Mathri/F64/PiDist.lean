/-
How close a binary64 value can come to a nonzero multiple of π: `Mathri.F32.PiDist` at precision
53. The lattice argument (`convergent_gap`, `gap_of_bounds`) is shared; a row per binade is
checked by `decide`, given rational bounds `lo < π < hi`.
-/
module

public import Mathri.F32.PiDist
public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.F64

open Mathri.F32 (pow2Q pow2Q_cast gap_of_bounds)

/-- The row of binade `E`: convergents `(p₁, q₁, p₂, q₂)` of `π·2^(52-E)` that put every binary64 grid point
of the binade at least `δ` from every nonzero multiple of π, given `lo < π < hi`. -/
def binadeOK (lo hi δ : ℚ) (row : ℤ × ℤ × ℤ × ℤ × ℤ) : Bool :=
  let (E, p₁, q₁, p₂, q₂) := row
  let βlo := lo * pow2Q (52 - E)
  let βhi := hi * pow2Q (52 - E)
  let d := δ * pow2Q (52 - E)
  decide (0 < q₁) && decide (q₁ < q₂) && decide (0 < lo) && decide (0 < δ) &&
    decide (p₁ * q₂ - p₂ * q₁ = 1 ∨ p₁ * q₂ - p₂ * q₁ = -1) &&
    -- `q₂π` is beyond the binade
    decide (pow2Q (E + 1) + δ ≤ q₂ * lo) &&
    -- opposite signs, and `|e₁| ≥ d`
    ((decide (d ≤ p₁ - q₁ * βhi) && decide (p₂ - q₂ * βlo ≤ 0)) ||
      (decide (d ≤ q₁ * βlo - p₁) && decide (0 ≤ p₂ - q₂ * βhi)))

private theorem dist_of_binade {lo hi δ : ℚ} (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi)
    {row : ℤ × ℤ × ℤ × ℤ × ℤ} (hrow : binadeOK lo hi δ row = true) {x : ℝ} (hx : OnGrid x)
    (hE : (2 : ℝ) ^ row.1 ≤ |x|) (hE1 : |x| < 2 ^ (row.1 + 1)) (k : ℤ) (hk0 : k ≠ 0) :
    (δ : ℝ) ≤ |x - k * Real.pi| := by
  obtain ⟨E, p₁, q₁, p₂, q₂⟩ := row
  simp only [binadeOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc] at hrow
  obtain ⟨hq₁, hq, hlo0, hδ0, hdet, hfar, hsign⟩ := hrow
  simp only at hE hE1
  have hpos : (0 : ℝ) < 2 ^ (52 - E) := by positivity
  have hq2 : (0 : ℝ) < 2 ^ (E - 52) := by positivity
  have hinv : (2 : ℝ) ^ (E - 52) * 2 ^ (52 - E) = 1 := by
    rw [← zpow_add₀ two_ne_zero]; simp
  have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ0
  have hlor : (0 : ℝ) < lo := by exact_mod_cast hlo0
  have hfar' : (2 : ℝ) ^ (E + 1) + δ ≤ q₂ * lo := by
    have : (((pow2Q (E + 1) + δ : ℚ)) : ℝ) ≤ ((q₂ * lo : ℚ) : ℝ) := by exact_mod_cast hfar
    push_cast at this; rwa [pow2Q_cast] at this
  have hsign' : ((δ : ℝ) * 2 ^ (52 - E) ≤ p₁ - q₁ * (hi * 2 ^ (52 - E)) ∧
        (p₂ : ℝ) - q₂ * (lo * 2 ^ (52 - E)) ≤ 0) ∨
      ((δ : ℝ) * 2 ^ (52 - E) ≤ q₁ * (lo * 2 ^ (52 - E)) - p₁ ∧
        (0 : ℝ) ≤ p₂ - q₂ * (hi * 2 ^ (52 - E))) := by
    rcases hsign with ⟨a, b⟩ | ⟨a, b⟩
    · left
      have a' : ((δ * pow2Q (52 - E) : ℚ) : ℝ) ≤ ((p₁ - q₁ * (hi * pow2Q (52 - E)) : ℚ) : ℝ) := by
        exact_mod_cast a
      have b' : ((p₂ - q₂ * (lo * pow2Q (52 - E)) : ℚ) : ℝ) ≤ ((0 : ℚ) : ℝ) := by exact_mod_cast b
      push_cast at a' b'; rw [pow2Q_cast] at a' b'; exact ⟨a', b'⟩
    · right
      have a' : ((δ * pow2Q (52 - E) : ℚ) : ℝ) ≤ ((q₁ * (lo * pow2Q (52 - E)) - p₁ : ℚ) : ℝ) := by
        exact_mod_cast a
      have b' : ((0 : ℚ) : ℝ) ≤ ((p₂ - q₂ * (hi * pow2Q (52 - E)) : ℚ) : ℝ) := by exact_mod_cast b
      push_cast at a' b'; rw [pow2Q_cast] at a' b'; exact ⟨a', b'⟩
  -- reduce to `k > 0`
  wlog hkpos : 0 < k generalizing x k
  · have hx' : OnGrid (-x) := by
      obtain ⟨m, e, rfl, hm, he⟩ := hx
      exact ⟨-m, e, by push_cast; ring, by rwa [abs_neg], he⟩
    have := this hx' (-k) (neg_ne_zero.2 hk0) (by rwa [abs_neg]) (by rwa [abs_neg]) (by omega)
    rwa [show -x - ((-k : ℤ) : ℝ) * Real.pi = -(x - k * Real.pi) by push_cast; ring,
      abs_neg] at this
  -- far multiples
  by_cases hkq : q₂ ≤ k
  · have h1 : (q₂ : ℝ) * lo ≤ k * Real.pi :=
      mul_le_mul (by exact_mod_cast hkq) hlo.le hlor.le (by exact_mod_cast hkpos.le)
    rw [abs_sub_comm, abs_of_pos (by linarith [le_abs_self x])]
    linarith [le_abs_self x]
  replace hkq := lt_of_not_ge hkq
  -- the binary64 grid point and the gap
  obtain ⟨m, hm⟩ := exists_int_of_le hx E hE
  have hscale : x - k * Real.pi = 2 ^ (E - 52) * ((m : ℝ) - k * (Real.pi * 2 ^ (52 - E))) := by
    rw [hm]; linear_combination ((k : ℝ) * Real.pi) * hinv
  have hgap := gap_of_bounds (β := Real.pi * 2 ^ (52 - E)) (mul_lt_mul_of_pos_right hlo hpos)
    (mul_lt_mul_of_pos_right hhi hpos) (mul_pos hδr hpos) hq₁ hq hdet hsign' m k hkpos hkq
  rw [hscale, abs_mul, abs_of_pos hq2]
  calc (δ : ℝ) = 2 ^ (E - 52) * (δ * 2 ^ (52 - E)) := by
        rw [← mul_assoc, mul_comm _ (δ : ℝ), mul_assoc, hinv, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap hq2.le

/-- Rows for the binades `Emin, Emin + 1, …` bound the distance on `|x| < 2^(Emin + #rows)`; below
`2^Emin` every nonzero multiple of π is far anyway. -/
theorem dist_of_binades {lo hi δ : ℚ} (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi) (Emin : ℤ)
    (rows : List (ℤ × ℤ × ℤ × ℤ × ℤ))
    (hcover : rows.map (·.1) = (List.range rows.length).map (fun i : ℕ => Emin + (i : ℤ)))
    (hrows : rows.all (binadeOK lo hi δ) = true) (hsmall : pow2Q Emin + δ ≤ lo)
    {x : ℝ} (hx : OnGrid x) (hxM : |x| < 2 ^ (Emin + rows.length)) (k : ℤ) (hk0 : k ≠ 0) :
    (δ : ℝ) ≤ |x - k * Real.pi| := by
  have hsmall' : (2 : ℝ) ^ Emin + δ ≤ lo := by
    have : ((pow2Q Emin + δ : ℚ) : ℝ) ≤ lo := by exact_mod_cast hsmall
    push_cast at this; rwa [pow2Q_cast] at this
  by_cases hlow : |x| < 2 ^ Emin
  · -- `|kπ| ≥ π > 2^Emin + δ > |x| + δ`
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have h1 : Real.pi ≤ |(k : ℝ) * Real.pi| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
    have h2 := abs_sub_abs_le_abs_sub ((k : ℝ) * Real.pi) x
    rw [abs_sub_comm] at h2
    linarith
  replace hlow := le_of_not_gt hlow
  have hx0 : 0 < |x| := lt_of_lt_of_le (by positivity) hlow
  set E := Int.log 2 |x| with hEdef
  have hE : (2 : ℝ) ^ E ≤ |x| := Int.zpow_log_le_self (by norm_num) hx0
  have hE1 : |x| < 2 ^ (E + 1) := Int.lt_zpow_succ_log_self (by norm_num) _
  have hEmin : Emin ≤ E := by
    by_contra h
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ Emin := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hEmax : E < Emin + rows.length := by
    by_contra h
    have : (2 : ℝ) ^ (Emin + rows.length) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  obtain ⟨i, hi⟩ : ∃ i : ℕ, E = Emin + i := ⟨(E - Emin).toNat, by omega⟩
  have hilen : i < rows.length := by omega
  have hrowE : (rows.get ⟨i, hilen⟩).1 = E := by
    have h1 : (rows.map (·.1))[i]'(by simpa using hilen) =
        ((List.range rows.length).map (fun i : ℕ => Emin + (i : ℤ)))[i]'(by simpa using hilen) := by
      simp only [hcover]
    rw [List.getElem_map, List.getElem_map, List.getElem_range] at h1
    rw [hi, ← h1]; rfl
  have hok := List.all_eq_true.1 hrows _ (List.get_mem rows ⟨i, hilen⟩)
  exact dist_of_binade hlo hhi hok hx (hrowE ▸ hE) (hrowE ▸ hE1) k hk0

end Mathri.F64
