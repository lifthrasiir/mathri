/-
How close a binary32 value can come to a nonzero multiple of π: one row of rationals per binade,
checked by `decide`, given rational bounds `lo < π < hi` (`Mathri.Real.PiBounds`).
-/
module

public import Mathri.F32.Grid

@[expose] public section

namespace Mathri.F32

/-- `2^e` as a rational. -/
def pow2Q (e : ℤ) : ℚ := if 0 ≤ e then 2 ^ e.toNat else 1 / 2 ^ (-e).toNat

theorem pow2Q_cast (e : ℤ) : ((pow2Q e : ℚ) : ℝ) = 2 ^ e := by
  unfold pow2Q
  split_ifs with h
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg h]
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), one_div, ← zpow_neg, neg_neg]

end Mathri.F32

/-! ## Distances by binade, from two consecutive convergents

In the binade `[2^E, 2^(E+1))` a grid point is `m·2^(E-23)`, so `|x - kπ| = 2^(E-23)·|m - kβ|` with
`β = π·2^(23-E)`. Two integer pairs `(p₁, q₁)`, `(p₂, q₂)` with `p₁q₂ - p₂q₁ = ±1` (consecutive
convergents of `β`, in practice) whose errors `eᵢ = pᵢ - qᵢβ` have opposite signs bound
`|m - kβ| ≥ |e₁|` for every `0 < k < q₂`: writing `(m, k) = i(p₁, q₁) + j(p₂, q₂)`, either `j = 0`,
or `i` and `j` have opposite signs and `i·e₁`, `j·e₂` add up without cancelling. Larger `k` are far
from the binade altogether. One row per binade replaces enumerating `k`.
-/

namespace Mathri.F32

/-- The lattice argument, over integers and one real `β`. -/
theorem convergent_gap {β : ℝ} {p₁ q₁ p₂ q₂ : ℤ} (hq₁ : 0 < q₁) (hq : q₁ < q₂)
    (hdet : p₁ * q₂ - p₂ * q₁ = 1 ∨ p₁ * q₂ - p₂ * q₁ = -1)
    (hsign : (p₁ - q₁ * β) * (p₂ - q₂ * β) < 0)
    (m k : ℤ) (hk0 : 0 < k) (hk : k < q₂) :
    |(p₁ : ℝ) - q₁ * β| ≤ |(m : ℝ) - k * β| := by
  set D := p₁ * q₂ - p₂ * q₁ with hD
  have hD2 : D * D = 1 := by rcases hdet with h | h <;> rw [h] <;> norm_num
  set i := D * (m * q₂ - k * p₂) with hi
  set j := D * (k * p₁ - m * q₁) with hj
  have hm : m = i * p₁ + j * p₂ := by
    have : i * p₁ + j * p₂ = (D * D) * m := by rw [hi, hj, hD]; ring
    rw [this, hD2, one_mul]
  have hk' : k = i * q₁ + j * q₂ := by
    have : i * q₁ + j * q₂ = (D * D) * k := by rw [hi, hj, hD]; ring
    rw [this, hD2, one_mul]
  set e₁ : ℝ := p₁ - q₁ * β
  set e₂ : ℝ := p₂ - q₂ * β
  have hval : (m : ℝ) - k * β = i * e₁ + j * e₂ := by
    rw [hm, hk']; push_cast; ring
  rw [hval]
  have hi0 : i ≠ 0 := by
    rintro h
    rw [h, zero_mul, zero_add] at hk'
    rcases lt_trichotomy j 0 with hj0 | hj0 | hj0
    · nlinarith
    · rw [hj0, zero_mul] at hk'; omega
    · nlinarith
  have hiabs : (1 : ℝ) ≤ |(i : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi0
  by_cases hj0 : j = 0
  · rw [hj0]; simp only [Int.cast_zero, zero_mul, add_zero, abs_mul]
    nlinarith [abs_nonneg e₁]
  -- `i` and `j` have opposite signs
  have hij : (i : ℝ) * j < 0 := by
    have : i * j < 0 := by
      rcases lt_or_gt_of_ne hi0 with hi' | hi' <;> rcases lt_or_gt_of_ne hj0 with hj' | hj'
      · nlinarith
      · exact mul_neg_of_neg_of_pos hi' hj'
      · exact mul_neg_of_pos_of_neg hi' hj'
      · nlinarith
    exact_mod_cast this
  have hsame : 0 ≤ (i * e₁) * (j * e₂) := by
    have : (i * e₁) * (j * e₂) = ((i : ℝ) * j) * (e₁ * e₂) := by ring
    rw [this]; exact (mul_pos_of_neg_of_neg hij hsign).le
  have hadd : |(i : ℝ) * e₁ + j * e₂| = |(i : ℝ) * e₁| + |(j : ℝ) * e₂| := by
    rcases le_total 0 ((i : ℝ) * e₁) with ha | ha
    · have hb : 0 ≤ (j : ℝ) * e₂ := by
        rcases ha.lt_or_eq with ha | ha
        · exact nonneg_of_mul_nonneg_right (by linarith [hsame]) ha
        · nlinarith [hsame, abs_nonneg ((j : ℝ) * e₂), hsign, hij]
      rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by linarith)]
    · have hb : (j : ℝ) * e₂ ≤ 0 := by
        rcases ha.lt_or_eq with ha | ha
        · by_contra hb; have := lt_of_not_ge hb; nlinarith
        · nlinarith [hsame, hsign, hij]
      rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (by linarith)]; ring
  rw [hadd, abs_mul]
  nlinarith [abs_nonneg e₁, abs_nonneg ((j : ℝ) * e₂)]

/-- `convergent_gap` with the signs and the size of `e₁` read off bounds `βlo < β < βhi`. -/
theorem gap_of_bounds {β βlo βhi d : ℝ} (hlo : βlo < β) (hhi : β < βhi) (hd : 0 < d)
    {p₁ q₁ p₂ q₂ : ℤ} (hq₁ : 0 < q₁) (hq : q₁ < q₂)
    (hdet : p₁ * q₂ - p₂ * q₁ = 1 ∨ p₁ * q₂ - p₂ * q₁ = -1)
    (hsign : (d ≤ p₁ - q₁ * βhi ∧ p₂ - q₂ * βlo ≤ 0) ∨ (d ≤ q₁ * βlo - p₁ ∧ 0 ≤ p₂ - q₂ * βhi))
    (m k : ℤ) (hk0 : 0 < k) (hk : k < q₂) : d ≤ |(m : ℝ) - k * β| := by
  have hq₁r : (0 : ℝ) < q₁ := by exact_mod_cast hq₁
  have hq₂r : (0 : ℝ) < q₂ := by exact_mod_cast hq₁.trans hq
  have h1 : (q₁ : ℝ) * βlo < q₁ * β := mul_lt_mul_of_pos_left hlo hq₁r
  have h2 : (q₁ : ℝ) * β < q₁ * βhi := mul_lt_mul_of_pos_left hhi hq₁r
  have h3 : (q₂ : ℝ) * βlo < q₂ * β := mul_lt_mul_of_pos_left hlo hq₂r
  have h4 : (q₂ : ℝ) * β < q₂ * βhi := mul_lt_mul_of_pos_left hhi hq₂r
  rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have he1 : d ≤ (p₁ : ℝ) - q₁ * β := by linarith
    have hs : ((p₁ : ℝ) - q₁ * β) * (p₂ - q₂ * β) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have := convergent_gap hq₁ hq hdet hs m k hk0 hk
    exact he1.trans ((le_abs_self _).trans this)
  · have he1 : d ≤ (q₁ : ℝ) * β - p₁ := by linarith
    have hs : ((p₁ : ℝ) - q₁ * β) * (p₂ - q₂ * β) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have := convergent_gap hq₁ hq hdet hs m k hk0 hk
    exact he1.trans ((neg_le_abs _).trans' (by linarith) |>.trans this)

/-- The row of binade `E`: convergents `(p₁, q₁, p₂, q₂)` of `π·2^(23-E)` that put every grid point
of the binade at least `δ` from every nonzero multiple of π, given `lo < π < hi`. -/
def binadeOK (lo hi δ : ℚ) (row : ℤ × ℤ × ℤ × ℤ × ℤ) : Bool :=
  let (E, p₁, q₁, p₂, q₂) := row
  let βlo := lo * pow2Q (23 - E)
  let βhi := hi * pow2Q (23 - E)
  let d := δ * pow2Q (23 - E)
  decide (0 < q₁) && decide (q₁ < q₂) && decide (0 < lo) && decide (0 < δ) &&
    decide (p₁ * q₂ - p₂ * q₁ = 1 ∨ p₁ * q₂ - p₂ * q₁ = -1) &&
    -- `q₂π` is beyond the binade
    decide (pow2Q (E + 1) + δ ≤ q₂ * lo) &&
    -- opposite signs, and `|e₁| ≥ d`
    ((decide (d ≤ p₁ - q₁ * βhi) && decide (p₂ - q₂ * βlo ≤ 0)) ||
      (decide (d ≤ q₁ * βlo - p₁) && decide (0 ≤ p₂ - q₂ * βhi)))

theorem dist_of_binade {lo hi δ : ℚ} (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi)
    {row : ℤ × ℤ × ℤ × ℤ × ℤ} (hrow : binadeOK lo hi δ row = true) {x : ℝ} (hx : OnGrid x)
    (hE : (2 : ℝ) ^ row.1 ≤ |x|) (hE1 : |x| < 2 ^ (row.1 + 1)) (k : ℤ) (hk0 : k ≠ 0) :
    (δ : ℝ) ≤ |x - k * Real.pi| := by
  obtain ⟨E, p₁, q₁, p₂, q₂⟩ := row
  simp only [binadeOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc] at hrow
  obtain ⟨hq₁, hq, hlo0, hδ0, hdet, hfar, hsign⟩ := hrow
  simp only at hE hE1
  have hpos : (0 : ℝ) < 2 ^ (23 - E) := by positivity
  have hq2 : (0 : ℝ) < 2 ^ (E - 23) := by positivity
  have hinv : (2 : ℝ) ^ (E - 23) * 2 ^ (23 - E) = 1 := by
    rw [← zpow_add₀ two_ne_zero]; simp
  have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ0
  have hlor : (0 : ℝ) < lo := by exact_mod_cast hlo0
  have hfar' : (2 : ℝ) ^ (E + 1) + δ ≤ q₂ * lo := by
    have : (((pow2Q (E + 1) + δ : ℚ)) : ℝ) ≤ ((q₂ * lo : ℚ) : ℝ) := by exact_mod_cast hfar
    push_cast at this; rwa [pow2Q_cast] at this
  have hsign' : ((δ : ℝ) * 2 ^ (23 - E) ≤ p₁ - q₁ * (hi * 2 ^ (23 - E)) ∧
        (p₂ : ℝ) - q₂ * (lo * 2 ^ (23 - E)) ≤ 0) ∨
      ((δ : ℝ) * 2 ^ (23 - E) ≤ q₁ * (lo * 2 ^ (23 - E)) - p₁ ∧
        (0 : ℝ) ≤ p₂ - q₂ * (hi * 2 ^ (23 - E))) := by
    rcases hsign with ⟨a, b⟩ | ⟨a, b⟩
    · left
      have a' : ((δ * pow2Q (23 - E) : ℚ) : ℝ) ≤ ((p₁ - q₁ * (hi * pow2Q (23 - E)) : ℚ) : ℝ) := by
        exact_mod_cast a
      have b' : ((p₂ - q₂ * (lo * pow2Q (23 - E)) : ℚ) : ℝ) ≤ ((0 : ℚ) : ℝ) := by exact_mod_cast b
      push_cast at a' b'; rw [pow2Q_cast] at a' b'; exact ⟨a', b'⟩
    · right
      have a' : ((δ * pow2Q (23 - E) : ℚ) : ℝ) ≤ ((q₁ * (lo * pow2Q (23 - E)) - p₁ : ℚ) : ℝ) := by
        exact_mod_cast a
      have b' : ((0 : ℚ) : ℝ) ≤ ((p₂ - q₂ * (hi * pow2Q (23 - E)) : ℚ) : ℝ) := by exact_mod_cast b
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
  -- the grid point and the gap
  obtain ⟨m, hm⟩ := exists_int_of_le hx E hE
  have hscale : x - k * Real.pi = 2 ^ (E - 23) * ((m : ℝ) - k * (Real.pi * 2 ^ (23 - E))) := by
    rw [hm]; linear_combination ((k : ℝ) * Real.pi) * hinv
  have hgap := gap_of_bounds (β := Real.pi * 2 ^ (23 - E)) (mul_lt_mul_of_pos_right hlo hpos)
    (mul_lt_mul_of_pos_right hhi hpos) (mul_pos hδr hpos) hq₁ hq hdet hsign' m k hkpos hkq
  rw [hscale, abs_mul, abs_of_pos hq2]
  calc (δ : ℝ) = 2 ^ (E - 23) * (δ * 2 ^ (23 - E)) := by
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

end Mathri.F32
