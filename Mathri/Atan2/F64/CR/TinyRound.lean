/-
Rounding `arctan Q` for `Q = a/b ≤ 2^-54`, `a`, `b` binary64 values: `arctan Q` lies in
`[Q - Q/2^109, Q)` (`atan_tiny109`), and no rounding boundary falls in that interval unless `Q` is
itself one.

* If `RN(arctan Q) < RN(Q)`, the midpoint `M` of the two lies in `[arctan Q, Q]` (`mid_mem`).
  Both are on a lattice `2^F` with `Q/2^109 < 2^(F-54)`, and `a - M·b` on the lattice
  `2^min(e_a, F-1+e_b)`; it is less than that in absolute value, so it is zero: `Q = M`
  (`mid_eq`).
* At or above `2^-1022`, `Q = M` is impossible (`no_tie_normal`): `M` would be an integer `j`,
  `2^54 ≤ j < 2^55`, times a power of two, with `4 ∤ j` (else `M` is on the grid), and the odd
  part of `j` (at least `2^53`) would divide the significand of `a`.
* Below `2^-1022`, `Q = M` is the subnormal midpoint `(2k-1)·2^-1075` with `RN(Q) = k·2^-1074`
  (`tie_sub`), and then `RN(arctan Q) = (k-1)·2^-1074` (`tiny_tie`).

`tiny_cases` gathers them.
-/
module

public import Mathri.F64.Next
public import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-- Below `2^-54`, `arctan Q` lies in `[Q - Q/2^109, Q)`. -/
private theorem atan_tiny109 {Q : ℝ} (h0 : 0 < Q) (h : Q ≤ 1 / 2 ^ 54) :
    Real.arctan Q < Q ∧ Q - Q / 2 ^ 109 ≤ Real.arctan Q := by
  have hs : Q ^ 2 ≤ 1 / 2 ^ 108 := by
    calc Q ^ 2 ≤ (1 / 2 ^ 54) ^ 2 := pow_le_pow_left₀ h0.le h 2
      _ = 1 / 2 ^ 108 := by norm_num
  have hx1 : |Q| < 1 := by rw [abs_of_pos h0]; exact h.trans_lt (by norm_num)
  have he := Mathri.Real.atan_series_err hx1 2
  have hsum : ∑ i ∈ Finset.range 2, (-1 : ℝ) ^ i * Q ^ (2 * i + 1) / (2 * i + 1) =
      Q - Q * Q ^ 2 / 3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
  rw [hsum, abs_of_pos h0] at he
  set s := Q ^ 2 with hsd
  have hs0 : 0 < s := by positivity
  set w := Q * s with hwd
  have hw0 : 0 < w := mul_pos h0 hs0
  have hw : w ≤ Q * (1 / 2 ^ 108) := mul_le_mul_of_nonneg_left hs h0.le
  have hws : w * s ≤ w * (1 / 2 ^ 108) := mul_le_mul_of_nonneg_left hs hw0.le
  have hR : Q * s ^ 2 / (1 - s) ≤ 2 * (w * s) := by
    rw [div_le_iff₀ (by linarith only [hs])]
    have : Q * s ^ 2 = w * s := by rw [hwd]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - s by linarith only [hs])
      (show 0 ≤ 2 * (w * s) by positivity)
    linarith only [this]
  have hab := abs_le.1 (he.trans hR)
  constructor
  · linarith only [hab.2, hws, hw0]
  · linarith only [hab.1, hws, hw, hw0]

/-- A positive real lies in a binade. -/
private theorem binade {x : ℝ} (hx : 0 < x) : ∃ E : ℤ, (2 : ℝ) ^ E ≤ x ∧ x < 2 ^ (E + 1) := by
  refine ⟨Int.log 2 x, ?_, ?_⟩
  · have := Int.zpow_log_le_self (R := ℝ) (b := 2) (by norm_num) hx; exact_mod_cast this
  · have := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) x; exact_mod_cast this

/-- Every grid point is an integer multiple of `2^-1074`. -/
private theorem grid_int {x : ℝ} (h : OnGrid x) : ∃ n : ℤ, x = n * 2 ^ (-1074 : ℤ) := by
  obtain ⟨m, e, rfl, -, he⟩ := h
  refine ⟨m * 2 ^ (e + 1074).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2
  omega

/-- `n·2^e - m·2^f` is an integer multiple of `2^c`, `c` below both exponents. -/
private theorem lat_sub (n m : ℤ) {e f c : ℤ} (h1 : c ≤ e) (h2 : c ≤ f) :
    ∃ K : ℤ, (n : ℝ) * 2 ^ e - m * 2 ^ f = K * 2 ^ c := by
  refine ⟨n * 2 ^ (e - c).toNat - m * 2 ^ (f - c).toNat, ?_⟩
  have he : (2 : ℝ) ^ e = 2 ^ (e - c).toNat * 2 ^ c := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
  have hf : (2 : ℝ) ^ f = 2 ^ (f - c).toNat * 2 ^ c := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
  rw [he, hf]; push_cast; ring

/-- A nonzero integer multiple of `2^c` is at least `2^c` in absolute value. -/
private theorem int_gap {x : ℝ} {c : ℤ} (K : ℤ) (hx : x = K * 2 ^ c) (hne : x ≠ 0) : 2 ^ c ≤ |x| := by
  have hK : K ≠ 0 := by rintro rfl; simp at hx; exact hne hx
  have : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK
  rw [hx, abs_mul, abs_of_pos (two_zpow_pos c)]
  exact le_mul_of_one_le_left (two_zpow_pos c).le this

/-- If `RN(v) < RN(Q)`, their midpoint lies in `[v, Q]`. -/
private theorem mid_mem {v Q : ℝ} (hlt : Model.roundAt fmt v < Model.roundAt fmt Q) :
    v ≤ (Model.roundAt fmt v + Model.roundAt fmt Q) / 2 ∧
      (Model.roundAt fmt v + Model.roundAt fmt Q) / 2 ≤ Q := by
  have h1 : |Model.roundAt fmt v - v| ≤ |Model.roundAt fmt Q - v| :=
    round_nearest (onGrid_roundAt Q) v
  have h2 : |Model.roundAt fmt Q - Q| ≤ |Model.roundAt fmt v - Q| :=
    round_nearest (onGrid_roundAt v) Q
  generalize Model.roundAt fmt v = g at *
  generalize Model.roundAt fmt Q = q at *
  constructor
  · by_contra hc
    push Not at hc
    have h3 := abs_sub_lt_iff.2 ⟨(by linarith only [hc] : q - v < v - g),
      (by linarith only [hlt] : v - q < v - g)⟩
    have h4 := le_abs_self (v - g)
    rw [abs_sub_comm] at h4
    linarith only [h1, h3, h4]
  · by_contra hc
    push Not at hc
    have h3 := abs_sub_lt_iff.2 ⟨(by linarith only [hlt] : g - Q < q - Q),
      (by linarith only [hc] : Q - g < q - Q)⟩
    have h4 := le_abs_self (q - Q)
    linarith only [h2, h3, h4]

/-- **No boundary in `[Q - Q/2^109, Q]`** but `Q` itself: if `RN(v) < RN(Q)`, `Q` is their
midpoint. -/
private theorem mid_eq {a b Q v : ℝ} (ga : OnGrid a) (gb : OnGrid b) (hb : 0 < b) (hQ : Q = a / b)
    (hQ0 : 0 < Q) (hv1 : Q - Q / 2 ^ 109 ≤ v)
    (hlt : Model.roundAt fmt v < Model.roundAt fmt Q) :
    Q = (Model.roundAt fmt v + Model.roundAt fmt Q) / 2 := by
  obtain ⟨hM1, hM2⟩ := mid_mem hlt
  obtain ⟨E, hE1, hE2⟩ := binade hQ0
  have hp := two_zpow_pos E
  -- a lattice `2^F` of both roundings, fine enough
  obtain ⟨F, n1, n2, hn1, hn2, hF⟩ : ∃ F n1 n2 : ℤ, Model.roundAt fmt v = n1 * 2 ^ F ∧
      Model.roundAt fmt Q = n2 * 2 ^ F ∧ Q / 2 ^ 109 < 2 ^ (F - 54) := by
    by_cases hE : -1021 ≤ E
    · have hv : (2 : ℝ) ^ (E - 1) ≤ v := by
        rw [zpow_sub_one₀ two_ne_zero]; linarith only [hE1, hv1, hQ0]
      have hgr : OnGrid ((2 : ℝ) ^ (E - 1)) := by
        simpa using onGrid_of_int 1 (E - 1) (by norm_num) (by omega)
      have g1 : (2 : ℝ) ^ (E - 1) ≤ Model.roundAt fmt v := by
        have := Model.roundAt_mono fmt hv
        rwa [roundAt_of_onGrid hgr] at this
      have hp1 := two_zpow_pos (E - 1)
      obtain ⟨n1, h1⟩ := exists_int_of_le (onGrid_roundAt v) (E - 1)
        (by rw [abs_of_pos (by linarith only [g1, hp1])]; exact g1)
      obtain ⟨n2, h2⟩ := exists_int_of_le (onGrid_roundAt Q) (E - 1)
        (by rw [abs_of_pos (by linarith only [g1, hp1, hlt])]; linarith only [g1, hlt])
      refine ⟨E - 1 - 52, n1, n2, h1, h2, ?_⟩
      have e : (2 : ℝ) ^ (E - 1 - 52 - 54) = 2 ^ (E + 1) * 2 ^ (-108 : ℤ) := by
        rw [← zpow_add₀ two_ne_zero]; congr 1; ring
      rw [e, show (2 : ℝ) ^ (-108 : ℤ) = 1 / 2 ^ 108 by norm_num]
      linarith only [hE2, hQ0]
    · obtain ⟨n1, h1⟩ := grid_int (onGrid_roundAt v)
      obtain ⟨n2, h2⟩ := grid_int (onGrid_roundAt Q)
      refine ⟨-1074, n1, n2, h1, h2, ?_⟩
      have h3 : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-1021 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have e : (2 : ℝ) ^ (-1074 - 54 : ℤ) = 2 ^ (-1021 : ℤ) * (1 / 2 ^ 107) := by
        rw [show (-1074 - 54 : ℤ) = -1021 + -107 by norm_num, zpow_add₀ two_ne_zero]; norm_num
      rw [e]
      have hX := two_zpow_pos (-1021)
      generalize (2 : ℝ) ^ (-1021 : ℤ) = X at hX h3 ⊢
      linarith only [hE2, h3, hQ0, hX]
  obtain ⟨na, ea, ha, hna, -⟩ := ga
  obtain ⟨Eb, hEb1, hEb2⟩ := binade hb
  obtain ⟨nb, hnb⟩ := exists_int_of_le gb Eb (by rw [abs_of_pos hb]; exact hEb1)
  have hMb : a - (Model.roundAt fmt v + Model.roundAt fmt Q) / 2 * b =
      (na : ℝ) * 2 ^ ea - ((n1 + n2) * nb : ℤ) * 2 ^ (F - 1 + (Eb - 52)) := by
    rw [ha, hn1, hn2, hnb]; push_cast
    rw [show F - 1 + (Eb - 52) = F + (Eb - 52) - 1 by ring, zpow_sub_one₀ two_ne_zero,
      zpow_add₀ two_ne_zero]
    ring
  generalize (Model.roundAt fmt v + Model.roundAt fmt Q) / 2 = M at *
  by_contra hne
  have hne' : a - M * b ≠ 0 := by
    intro h0; apply hne; rw [hQ, div_eq_iff hb.ne']; linarith only [h0]
  have hup : |a - M * b| ≤ b * (Q / 2 ^ 109) := by
    have e : b * (a / b) = a := by field_simp
    have : a - M * b = b * (Q - M) := by rw [hQ]; linear_combination -e
    rw [this, abs_mul, abs_of_pos hb, abs_of_nonneg (by linarith only [hM2])]
    exact mul_le_mul_of_nonneg_left (by linarith only [hv1, hM1]) hb.le
  have hbQ : b * (Q / 2 ^ 109) = a / 2 ^ 109 := by rw [hQ]; field_simp
  rcases le_total ea (F - 1 + (Eb - 52)) with hc | hc
  · obtain ⟨K, hK⟩ := lat_sub na ((n1 + n2) * nb) le_rfl hc
    have h1 := int_gap K (hMb.trans hK) hne'
    have hna' : (na : ℝ) < 2 ^ 53 := by
      have : |(na : ℝ)| < 2 ^ 53 := by exact_mod_cast hna
      exact (le_abs_self _).trans_lt this
    have hpa := two_zpow_pos ea
    have h2 : a < 2 ^ 53 * 2 ^ ea := by rw [ha]; exact mul_lt_mul_of_pos_right hna' hpa
    rw [hbQ] at hup
    linarith only [h1, hup, h2, hpa]
  · obtain ⟨K, hK⟩ := lat_sub na ((n1 + n2) * nb) hc le_rfl
    have h1 := int_gap K (hMb.trans hK) hne'
    have hq0 : 0 < Q / 2 ^ 109 := by positivity
    have h2 : b * (Q / 2 ^ 109) < 2 ^ (Eb + 1) * (Q / 2 ^ 109) :=
      mul_lt_mul_of_pos_right hEb2 hq0
    have h3 : 2 ^ (Eb + 1) * (Q / 2 ^ 109) < 2 ^ (Eb + 1) * 2 ^ (F - 54) :=
      mul_lt_mul_of_pos_left hF (two_zpow_pos _)
    have e : (2 : ℝ) ^ (Eb + 1) * 2 ^ (F - 54) = 2 ^ (F - 1 + (Eb - 52)) := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; ring
    linarith only [h1, hup, h2, h3, e]

/-- An odd divisor of `n·2^m`, `n > 0`, is at most `n`. -/
private theorem odd_dvd_le {o n : ℤ} {m : ℕ} (ho : o % 2 = 1) (hd : o ∣ n * 2 ^ m) (hn : 0 < n) :
    o ≤ n := by
  have hc : IsCoprime o 2 := ⟨1, -(o / 2), by omega⟩
  exact Int.le_of_dvd hn ((hc.pow_right (n := m)).dvd_of_dvd_mul_right hd)

/-- **No tie at or above `2^-1022`**: there `a/b` is not the midpoint of two neighbours. -/
private theorem no_tie_normal {a b v Q : ℝ} (ga : OnGrid a) (gb : OnGrid b) (hb : 0 < b)
    (hQ : Q = a / b) (hQ1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ Q)
    (hlt : Model.roundAt fmt v < Model.roundAt fmt Q)
    (hm : Q = (Model.roundAt fmt v + Model.roundAt fmt Q) / 2) : False := by
  have hQ0 : 0 < Q := lt_of_lt_of_le (two_zpow_pos _) hQ1
  obtain ⟨E, hE1, hE2⟩ := binade hQ0
  have hE : -1022 ≤ E := by
    by_contra h
    push Not at h
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [this, hE2, hQ1]
  have herr := roundAt_err Q
  rw [abs_of_pos hQ0] at herr
  have hη : η ≤ Q / 4 := by
    have : (2 : ℝ) ^ (-1075 : ℤ) = 2 ^ (-1022 : ℤ) * (1 / 2 ^ 53) := by
      rw [show (-1075 : ℤ) = -1022 + -53 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    unfold η; rw [this]
    have hX := two_zpow_pos (-1022)
    generalize (2 : ℝ) ^ (-1022 : ℤ) = X at hX hQ1 ⊢
    linarith only [hQ1, hQ0, hX]
  have hu : u * Q ≤ Q / 4 := by
    unfold u; rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]; linarith only [hQ0]
  have hqQ := (abs_le.1 herr).2
  generalize hq : Model.roundAt fmt Q = q at *
  generalize hg : Model.roundAt fmt v = g at *
  have hp := two_zpow_pos (E - 1)
  have g1 : (2 : ℝ) ^ (E - 1) ≤ g := by
    rw [zpow_sub_one₀ two_ne_zero]
    generalize u = U at hu hqQ
    generalize η = H at hη hqQ
    linarith only [hm, hqQ, hη, hu, hE1]
  obtain ⟨n1, h1⟩ := exists_int_of_le (hg ▸ onGrid_roundAt v) (E - 1)
    (by rw [abs_of_pos (by linarith only [g1, hp])]; exact g1)
  obtain ⟨n2, h2⟩ := exists_int_of_le (hq ▸ onGrid_roundAt Q) (E - 1)
    (by rw [abs_of_pos (by linarith only [g1, hp, hlt])]; linarith only [g1, hlt])
  have hQj : Q = ((n1 + n2 : ℤ) : ℝ) * 2 ^ (E - 54) := by
    rw [hm, h1, h2, show E - 54 = E - 1 - 52 - 1 by ring, zpow_sub_one₀ two_ne_zero]; push_cast
    ring
  have hp54 := two_zpow_pos (E - 54)
  have eE : (2 : ℝ) ^ E = 2 ^ 54 * 2 ^ (E - 54) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring
  have eE1 : (2 : ℝ) ^ (E + 1) = 2 ^ 55 * 2 ^ (E - 54) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring
  have hj1 : (2 : ℤ) ^ 54 ≤ n1 + n2 := by
    have : (2 : ℝ) ^ 54 * 2 ^ (E - 54) ≤ ((n1 + n2 : ℤ) : ℝ) * 2 ^ (E - 54) := by
      rw [← eE, ← hQj]; exact hE1
    exact_mod_cast le_of_mul_le_mul_right this hp54
  have hj2 : n1 + n2 < (2 : ℤ) ^ 55 := by
    have : ((n1 + n2 : ℤ) : ℝ) * 2 ^ (E - 54) < 2 ^ 55 * 2 ^ (E - 54) := by
      rw [← eE1, ← hQj]; exact hE2
    exact_mod_cast lt_of_mul_lt_mul_right this hp54.le
  have hq4 : ¬ (4 : ℤ) ∣ n1 + n2 := by
    rintro ⟨i, hi⟩
    have hg : OnGrid Q := by
      have := onGrid_of_int i (E - 52) (by rw [abs_lt]; constructor <;> omega) (by omega)
      convert this using 1
      rw [hQj, hi, show E - 52 = E - 54 + 2 by ring, zpow_add₀ two_ne_zero]; push_cast; ring
    have := roundAt_of_onGrid hg
    rw [hq] at this
    linarith only [this, hm, hlt]
  -- `a = Q·b` through the significands
  obtain ⟨na, ea, ha, hna, -⟩ := ga
  obtain ⟨nb, eb, hbb, hnb, -⟩ := gb
  have hab : (na : ℝ) * 2 ^ ea = ((n1 + n2) * nb : ℤ) * 2 ^ (E - 54 + eb) := by
    rw [← ha, zpow_add₀ two_ne_zero]; push_cast
    have : a = Q * b := by rw [hQ]; field_simp
    rw [this, hQj, hbb]; push_cast; ring
  have hpe := two_zpow_pos (E - 54 + eb)
  have hpa := two_zpow_pos ea
  have hnb0 : 0 < nb := by
    have : (0 : ℝ) < nb * 2 ^ eb := hbb ▸ hb
    exact_mod_cast pos_of_mul_pos_left this (two_zpow_pos eb).le
  have hna0 : 0 < na := by
    have : (0 : ℝ) < na * 2 ^ ea := by
      rw [← ha, show a = Q * b by rw [hQ]; field_simp]; positivity
    exact_mod_cast pos_of_mul_pos_left this hpa.le
  have hna1 : na < 2 ^ 53 := (le_abs_self na).trans_lt hna
  rcases le_total (E - 54 + eb) ea with hd | hd
  · -- `na·2^d = j·nb`
    have e : (2 : ℝ) ^ ea = 2 ^ (ea - (E - 54 + eb)).toNat * 2 ^ (E - 54 + eb) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
    rw [e, ← mul_assoc] at hab
    have hi : na * 2 ^ (ea - (E - 54 + eb)).toNat = (n1 + n2) * nb := by
      exact_mod_cast mul_right_cancel₀ hpe.ne' hab
    rcases Int.emod_two_eq_zero_or_one (n1 + n2) with h | h
    · have := odd_dvd_le (o := (n1 + n2) / 2) (by omega)
        (hi ▸ Dvd.dvd.mul_right ⟨2, by omega⟩ nb) hna0
      omega
    · have := odd_dvd_le (o := n1 + n2) h (hi ▸ Dvd.dvd.mul_right dvd_rfl nb) hna0
      omega
  · -- `na = j·nb·2^d`
    have e : (2 : ℝ) ^ (E - 54 + eb) = 2 ^ (E - 54 + eb - ea).toNat * 2 ^ ea := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
    rw [e, ← mul_assoc] at hab
    have hi : na = (n1 + n2) * nb * 2 ^ (E - 54 + eb - ea).toNat := by
      exact_mod_cast mul_right_cancel₀ hpa.ne' hab
    have h1 : 1 ≤ nb * 2 ^ (E - 54 + eb - ea).toNat := by
      simpa using Int.add_one_le_of_lt (mul_pos hnb0 (by positivity))
    have : n1 + n2 ≤ (n1 + n2) * (nb * 2 ^ (E - 54 + eb - ea).toNat) :=
      le_mul_of_one_le_right (by omega) h1
    rw [← mul_assoc, ← hi] at this
    omega

/-- **The subnormal tie**: below `2^-1022`, the midpoint `Q` of `RN(v) < RN(Q)` is
`(2k-1)·2^-1075` with `RN(Q) = k·2^-1074`, `1 ≤ k ≤ 2^52`. -/
private theorem tie_sub {v Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 2 ^ (-1022 : ℤ))
    (hlt : Model.roundAt fmt v < Model.roundAt fmt Q)
    (hm : Q = (Model.roundAt fmt v + Model.roundAt fmt Q) / 2) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ 52 ∧ Model.roundAt fmt Q = k * 2 ^ (-1074 : ℤ) ∧
      Q = (2 * k - 1) * 2 ^ (-1075 : ℤ) := by
  obtain ⟨n1, h1⟩ := grid_int (onGrid_roundAt v)
  obtain ⟨n2, h2⟩ := grid_int (onGrid_roundAt Q)
  have ht0 := two_zpow_pos (-1075)
  have e74 : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
    rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ two_ne_zero]; norm_num
  have e22 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 53 * 2 ^ (-1075 : ℤ) := by
    rw [show (-1022 : ℤ) = 53 + -1075 by norm_num, zpow_add₀ two_ne_zero]; norm_num
  rw [e22] at hQ1
  rw [e74] at h1 h2 ⊢
  have hnear : ∀ g, OnGrid g → |Model.roundAt fmt Q - Q| ≤ |g - Q| := fun g hg =>
    round_nearest hg Q
  have hfix : OnGrid Q → Model.roundAt fmt Q = Q := roundAt_of_onGrid
  have hgi : ∀ i : ℤ, |i| < 2 ^ 53 → OnGrid ((i : ℝ) * (2 * 2 ^ (-1075 : ℤ))) := fun i hi => by
    rw [← e74]; exact onGrid_of_int i (-1074) hi (by norm_num)
  generalize hq : Model.roundAt fmt Q = q at *
  generalize hg : Model.roundAt fmt v = g at *
  generalize (2 : ℝ) ^ (-1075 : ℤ) = t at *
  have hQj : Q = ((n1 + n2 : ℤ) : ℝ) * t := by rw [hm, h1, h2]; push_cast; ring
  have hqQ : Q < q := by linarith only [hm, hlt]
  have hj0 : 0 < n1 + n2 := by
    have : (0 : ℝ) * t < ((n1 + n2 : ℤ) : ℝ) * t := by rw [zero_mul, ← hQj]; exact hQ0
    exact_mod_cast lt_of_mul_lt_mul_right this ht0.le
  have hj1 : n1 + n2 < 2 ^ 53 := by
    have : ((n1 + n2 : ℤ) : ℝ) * t < 2 ^ 53 * t := by rw [← hQj]; exact hQ1
    exact_mod_cast lt_of_mul_lt_mul_right this ht0.le
  rcases Int.emod_two_eq_zero_or_one (n1 + n2) with hpar | hpar
  · -- even: `Q` is on the grid, `RN(Q) = Q`
    obtain ⟨i, hi⟩ : ∃ i, n1 + n2 = 2 * i := ⟨(n1 + n2) / 2, by omega⟩
    have := hfix (by
      have := hgi i (by rw [abs_lt]; constructor <;> omega)
      convert this using 1
      rw [hQj, hi]; push_cast; ring)
    linarith only [this, hqQ]
  · -- odd: `RN(Q)` is the neighbour above
    obtain ⟨i, hi⟩ : ∃ i, n1 + n2 = 2 * i + 1 := ⟨(n1 + n2) / 2, by omega⟩
    have hn := hnear _ (hgi (i + 1) (by rw [abs_lt]; constructor <;> omega))
    have e1 : ((i + 1 : ℤ) : ℝ) * (2 * t) - Q = t := by rw [hQj, hi]; push_cast; ring
    rw [e1, abs_of_pos ht0, abs_of_pos (by linarith only [hqQ])] at hn
    rw [h2, hQj, hi] at hn hqQ
    push_cast at hn hqQ
    have hA : ((2 * n2 : ℤ) : ℝ) * t ≤ ((2 * i + 2 : ℤ) : ℝ) * t := by
      push_cast; linarith only [hn]
    have hB : ((2 * i + 1 : ℤ) : ℝ) * t < ((2 * n2 : ℤ) : ℝ) * t := by
      push_cast; linarith only [hqQ]
    have hA' : 2 * n2 ≤ 2 * i + 2 := by exact_mod_cast le_of_mul_le_mul_right hA ht0
    have hB' : 2 * i + 1 < 2 * n2 := by exact_mod_cast lt_of_mul_lt_mul_right hB ht0.le
    have hn2 : n2 = i + 1 := by omega
    have hk : (((i + 1).toNat : ℕ) : ℝ) = ((i + 1 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
    refine ⟨(i + 1).toNat, by omega, by omega, ?_, ?_⟩
    · rw [h2, hk, hn2]
    · rw [hQj, hi, hk]; push_cast; ring

/-- **At the subnormal tie** `Q = (2k-1)·2^-1075`, `RN(arctan Q) = (k-1)·2^-1074`. -/
theorem tiny_tie {Q : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ 52)
    (hQ : Q = (2 * k - 1) * 2 ^ (-1075 : ℤ)) :
    Model.roundAt fmt (Real.arctan Q) = ((k - 1 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ) := by
  have ht0 := two_zpow_pos (-1075)
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2' : (k : ℝ) ≤ 2 ^ 52 := by exact_mod_cast hk2
  have hQt : Q ≤ 2 ^ 53 * 2 ^ (-1075 : ℤ) := by
    rw [hQ]; exact mul_le_mul_of_nonneg_right (by linarith only [hk2']) ht0.le
  have hQ0 : 0 < Q := by rw [hQ]; exact mul_pos (by linarith only [hk1']) ht0
  have hQ54 : Q ≤ 1 / 2 ^ 54 := by
    refine hQt.trans ?_
    rw [show (2 : ℝ) ^ (-1075 : ℤ) = 1 / 2 ^ 1075 by norm_num]; norm_num
  obtain ⟨h1, h2⟩ := atan_tiny109 hQ0 hQ54
  have e74 : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
    rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ two_ne_zero]; norm_num
  have hkc : ((k - 1 : ℕ) : ℝ) = (((k : ℤ) - 1 : ℤ) : ℝ) := by
    rw [Nat.cast_sub hk1, Nat.cast_one]; push_cast; ring
  have hgr : OnGrid ((((k : ℤ) - 1 : ℤ) : ℝ) * 2 ^ (-1074 : ℤ)) :=
    onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num)
  have hr := round_nearest hgr (Real.arctan Q)
  obtain ⟨n, hn⟩ := grid_int (onGrid_roundAt (Real.arctan Q))
  rw [hkc, hn]
  rw [hn] at hr
  rw [e74] at hr ⊢
  generalize Real.arctan Q = v at *
  generalize (2 : ℝ) ^ (-1075 : ℤ) = t at *
  have er : (((k : ℤ) - 1 : ℤ) : ℝ) * (2 * t) = Q - t := by rw [hQ]; push_cast; ring
  rw [er] at hr ⊢
  have hs : |Q - t - v| < t := by
    rw [abs_lt]; constructor
    · linarith only [h1]
    · linarith only [h2, hQt, ht0]
  have h3 := abs_lt.1 (lt_of_le_of_lt hr hs)
  have hA : ((n - ((k : ℤ) - 1) : ℤ) : ℝ) * (2 * t) < 1 * (2 * t) := by
    have : (((k : ℤ) - 1 : ℤ) : ℝ) * (2 * t) = Q - t := er
    push_cast at this ⊢; linarith only [h3.2, hs, this, abs_lt.1 hs]
  have hB : (-1 : ℝ) * (2 * t) < ((n - ((k : ℤ) - 1) : ℤ) : ℝ) * (2 * t) := by
    have : (((k : ℤ) - 1 : ℤ) : ℝ) * (2 * t) = Q - t := er
    push_cast at this ⊢; linarith only [h3.1, hs, this, abs_lt.1 hs]
  have hA' : n - ((k : ℤ) - 1) < 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right hA (by linarith only [ht0])
  have hB' : -1 < n - ((k : ℤ) - 1) := by
    exact_mod_cast lt_of_mul_lt_mul_right hB (by linarith only [ht0])
  have : n = (k : ℤ) - 1 := by omega
  rw [this, er]

/-- **The tiny branch**: `RN(arctan(a/b)) = RN(a/b)`, unless `a/b` is the subnormal midpoint
`(2k-1)·2^-1075` below `RN(a/b) = k·2^-1074`. -/
theorem tiny_cases {a b : ℝ} (ga : OnGrid a) (gb : OnGrid b) (ha : 0 < a) (hb : 0 < b)
    (h54 : a / b ≤ 1 / 2 ^ 54) :
    Model.roundAt fmt (Real.arctan (a / b)) = Model.roundAt fmt (a / b) ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ 52 ∧ Model.roundAt fmt (a / b) = k * 2 ^ (-1074 : ℤ) ∧
        a / b = (2 * k - 1) * 2 ^ (-1075 : ℤ) := by
  have hQ0 : 0 < a / b := div_pos ha hb
  obtain ⟨h1, h2⟩ := atan_tiny109 hQ0 h54
  rcases (Model.roundAt_mono fmt h1.le).eq_or_lt with h | h
  · exact Or.inl h
  · right
    have hm := mid_eq ga gb hb rfl hQ0 h2 h
    by_cases hn : a / b < 2 ^ (-1022 : ℤ)
    · exact tie_sub hQ0 hn h hm
    · exact (no_tie_normal ga gb hb rfl (not_lt.1 hn) h hm).elim

end Mathri.Atan2
