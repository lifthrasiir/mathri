/-
The axiom `Mathri.TMD.exp2f_cell`, input by input: what each region of
`Mathri.Exp2.F32.CR.Cert` says about the cell of the 25-bit grid that holds `2^x`.

* `CellGood v`: `2^v ± b(v)` lie in one cell (the claim of `Mathri.TMD.Exp2fCell` for an input that
  is not listed); `CellIn v n`: `2^v` lies in the cell `n` (the claim for a listed one).
* `cell_pos`, `cell_neg`: `v = ±2^-k·(1 + j·2^-23)`, `1 ≤ k ≤ 26`, outside the excepted lanes.
* `cell_frac`, `cell_sub`: `v = n + t`, `t ∈ (0, 1)`, with normal and subnormal results.
* `near_pos`, `near_neg`: a listed input, from its lane checked with no margin.
-/
module

public import Mathri.F32.CellReal
public import Mathri.Exp2.F32.CR.Cert

@[expose] public section

namespace Mathri.Exp2.F32.CR

open Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The claim of `Mathri.TMD.Exp2fCell` for an input `v` that is not listed. -/
def CellGood (v : ℝ) : Prop :=
  ∃ n : ℕ, g25 n < (2 : ℝ) ^ v - exp2fCellB v ∧ (2 : ℝ) ^ v + exp2fCellB v < g25 (n + 1)

/-- The claim of `Mathri.TMD.Exp2fCell` for an input `v` listed with the cell `n`. -/
def CellIn (v : ℝ) (n : ℕ) : Prop := g25 n < (2 : ℝ) ^ v ∧ (2 : ℝ) ^ v < g25 (n + 1)

/-! ## From a lane to a cell -/

/-- `N·2^K` and `(N+1)·2^K` around `[lo, hi]`, `lo < 2^(K+25)` and `2^(K+24) ≤ hi` unless
`K = -150`, are neighbours of the 25-bit grid. -/
private theorem cell_of_mult {K : ℤ} (hK : -150 ≤ K) {N : ℕ} {lo hi : ℝ}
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

/-- **A region decides an input** whose `2^v` is `2^n` times one of its lanes. -/
private theorem good_of_region {R : Region} (h : R.CellOK) (hK1 : R.C.K = 1) (hM : R.C.M = 49)
    {j : ℕ} (hj : j < R.nb * 2 ^ R.cLo.length)
    (hexc : (j / 2 ^ R.cLo.length, j % 2 ^ R.cLo.length) ∉ R.exc) {v : ℝ} {n : ℤ}
    (hv : (2 : ℝ) ^ v = 2 ^ n * (R.A * R.ρ ^ j)) {K : ℤ} (hKd : K = (R.C.s : ℤ) - R.C.P + n)
    (hK : -150 ≤ K) (h1 : K = -150 ∨ (2 : ℝ) ^ (K + 24) ≤ 2 ^ v) (h2 : (2 : ℝ) ^ v < 2 ^ (K + 25)) :
    CellGood v := by
  have eK : (2 : ℝ) ^ K = 2 ^ ((R.C.s : ℤ) - R.C.P) * 2 ^ n := by
    rw [hKd, zpow_add₀ (by norm_num)]
  obtain ⟨N, c1, c2⟩ := Region.cell h hj hexc (b := 1 / 2 ^ 49 * (R.A * R.ρ ^ j))
    (le_of_eq (by rw [hK1, hM]; norm_num))
  generalize R.A * R.ρ ^ j = Y at hv c1 c2
  generalize (2 : ℝ) ^ ((R.C.s : ℤ) - R.C.P) = S at c1 c2 eK
  have hn : (0 : ℝ) < 2 ^ n := zpow_pos (by norm_num) n
  have hb : exp2fCellB v = 2 ^ n * (1 / 2 ^ 49 * Y) := by unfold exp2fCellB; rw [hv]; ring
  have hB : 0 ≤ exp2fCellB v := by unfold exp2fCellB; positivity
  have m1 := mul_lt_mul_of_pos_left c1 hn
  have m2 := mul_lt_mul_of_pos_left c2 hn
  refine ⟨cellIdx K N, cell_of_mult hK ?_ ?_ ?_ ?_⟩
  · rw [eK, hb, hv]; calc _ = 2 ^ n * (N * S) := by ring
      _ < _ := m1
      _ = _ := by ring
  · rw [eK, hb, hv]; calc _ = 2 ^ n * (Y + 1 / 2 ^ 49 * Y) := by ring
      _ < _ := m2
      _ = _ := by ring
  · exact h1.imp id fun h1 => by linarith only [h1, hB]
  · linarith only [h2, hB]

/-- **A listed input**, from its lane checked with no margin. -/
private theorem near_of_region {R : Region} (h : R.CellOK) {j N : ℕ}
    (hh : R.cellHardOK j N = true) {v : ℝ} (hv : (2 : ℝ) ^ v = R.A * R.ρ ^ j) {K : ℤ}
    (hKd : K = (R.C.s : ℤ) - R.C.P) (hK : -150 ≤ K) (hN : 2 ^ 24 ≤ N) (hN' : N < 2 ^ 25) :
    CellIn v (cellIdx K N) := by
  obtain ⟨c1, c2⟩ := Region.cellHard h hh
  obtain ⟨g1, g2⟩ := g25_cellIdx hK hN' (Or.inr hN)
  rw [← hKd, ← hv] at c1 c2
  exact ⟨g1 ▸ c1, g2 ▸ c2⟩

/-! ## Powers of two -/

private theorem encBase_true : encBase true = 2 := by simp [encBase]

private theorem encBase_false : encBase false = 1 / 2 := by simp [encBase]

private theorem half_rpow (c : ℝ) : (1 / 2 : ℝ) ^ c = 2 ^ (-c) := by
  rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num)]

private theorem two_rpow_pow (a : ℝ) (j : ℕ) : ((2 : ℝ) ^ a) ^ j = 2 ^ (a * j) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-- `2^a ≤ 2^v` for `a ≤ v`, with `2^a` a power of an integer exponent. -/
private theorem zpow_le_rpow {a : ℤ} {v : ℝ} (h : (a : ℝ) ≤ v) : (2 : ℝ) ^ a ≤ 2 ^ v := by
  rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem rpow_lt_zpow {a : ℤ} {v : ℝ} (h : v < a) : (2 : ℝ) ^ v < 2 ^ a := by
  rw [← Real.rpow_intCast]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h

/-! ## The binades of `2^x` near 1 -/

private theorem pos_val {k j : ℕ} (hk1 : 1 ≤ k) (hj : j < 2 ^ 23) {v : ℝ}
    (hv : v = ((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k)) : 0 < v ∧ v < 1 := by
  have hD : (2 : ℝ) ^ 24 ≤ 2 ^ (23 + k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hn : ((2 ^ 23 + j : ℕ) : ℝ) < 2 ^ 24 := by exact_mod_cast (by omega : 2 ^ 23 + j < 2 ^ 24)
  rw [hv]
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith only [hD, hn]⟩

private theorem pos_two_rpow {k j : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 26) {v : ℝ}
    (hv : v = ((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k)) :
    (2 : ℝ) ^ v = (Cert.pos k).A * (Cert.pos k).ρ ^ j := by
  obtain ⟨-, -, hup, hs0, hsa, -⟩ := Cert.pos_spec k hk1 hk
  simp only [Region.A, Region.ρ, hsa, hup, hs0, encBase_true]
  rw [two_rpow_pow, ← Real.rpow_add (by norm_num), hv]
  congr 1; push_cast; rw [pow_add]; field_simp; ring

private theorem neg_two_rpow {k j : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 26) {v : ℝ}
    (hv : v = -(((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k))) :
    (2 : ℝ) ^ v = (Cert.neg k).A * (Cert.neg k).ρ ^ j := by
  obtain ⟨-, -, hup, hs0, hsa, -⟩ := Cert.neg_spec k hk1 hk
  simp only [Region.A, Region.ρ, hsa, hup, hs0, encBase_false, half_rpow]
  rw [two_rpow_pow, ← Real.rpow_add (by norm_num), hv]
  congr 1; push_cast; rw [pow_add]; field_simp; ring

/-- `x = 2^-k·(1 + j·2^-23)`, `1 ≤ k ≤ 26`, `2^x ∈ [1, 2)`, outside the excepted lanes. -/
theorem cell_pos {k j : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 26) (hj : j < 2 ^ 23)
    (hexc : (j / 2 ^ 16, j % 2 ^ 16) ∉ (Cert.pos k).exc) {v : ℝ}
    (hv : v = ((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k)) : CellGood v := by
  obtain ⟨hok, hC, -, -, -, hlen, hnb, -⟩ := Cert.pos_spec k hk1 hk
  obtain ⟨hv1, hv2⟩ := pos_val hk1 hj hv
  have hval : (2 : ℝ) ^ v = 2 ^ (0 : ℤ) * ((Cert.pos k).A * (Cert.pos k).ρ ^ j) := by
    rw [zpow_zero, one_mul]; exact pos_two_rpow hk1 hk hv
  exact good_of_region hok (by rw [hC]) (by rw [hC]) (by rw [hnb, hlen]; omega)
    (by rw [hlen]; exact hexc) hval (K := -24) (by rw [hC]; norm_num) (by norm_num)
    (Or.inr (zpow_le_rpow (by push_cast; linarith only [hv1])))
    (rpow_lt_zpow (by push_cast; linarith only [hv2]))

/-- `x = -2^-k·(1 + j·2^-23)`, `1 ≤ k ≤ 26`, `2^x ∈ [1/2, 1)`, outside the excepted lanes. -/
theorem cell_neg {k j : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 26) (hj : j < 2 ^ 23)
    (hexc : (j / 2 ^ 16, j % 2 ^ 16) ∉ (Cert.neg k).exc) {v : ℝ}
    (hv : v = -(((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k))) : CellGood v := by
  obtain ⟨hok, hC, -, -, -, hlen, hnb, -⟩ := Cert.neg_spec k hk1 hk
  obtain ⟨hv1, hv2⟩ := pos_val hk1 hj (v := -v) (by rw [hv, neg_neg])
  have hval : (2 : ℝ) ^ v = 2 ^ (0 : ℤ) * ((Cert.neg k).A * (Cert.neg k).ρ ^ j) := by
    rw [zpow_zero, one_mul]; exact neg_two_rpow hk1 hk hv
  exact good_of_region hok (by rw [hC]) (by rw [hC]) (by rw [hnb, hlen]; omega)
    (by rw [hlen]; exact hexc) hval (K := -25) (by rw [hC]; norm_num) (by norm_num)
    (Or.inr (zpow_le_rpow (by push_cast; linarith only [hv2])))
    (rpow_lt_zpow (by push_cast; linarith only [hv1]))

/-- A listed input among `x = 2^-k·(1 + j·2^-23)`, in the cell `N` of the scale `2^-24`. -/
theorem near_pos {k j N : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 26) {v : ℝ}
    (hv : v = ((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k)) (hh : (Cert.pos k).cellHardOK j N = true)
    (hN : 2 ^ 24 ≤ N) (hN' : N < 2 ^ 25) : CellIn v (cellIdx (-24) N) := by
  obtain ⟨hok, hC, -⟩ := Cert.pos_spec k hk1 hk
  exact near_of_region hok hh (pos_two_rpow hk1 hk hv) (by rw [hC]; norm_num) (by norm_num) hN hN'

/-- A listed input among `x = -2^-k·(1 + j·2^-23)`, in the cell `N` of the scale `2^-25`. -/
theorem near_neg {k j N : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 26) {v : ℝ}
    (hv : v = -(((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k))) (hh : (Cert.neg k).cellHardOK j N = true)
    (hN : 2 ^ 24 ≤ N) (hN' : N < 2 ^ 25) : CellIn v (cellIdx (-25) N) := by
  obtain ⟨hok, hC, -⟩ := Cert.neg_spec k hk1 hk
  exact near_of_region hok hh (neg_two_rpow hk1 hk hv) (by rw [hC]; norm_num) (by norm_num) hN hN'

/-! ## `x = n + t` -/

/-- `2^(n + j/2^q) = 2^n·ρ^j`, `ρ = 2^(1/2^q)`. -/
private theorem two_rpow_int_add (n : ℤ) (j q : ℕ) :
    (2 : ℝ) ^ ((n : ℝ) + j / 2 ^ q) = 2 ^ n * (2 ^ ((1 : ℝ) / 2 ^ q)) ^ j := by
  rw [Real.rpow_add (by norm_num), Real.rpow_intCast, two_rpow_pow]
  congr 2; ring

/-- `x = n + j·2^-23`, `-126 ≤ n`, `0 < j < 2^23`. -/
theorem cell_frac {n : ℤ} {j : ℕ} (hn1 : -126 ≤ n) (hj1 : 1 ≤ j) (hj : j < 2 ^ 23) {v : ℝ}
    (hv : v = n + (j : ℝ) / 2 ^ 23) : CellGood v := by
  obtain ⟨hok, hC, hup, hs0, hsa, hlen, hnb, hexc⟩ := Cert.frac_spec
  have hval : (2 : ℝ) ^ v = 2 ^ n * (Cert.Frac.region.A * Cert.Frac.region.ρ ^ j) := by
    simp only [Region.A, Region.ρ, hsa, hup, hs0, encBase_true, one_mul]
    rw [hv, two_rpow_int_add]
  have ht0 : 0 ≤ (j : ℝ) / 2 ^ 23 := by positivity
  have ht1 : (j : ℝ) / 2 ^ 23 < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hj
  apply good_of_region hok (by rw [hC]) (by rw [hC]) (by rw [hnb, hlen]; omega)
    (by rw [hlen, hexc]; simp only [List.mem_singleton, Prod.mk.injEq]; omega) hval
    (K := n - 24) (by rw [hC]; push_cast; ring) (by omega)
  · exact Or.inr (zpow_le_rpow (by rw [hv]; push_cast; linarith only [ht0]))
  · exact rpow_lt_zpow (by rw [hv]; push_cast; linarith only [ht1])

/-- `x = -m + j·2^-17`, `127 ≤ m ≤ 150`, `0 < j < 2^17`: results below `2^-126`. -/
theorem cell_sub {m j : ℕ} (hm1 : 127 ≤ m) (hm2 : m ≤ 150) (hj1 : 1 ≤ j) (hj : j < 2 ^ 17)
    {v : ℝ} (hv : v = -(m : ℤ) + (j : ℝ) / 2 ^ 17) : CellGood v := by
  obtain ⟨hok, hC, hup, hs0, hsa, hlen, hnb, hexc⟩ := Cert.sub_spec m hm1 hm2
  have hval : (2 : ℝ) ^ v = 2 ^ (-(m : ℤ)) *
      ((Cert.Sub.region m).A * (Cert.Sub.region m).ρ ^ j) := by
    simp only [Region.A, Region.ρ, hsa, hup, hs0, encBase_true, one_mul]
    rw [show v = ((-(m : ℤ) : ℤ) : ℝ) + (j : ℝ) / 2 ^ 17 by rw [hv]; push_cast; ring,
      two_rpow_int_add]
  have ht1 : (j : ℝ) / 2 ^ 17 < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hj
  apply good_of_region hok (by rw [hC]) (by rw [hC]) (by rw [hnb, hlen]; omega)
    (by rw [hlen, hexc]; simp only [List.mem_singleton, Prod.mk.injEq]; omega) hval
    (K := -150) (by rw [hC]; push_cast [Nat.cast_sub (by omega : 150 ≤ 96 + m)]; ring) le_rfl
    (Or.inl rfl)
  · refine rpow_lt_zpow ?_
    have : (m : ℝ) ≥ 127 := by exact_mod_cast hm1
    rw [hv]; push_cast; linarith only [ht1, this]

end Mathri.Exp2.F32.CR
