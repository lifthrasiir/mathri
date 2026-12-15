/-
Rounding from a band of `Mathri.LaneGeo.bandsOK`: a lane `2^q ≤ 2^P·|v|`, separated from every
multiple of `2^(q-25)`, decides its input (`band_round`): the multiples hold the midpoints of every
binade from `2^(q-P-1)` up, and the binade boundaries.
-/
module

public import Mathri.F32.SinBand
import Mathri.F32.ScaleReal
public import Mathri.F32.EFT

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.LaneGeo

/-- A real of the binade `2^k` within less than half an ulp of `N·ulp` rounds to it. -/
theorem round_near_eq {z : ℝ} {k N : ℤ} (hk : -125 ≤ k) (h1 : (2 : ℝ) ^ k ≤ z)
    (h2 : z < 2 ^ (k + 1)) (hnear : |z - (N : ℝ) * 2 ^ (k - 23)| < 2 ^ (k - 23) / 2) :
    Model.roundAt fmt z = (N : ℝ) * 2 ^ (k - 23) := by
  have hmul : ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ (k - 23) :=
    roundAt_mul_of_binade (by omega) (by rwa [show k - 23 + 23 = k by ring])
      (by
        have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (k - 23 + 25) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith)
  have hg : OnGrid ((N : ℝ) * 2 ^ (k - 23)) := by
    refine onGrid_of_int_le _ _ ?_ (by omega)
    have hz0 : (0 : ℝ) < z := lt_of_lt_of_le (two_zpow_pos' k) h1
    have hk1 : (2 : ℝ) ^ (k + 1) = 2 ^ 24 * 2 ^ (k - 23) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    have hq := two_zpow_pos' (k - 23)
    obtain ⟨a1, a2⟩ := abs_lt.1 hnear
    have u1 : (N : ℝ) * 2 ^ (k - 23) < (2 ^ 24 + 1) * 2 ^ (k - 23) := by linarith
    have u2 : (-1 : ℝ) * 2 ^ (k - 23) < (N : ℝ) * 2 ^ (k - 23) := by linarith
    have v1 : (N : ℝ) < 2 ^ 24 + 1 := lt_of_mul_lt_mul_right u1 hq.le
    have v2 : (-1 : ℝ) < N := lt_of_mul_lt_mul_right u2 hq.le
    have w1 : N < 2 ^ 24 + 1 := by exact_mod_cast v1
    have w2 : -1 < N := by exact_mod_cast v2
    rw [abs_le]; constructor <;> omega
  exact roundAt_eq_of_near hmul hg hnear

/-- A real strictly between two consecutive multiples of half an ulp of its binade `2^k` rounds to
the grid point of the cell. -/
private theorem round_cell_eq {z : ℝ} {k M : ℤ} (hk : -125 ≤ k) (h1 : (2 : ℝ) ^ k ≤ z)
    (h2 : z < 2 ^ (k + 1)) (c1 : M * 2 ^ (k - 24) < z) (c2 : z < (M + 1) * 2 ^ (k - 24)) :
    Model.roundAt fmt z = ((M + 1) / 2 : ℤ) * 2 ^ (k - 23) := by
  have hh : (2 : ℝ) ^ (k - 23) = 2 * 2 ^ (k - 24) := by
    rw [show k - 23 = (k - 24) + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  have hp := two_zpow_pos' (k - 24)
  refine round_near_eq hk h1 h2 ?_
  rw [hh, show (2 : ℝ) * 2 ^ (k - 24) / 2 = 2 ^ (k - 24) by ring]
  rcases Int.emod_two_eq_zero_or_one M with hm | hm
  · have e : (M + 1) / 2 = M / 2 := by omega
    have e2 : ((M / 2 : ℤ) : ℝ) * 2 = M := by
      have : M / 2 * 2 = M := by omega
      exact_mod_cast this
    rw [e, abs_lt]; constructor <;> nlinarith
  · have e2 : (((M + 1) / 2 : ℤ) : ℝ) * 2 = M + 1 := by
      have : (M + 1) / 2 * 2 = M + 1 := by omega
      exact_mod_cast this
    rw [abs_lt]; constructor <;> nlinarith

/-- The cell `(M·2^e, (M+1)·2^e)` refines a coarser one: `(M/c·2^(e+d), (M/c+1)·2^(e+d))`,
`c = 2^d`. -/
theorem cell_coarse {z : ℝ} {M e : ℤ} {d : ℕ} (c1 : M * 2 ^ e < z) (c2 : z < (M + 1) * 2 ^ e) :
    ((M / 2 ^ d : ℤ) : ℝ) * 2 ^ (e + d) < z ∧ z < ((M / 2 ^ d : ℤ) + 1 : ℤ) * 2 ^ (e + d) := by
  have hc : (0 : ℤ) < 2 ^ d := by positivity
  have hp := two_zpow_pos' e
  have e1 : (2 : ℝ) ^ (e + d) = 2 ^ d * 2 ^ e := by
    rw [zpow_add₀ (by norm_num), zpow_natCast]; ring
  have l1 : M / 2 ^ d * 2 ^ d ≤ M := Int.ediv_mul_le M hc.ne'
  have l2 : M < (M / 2 ^ d + 1) * 2 ^ d := by
    have := Int.lt_ediv_add_one_mul_self M hc; linarith
  have r1 : ((M / 2 ^ d : ℤ) : ℝ) * 2 ^ d ≤ M := by exact_mod_cast l1
  have r2 : (M : ℝ) + 1 ≤ ((M / 2 ^ d : ℤ) + 1 : ℤ) * 2 ^ d := by exact_mod_cast l2
  rw [e1]
  constructor
  · calc ((M / 2 ^ d : ℤ) : ℝ) * (2 ^ d * 2 ^ e) = (((M / 2 ^ d : ℤ) : ℝ) * 2 ^ d) * 2 ^ e := by ring
      _ ≤ M * 2 ^ e := by gcongr
      _ < z := c1
  · calc z < (M + 1) * 2 ^ e := c2
      _ ≤ ((((M / 2 ^ d : ℤ) + 1 : ℤ) : ℝ) * 2 ^ d) * 2 ^ e := by gcongr
      _ = _ := by ring

/-- A cell `(M·2^e, (M+1)·2^e)` around `w` in the binade `2^k`, `k ≥ e`, lies in that binade. -/
theorem cell_binade {w : ℝ} {M e k : ℤ} (hke : e ≤ k) (h1 : (2 : ℝ) ^ k ≤ w) (h2 : w < 2 ^ (k + 1))
    (c1 : (M : ℝ) * 2 ^ e < w) (c2 : w < ((M : ℝ) + 1) * 2 ^ e) :
    (2 : ℝ) ^ k ≤ (M : ℝ) * 2 ^ e ∧ ((M : ℝ) + 1) * 2 ^ e ≤ 2 ^ (k + 1) := by
  have hp := two_zpow_pos' e
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k = e + d := ⟨(k - e).toNat, by omega⟩
  have ek : (2 : ℝ) ^ k = ((2 ^ d : ℤ) : ℝ) * 2 ^ e := by
    rw [hd, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
  have ek1 : (2 : ℝ) ^ (k + 1) = ((2 * 2 ^ d : ℤ) : ℝ) * 2 ^ e := by
    rw [zpow_add_one₀ (by norm_num), ek]; push_cast; ring
  rw [ek] at h1 ⊢; rw [ek1] at h2 ⊢
  have a1 : ((2 ^ d : ℤ) : ℝ) < M + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 c2) hp.le
  have a2 : (M : ℝ) < ((2 * 2 ^ d : ℤ) : ℝ) := lt_of_mul_lt_mul_right (lt_trans c1 h2) hp.le
  have b1 : (2 ^ d : ℤ) ≤ M := by
    have : (2 ^ d : ℤ) < M + 1 := by exact_mod_cast a1
    omega
  have b2 : M + 1 ≤ 2 * 2 ^ d := by
    have : M < 2 * 2 ^ d := by exact_mod_cast a2
    omega
  have c1' : ((2 ^ d : ℤ) : ℝ) ≤ M := by exact_mod_cast b1
  have c2' : (M : ℝ) + 1 ≤ ((2 * 2 ^ d : ℤ) : ℝ) := by exact_mod_cast b2
  exact ⟨mul_le_mul_of_nonneg_right c1' hp.le, mul_le_mul_of_nonneg_right c2' hp.le⟩

/-- Both ends of `w ± b`, in one cell `(M·2^e, (M+1)·2^e)` with `w ≥ 2^(e+25)`, round alike. -/
private theorem round_pos {w b : ℝ} {M e : ℤ} (he : -150 ≤ e) (hw : (2 : ℝ) ^ (e + 25) ≤ w) (hb0 : 0 ≤ b)
    (c1 : M * 2 ^ e < w - b) (c2 : w + b < (M + 1) * 2 ^ e) :
    Model.roundAt fmt (w - b) = Model.roundAt fmt (w + b) := by
  have hw0 : 0 < w := lt_of_lt_of_le (two_zpow_pos' _) hw
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow hw0 (by norm_num : (1 : ℝ) < 2)
  have hke : e + 25 ≤ k := by
    by_contra hc
    have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (e + 25) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  obtain ⟨bk1, bk2⟩ := cell_binade (by omega : e ≤ k) hk1 hk2 (by linarith) (by linarith)
  -- the half-ulp cells of the binade
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k - 24 = e + d := ⟨(k - 24 - e).toNat, by omega⟩
  have go : ∀ z : ℝ, (M : ℝ) * 2 ^ e < z → z < ((M : ℝ) + 1) * 2 ^ e →
      Model.roundAt fmt z = ((M / 2 ^ d + 1) / 2 : ℤ) * 2 ^ (k - 23) := fun z z1 z2 => by
    obtain ⟨a1, a2⟩ := cell_coarse (d := d) z1 z2
    rw [← hd] at a1 a2
    refine round_cell_eq (by omega) (by linarith) (by linarith) a1 (by push_cast at a2 ⊢; linarith)
  rw [go _ c1 (by linarith), go _ (by linarith) c2]

/-- **A lane of a band is separated**: `2^P·(v + 16)` in `[lo, hi]`, the band's `BandOK`, and
`2^P·b` below the band's margin: `|v| ± b` lie in one cell `(N·2^e, (N+1)·2^e)`, `|v| ≥ 2^(e+25)`. -/
theorem band_sep {P K0 M H q q' lo hi : ℕ} (hK0 : K0 = 16 * 2 ^ P) (hP : P ≤ 140) (hq' : q' ≤ P + 4)
    (hok : BandOK M K0 H q q' lo hi) {v b : ℝ} (hlo : (lo : ℝ) ≤ 2 ^ P * (v + 16))
    (hhi : 2 ^ P * (v + 16) ≤ hi) (hb0 : 0 ≤ b) (hbm : 2 ^ P * b ≤ bandMg M H q') :
    ∃ e N : ℤ, -150 ≤ e ∧ (2 : ℝ) ^ (e + 25) ≤ |v| ∧ N * 2 ^ e < |v| - b ∧ |v| + b < (N + 1) * 2 ^ e := by
  obtain ⟨h26, hqq, hmg, hband, hsep⟩ := hok
  set s := q - 25 with hs
  set mg := bandMg M H q' with hmgd
  set N := (hi + mg + 2 ^ s) / 2 ^ s with hN
  have hs0 := Nat.two_pow_pos s
  have hs1 : 2 ^ (s - 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
  -- the cell of the grid `2^s` around `2^P·(v + 16)`
  have n1 : N * 2 ^ s ≤ lo + (2 ^ s - 1) - mg := by
    rw [← hsep]; exact Nat.div_mul_le_self _ _
  have n2 : hi + mg + 2 ^ s < (N + 1) * 2 ^ s := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add hs0
  have r1 : ((N : ℝ) - 1) * 2 ^ s < lo - mg := by
    have : N * 2 ^ s + 1 + mg ≤ lo + 2 ^ s := by omega
    have : (N : ℝ) * 2 ^ s + 1 + mg ≤ lo + 2 ^ s := by exact_mod_cast this
    linarith
  have r2 : (hi : ℝ) + mg < N * 2 ^ s := by
    have : (hi : ℝ) + mg + 2 ^ s < (N + 1) * 2 ^ s := by exact_mod_cast n2
    linarith
  -- in units `u = 2^(s-P)`: `v ± b` in the cell `(Z·u, (Z+1)·u)`
  have hsP : s ≤ P + 4 := by omega
  set e : ℤ := (s : ℤ) - P with he
  have hu : (2 : ℝ) ^ s / 2 ^ P = 2 ^ e := by
    rw [he, zpow_sub₀ (by norm_num)]; norm_cast
  have h16 : (16 : ℝ) = ((2 ^ (P + 4 - s) : ℕ) : ℝ) * 2 ^ e := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num),
      show ((P + 4 - s : ℕ) : ℤ) + e = 4 by omega]; norm_num
  set Z : ℤ := (N : ℤ) - 1 - (2 ^ (P + 4 - s) : ℕ) with hZ
  have hP0 : (0 : ℝ) < 2 ^ P := by positivity
  have hmgr : (mg : ℝ) ≥ 2 ^ P * b := hbm
  have cl : ∀ z, (z = v - b ∨ z = v + b) → Z * 2 ^ e < z ∧ z < (Z + 1) * 2 ^ e := by
    intro z hz
    have e1 : (Z : ℝ) * 2 ^ e = ((N : ℝ) - 1) * 2 ^ s / 2 ^ P - 16 := by
      rw [hZ, h16, mul_div_assoc, hu]; push_cast; ring
    have e2 : ((Z : ℝ) + 1) * 2 ^ e = (N : ℝ) * 2 ^ s / 2 ^ P - 16 := by
      rw [hZ, h16, mul_div_assoc, hu]; push_cast; ring
    rw [e1, e2]
    have a1 : ((N : ℝ) - 1) * 2 ^ s / 2 ^ P < v - b + 16 := by
      rw [div_lt_iff₀ hP0]; nlinarith
    have a2 : v + b + 16 < (N : ℝ) * 2 ^ s / 2 ^ P := by
      rw [lt_div_iff₀ hP0]; nlinarith
    rcases hz with rfl | rfl <;> constructor <;> linarith
  have he' : -150 ≤ e := by omega
  have hq25 : (2 : ℝ) ^ (e + 25) = 2 ^ q / 2 ^ P := by
    rw [he, show (s : ℤ) - P + 25 = q - P by omega, zpow_sub₀ (by norm_num)]; norm_cast
  rcases hband with ⟨b1, -⟩ | ⟨b1, -⟩
  · -- `v ≥ 2^(q-P)`
    have hv : (2 : ℝ) ^ (e + 25) ≤ v := by
      rw [hq25, div_le_iff₀ hP0]
      have : ((K0 + 2 ^ q : ℕ) : ℝ) ≤ lo := by exact_mod_cast b1
      rw [hK0] at this; push_cast at this; linarith
    have ha : |v| = v := abs_of_nonneg (le_trans (two_zpow_pos' _).le hv)
    rw [ha]
    exact ⟨e, Z, he', hv, (cl _ (Or.inl rfl)).1, (cl _ (Or.inr rfl)).2⟩
  · -- `v ≤ -2^(q-P)`
    have hq1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    have hK : 2 ^ q ≤ K0 := by
      rw [hK0]; calc 2 ^ q ≤ 2 ^ (P + 4) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 16 * 2 ^ P := by rw [pow_add]; ring
    have hv : (2 : ℝ) ^ (e + 25) ≤ -v := by
      rw [hq25, div_le_iff₀ hP0]
      have : hi + 2 ^ q ≤ K0 := by omega
      have : (hi : ℝ) + 2 ^ q ≤ K0 := by exact_mod_cast this
      rw [hK0] at this; push_cast at this; linarith
    have ha : |v| = -v := abs_of_nonpos (by linarith [two_zpow_pos' (e + 25)])
    rw [ha]
    refine ⟨e, -Z - 1, he', hv, ?_, ?_⟩
    · have := (cl _ (Or.inr rfl)).2; push_cast; linarith
    · have := (cl _ (Or.inl rfl)).1; push_cast; linarith

/-- **A lane of a band decides its input**: `2^P·(v + 16)` in `[lo, hi]`, the band's `BandOK`, and
`2^P·b` below the band's margin: `v ± b` round alike. -/
theorem band_round {P K0 M H q q' lo hi : ℕ} (hK0 : K0 = 16 * 2 ^ P) (hP : P ≤ 140) (hq' : q' ≤ P + 4)
    (hok : BandOK M K0 H q q' lo hi) {v b : ℝ} (hlo : (lo : ℝ) ≤ 2 ^ P * (v + 16))
    (hhi : 2 ^ P * (v + 16) ≤ hi) (hb0 : 0 ≤ b) (hbm : 2 ^ P * b ≤ bandMg M H q') :
    Model.roundAt fmt (v - b) = Model.roundAt fmt (v + b) := by
  obtain ⟨e, N, he, hv, c1, c2⟩ := band_sep hK0 hP hq' hok hlo hhi hb0 hbm
  rcases le_or_gt 0 v with h0 | h0
  · rw [abs_of_nonneg h0] at hv c1 c2
    exact round_pos he hv hb0 c1 c2
  · rw [abs_of_neg h0] at hv c1 c2
    have r := round_pos he hv hb0 c1 c2
    rw [show v - b = -(-v + b) by ring, show v + b = -(-v - b) by ring, Model.roundAt_neg_nearest,
      Model.roundAt_neg_nearest, r]

set_option maxRecDepth 10000 in
/-- A positive `F` just around `2^23·2^(E-150)` rounds to it. -/
theorem hard_pow {P E : ℕ} (hE : 3 ≤ E) (hPE : 152 ≤ P + E) {F : ℝ} {lo hi : ℤ}
    (hlo : (lo : ℝ) ≤ 2 ^ P * F) (hhi : 2 ^ P * F ≤ hi)
    (c1 : (2 ^ 25 - 1) * ((2 ^ (P + E - 151) : ℕ) : ℤ) < 2 * lo)
    (c2 : hi < (2 ^ 24 + 1) * ((2 ^ (P + E - 151) : ℕ) : ℤ)) :
    Model.roundAt fmt F = ((2 ^ 23 : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 150) := by
  set g : ℤ := (E : ℤ) - 150 with hg
  have hP0 : (0 : ℝ) < 2 ^ P := by positivity
  have hu : (((2 ^ (P + E - 151) : ℕ) : ℤ) : ℝ) = 2 ^ P * (2 ^ g / 2) := by
    push_cast
    rw [← zpow_natCast, ← zpow_natCast (2 : ℝ) P, show g = ((P + E - 151 : ℕ) : ℤ) - P + 1 by omega,
      zpow_add_one₀ (by norm_num), zpow_sub₀ (by norm_num)]
    field_simp
  have r1 : (((2 ^ 25 - 1 : ℤ) : ℝ)) * (2 ^ P * (2 ^ g / 2)) < 2 * (2 ^ P * F) := by
    rw [← hu]
    have : ((2 ^ 25 - 1 : ℤ) : ℝ) * (((2 ^ (P + E - 151) : ℕ) : ℤ) : ℝ) < 2 * (lo : ℝ) := by
      exact_mod_cast c1
    linarith
  have r2 : 2 ^ P * F < (((2 ^ 24 + 1 : ℤ) : ℝ)) * (2 ^ P * (2 ^ g / 2)) := by
    rw [← hu]; exact lt_of_le_of_lt hhi (by exact_mod_cast c2)
  have hgp := two_zpow_pos' g
  have s1 : ((2 ^ 25 - 1 : ℤ) : ℝ) * (2 ^ g / 2) < 2 * F := by
    have : 2 ^ P * (((2 ^ 25 - 1 : ℤ) : ℝ) * (2 ^ g / 2)) < 2 ^ P * (2 * F) := by linarith
    exact lt_of_mul_lt_mul_left this hP0.le
  have s2 : F < ((2 ^ 24 + 1 : ℤ) : ℝ) * (2 ^ g / 2) := by
    have : 2 ^ P * F < 2 ^ P * (((2 ^ 24 + 1 : ℤ) : ℝ) * (2 ^ g / 2)) := by linarith
    exact lt_of_mul_lt_mul_left this hP0.le
  have e25 : ((2 ^ 25 - 1 : ℤ) : ℝ) = 2 ^ 25 - 1 := by push_cast; ring
  have e24 : ((2 ^ 24 + 1 : ℤ) : ℝ) = 2 ^ 24 + 1 := by push_cast; ring
  rw [e25] at s1; rw [e24] at s2
  have ek : (2 : ℝ) ^ ((E : ℤ) - 127) = 2 ^ 23 * 2 ^ g := by
    rw [show (E : ℤ) - 127 = ((23 : ℕ) : ℤ) + g by push_cast; omega, zpow_add₀ two_ne_zero,
      zpow_natCast]
  have eg1 : (2 : ℝ) ^ g = 2 * 2 ^ (g - 1) := by
    rw [show g = (g - 1) + 1 by ring, zpow_add_one₀ (by norm_num)]; ring_nf
  have e23 : ((2 ^ 23 : ℕ) : ℝ) = 2 ^ 23 := by norm_num
  rw [e23]
  by_cases hF : (2 : ℝ) ^ 23 * 2 ^ g ≤ F
  · have ek1 : (2 : ℝ) ^ ((E : ℤ) - 127 + 1) = 2 ^ 24 * 2 ^ g := by
      rw [show (E : ℤ) - 127 + 1 = ((24 : ℕ) : ℤ) + g by push_cast; omega, zpow_add₀ two_ne_zero,
        zpow_natCast]
    have h := round_near_eq (z := F) (k := (E : ℤ) - 127) (N := 2 ^ 23) (by omega)
      (by rw [ek]; exact hF) (by rw [ek1]; nlinarith)
      (by rw [show (E : ℤ) - 127 - 23 = g by omega, abs_lt]; push_cast; constructor <;> nlinarith)
    rw [h, show (E : ℤ) - 127 - 23 = g by omega]; push_cast; ring
  · rw [not_le] at hF
    have ek0 : (2 : ℝ) ^ ((E : ℤ) - 128) = 2 ^ 23 * 2 ^ (g - 1) := by
      rw [show (E : ℤ) - 128 = ((23 : ℕ) : ℤ) + (g - 1) by push_cast; omega, zpow_add₀ two_ne_zero,
        zpow_natCast]
    have h := round_near_eq (z := F) (k := (E : ℤ) - 128) (N := 2 ^ 24) (by omega)
      (by rw [ek0]; nlinarith)
      (by rw [show (E : ℤ) - 128 + 1 = (E : ℤ) - 127 by ring, ek]; exact hF)
      (by
        rw [show (E : ℤ) - 128 - 23 = g - 1 by omega, abs_lt]; push_cast
        constructor <;> nlinarith)
    rw [h, show (E : ℤ) - 128 - 23 = g - 1 by omega, eg1]; push_cast; ring

/-- **The top of a binade**: `2^P·F` in `[lo, hi]` just around `2^(q+1)` (`sepTop`), and `2^P·b`
within the margin: `F ± b` round to `2^(q+1-P)`. -/
private theorem top_round {P M H q lo hi : ℕ} (hP : P ≤ 140) (h26 : 26 ≤ q)
    (h : sepTop q lo hi (hiMg M H hi) = true) {F b : ℝ}
    (hlo : (lo : ℝ) ≤ 2 ^ P * F) (hhi : 2 ^ P * F ≤ hi) (hb0 : 0 ≤ b)
    (hbm : 2 ^ P * b ≤ hiMg M H hi) :
    Model.roundAt fmt (F - b) = Model.roundAt fmt (F + b) := by
  unfold sepTop at h
  simp only [Bool.and_eq_true, Nat.blt_eq, FloatLib.Numerics.Packed.pow2_eq] at h
  obtain ⟨c1, c2⟩ := h
  set mg := hiMg M H hi
  clear_value mg
  have hE : P + (q + 128 - P) - 151 = q - 23 := by omega
  have go : ∀ z, (z = F - b ∨ z = F + b) →
      Model.roundAt fmt z = ((2 ^ 23 : ℕ) : ℝ) * 2 ^ (((q + 128 - P : ℕ) : ℤ) - 150) := by
    intro z hz
    have hP0 : (0 : ℝ) < 2 ^ P := by positivity
    have hPb : 0 ≤ 2 ^ P * b := mul_nonneg hP0.le hb0
    have z1 : ((lo : ℤ) - mg : ℤ) ≤ 2 ^ P * z := by
      push_cast
      rcases hz with rfl | rfl <;> first | rw [mul_sub] | rw [mul_add]
      all_goals linarith only [hlo, hbm, hPb]
    have z2 : 2 ^ P * z ≤ ((hi + mg : ℕ) : ℤ) := by
      push_cast
      rcases hz with rfl | rfl <;> first | rw [mul_sub] | rw [mul_add]
      all_goals linarith only [hhi, hbm, hPb]
    refine hard_pow (by omega) (by omega) z1 z2 ?_ ?_
    · rw [hE]; clear z1 z2 hz hlo hhi hbm
      generalize (2 ^ (q - 23) : ℕ) = u at c1 ⊢; push_cast; omega
    · rw [hE]; clear z1 z2 hz hlo hhi hbm
      generalize (2 ^ (q - 23) : ℕ) = u at c2 ⊢; push_cast; omega
  rw [go _ (Or.inl rfl), go _ (Or.inr rfl)]

/-- **A lane checked alone**: `2^P·F` in `[lo, hi]` of the binade `2^q`, away from its midpoints
(`sepOne`), and `2^P·b` within the margin: `F ± b` round alike. -/
theorem sep_round {P M H q lo hi : ℕ} (hP : P ≤ 140) (h : sepOne M H q lo hi = true) {F b : ℝ}
    (hlo : (lo : ℝ) ≤ 2 ^ P * F) (hhi : 2 ^ P * F ≤ hi) (hb0 : 0 ≤ b)
    (hbm : 2 ^ P * b ≤ hiMg M H hi) :
    Model.roundAt fmt (F - b) = Model.roundAt fmt (F + b) := by
  unfold sepOne at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h26, h1⟩, ⟨h2, hmg, hsep⟩ | htop⟩ := h
  swap
  · exact top_round hP h26 htop hlo hhi hb0 hbm
  simp only [FloatLib.Numerics.Packed.pow2_eq] at h1 h2
  set s := q - 23 with hs
  set mg := hiMg M H hi
  set N := (hi + mg + 2 ^ (s - 1)) / 2 ^ s with hN
  have hs0 := Nat.two_pow_pos s
  have hss : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have n1 : N * 2 ^ s ≤ lo + (2 ^ (s - 1) - 1) - mg := by
    rw [← hsep]; exact Nat.div_mul_le_self _ _
  have n2 : hi + mg + 2 ^ (s - 1) < (N + 1) * 2 ^ s := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add hs0
  have hh1 := Nat.one_le_two_pow (n := s - 1)
  have r1 : (N : ℝ) * 2 ^ s - 2 ^ (s - 1) < lo - mg := by
    have : N * 2 ^ s + 1 + mg ≤ lo + 2 ^ (s - 1) := by omega
    have : (N : ℝ) * 2 ^ s + 1 + mg ≤ lo + 2 ^ (s - 1) := by exact_mod_cast this
    linarith
  have r2 : (hi : ℝ) + mg < N * 2 ^ s + 2 ^ (s - 1) := by
    have : (hi : ℝ) + mg + 2 ^ (s - 1) < (N + 1) * 2 ^ s := by exact_mod_cast n2
    have e : ((2 : ℕ) : ℝ) ^ s = 2 * 2 ^ (s - 1) := by exact_mod_cast hss
    push_cast at e; linarith
  have b1 : ((2 ^ q + mg : ℕ) : ℝ) ≤ lo := by exact_mod_cast h1
  have b2 : ((hi + mg : ℕ) : ℝ) < ((2 ^ (q + 1) : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at b1 b2
  have hP0 : (0 : ℝ) < 2 ^ P := by positivity
  have es : ((2 : ℕ) : ℝ) ^ s = 2 * 2 ^ (s - 1) := by exact_mod_cast hss
  push_cast at es
  -- both ends, in the binade `2^(q-P)`
  have go : ∀ z, (z = F - b ∨ z = F + b) →
      Model.roundAt fmt z = ((N : ℤ) : ℝ) * 2 ^ ((q : ℤ) - P - 23) := by
    intro z hz
    have z1 : (lo : ℝ) - mg ≤ 2 ^ P * z := by rcases hz with rfl | rfl <;> nlinarith
    have z2 : 2 ^ P * z ≤ (hi : ℝ) + mg := by rcases hz with rfl | rfl <;> nlinarith
    have eq : (2 : ℝ) ^ ((q : ℤ) - P) = 2 ^ q / 2 ^ P := by
      rw [zpow_sub₀ (by norm_num)]; norm_cast
    have eq1 : (2 : ℝ) ^ ((q : ℤ) - P + 1) = 2 ^ (q + 1) / 2 ^ P := by
      rw [show (q : ℤ) - P + 1 = ((q + 1 : ℕ) : ℤ) - P by push_cast; ring, zpow_sub₀ (by norm_num)]
      norm_cast
    have equ : (2 : ℝ) ^ ((q : ℤ) - P - 23) = 2 ^ s / 2 ^ P := by
      rw [show (q : ℤ) - P - 23 = (s : ℤ) - P by omega, zpow_sub₀ (by norm_num)]; norm_cast
    refine round_near_eq (by omega) ?_ ?_ ?_
    · rw [eq, div_le_iff₀ hP0]; linarith
    · rw [eq1, lt_div_iff₀ hP0]; linarith
    · have k : |(2 : ℝ) ^ P * z - N * 2 ^ s| < 2 ^ (s - 1) := abs_lt.2 ⟨by linarith, by linarith⟩
      have e : z - ((N : ℤ) : ℝ) * (2 ^ s / 2 ^ P) = (2 ^ P * z - N * 2 ^ s) / 2 ^ P := by
        push_cast; field_simp
      rw [equ, e, abs_div, abs_of_pos hP0,
        show (2 : ℝ) ^ s / 2 ^ P / 2 = 2 ^ (s - 1) / 2 ^ P by rw [es]; ring]
      exact div_lt_div_of_pos_right k hP0
  rw [go _ (Or.inl rfl), go _ (Or.inr rfl)]

end Mathri.F32
