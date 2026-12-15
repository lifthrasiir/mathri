/-
The lanes of the binary32 `acos` cells: every input with `2^-12 ≤ arccos x ≤ π - 2^-12`, away from
`π/2`, whose word is not checked directly, has `arccos x ± 2^-49·arccos x` in one cell
(`cell_lanes_acos`): else a point `μ` of the 25-bit grid lies within `b` of `F`
(`pt_of_not_cell`), in one of the regions of `Mathri.Atan.F32.CR.CellPoly.CertAcos`
(`Mathri.Atan.F32.CR.CellPoly.acos_region`).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.TMDNearAcos
public import Mathri.Atan.F32.CR.CellPoly.CertAcos
import Mathri.F32.CellReal
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan.F32.CR.CellPoly

open _root_.Real Mathri.F32 Mathri.LaneGeo FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

private theorem muR_mono {k J J' : ℕ} (h : J ≤ J') : muR k J ≤ muR k J' := by
  unfold muR; gcongr

/-- The points next to `π/2`: `μ_Jtop` below it (above `π/2 - 2^-25 + 2^-40`), `μ_(Jtop+1)` above
it, and `μ_(Jtop+3)` below `π/2 + 2^-22 - 2^-40`. -/
private theorem muR_top : π / 2 - 1 / 2 ^ 25 + 1 / 2 ^ 40 < muR 12 9576373 ∧ muR 12 9576373 < π / 2 ∧
    π / 2 < muR 12 9576374 ∧ muR 12 9576376 < π / 2 + 1 / 2 ^ 22 - 1 / 2 ^ 40 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  unfold muR; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h1, h2]

private theorem lt_top {i : ℕ} (h : muR 12 i ≤ π / 2 - 1 / 2 ^ 25 + 1 / 2 ^ 40) : i < 9576373 := by
  by_contra hc
  have := muR_mono (k := 12) (not_lt.1 hc)
  linarith only [this, h, muR_top.1]

private theorem top_lt {i : ℕ} (h : π / 2 + 1 / 2 ^ 22 - 1 / 2 ^ 40 < muR 12 i) : 9576376 < i := by
  by_contra hc
  have := muR_mono (k := 12) (not_lt.1 hc)
  linarith only [this, h, muR_top.2.2.2]

/-- `μ_i < 3.14135` in the binade `[2, 4)` gives `i < topJ`. -/
private theorem lt_TOP {i : ℕ} (h : muR 13 i < 314135 / 100000) : i < topJ := by
  unfold muR at h
  have : ((2 ^ 24 + i : ℕ) : ℝ) * 100000 < 314135 * 2 ^ 23 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)] at h; norm_num at h ⊢; linarith only [h]
  have : (2 ^ 24 + i) * 100000 < 314135 * 2 ^ 23 := by exact_mod_cast this
  unfold topJ; omega

private theorem muR_lt (k i : ℕ) (hi : i < 2 ^ 24) : muR k i < 2 ^ k / 2 ^ 11 := by
  unfold muR
  have : ((2 ^ 24 + i : ℕ) : ℝ) < 2 ^ 25 := by exact_mod_cast (by omega : 2 ^ 24 + i < 2 ^ 25)
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  nlinarith only [this, h2]

/-- **No cell holds `V ± b`**: a point `q·2^(k-48)`, `2^24 ≤ q ≤ 2^25`, of the 25-bit grid lies
within `b` of `V`, in the binade `[2^(k-24), 2^(k-23))`. -/
private theorem pt_of_not_cell {k : ℕ} {V b : ℝ} (h1 : 2 ^ 24 * (2 ^ k / 2 ^ 48) ≤ V)
    (h2 : V < 2 ^ 25 * (2 ^ k / 2 ^ 48))
    (hno : ¬ ∃ n : ℕ, g25 n < V - b ∧ V + b < g25 (n + 1)) :
    ∃ q : ℕ, 2 ^ 24 ≤ q ∧ q ≤ 2 ^ 25 ∧ |V - q * (2 ^ k / 2 ^ 48)| ≤ b := by
  set u : ℝ := 2 ^ k / 2 ^ 48 with hu
  have hu0 : 0 < u := by positivity
  have hV0 : 0 ≤ V / u := div_nonneg (le_trans (by positivity) h1) hu0.le
  set N := ⌊V / u⌋₊
  have hNu1 : N * u ≤ V := (le_div_iff₀ hu0).1 (Nat.floor_le hV0)
  have hNu2 : V < (N + 1) * u := (div_lt_iff₀ hu0).1 (Nat.lt_floor_add_one _)
  have hNlo : 2 ^ 24 ≤ N := by
    have : (2 : ℝ) ^ 24 < N + 1 := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_right hc hu0.le
      linarith only [this, h1, hNu2]
    have : 2 ^ 24 < N + 1 := by exact_mod_cast this
    omega
  have hNhi : N < 2 ^ 25 := by
    have : (N : ℝ) < 2 ^ 25 := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_right hc hu0.le
      linarith only [this, h2, hNu1]
    exact_mod_cast this
  have hz : (2 : ℝ) ^ ((k : ℤ) - 48) = u := by
    rw [hu, zpow_sub₀ (by norm_num), zpow_natCast, show (48 : ℤ) = ((48 : ℕ) : ℤ) from rfl, zpow_natCast]
  obtain ⟨g1, g2⟩ := g25_cellIdx (K := (k : ℤ) - 48) (N := N) (by omega) hNhi (Or.inr hNlo)
  rw [hz] at g1 g2
  by_cases hA : N * u < V - b
  · by_cases hB : V + b < (N + 1) * u
    · exact absurd ⟨cellIdx ((k : ℤ) - 48) N, by rw [g1]; exact hA, by rw [g2]; exact hB⟩ hno
    · refine ⟨N + 1, by omega, by omega, ?_⟩
      push Not at hB
      rw [abs_le]; push_cast; constructor <;> linarith only [hB, hNu2]
  · push Not at hA
    refine ⟨N, hNlo, by omega, ?_⟩
    rw [abs_le]; constructor <;> linarith only [hA, hNu1]

/-- A point `q·2^(k-36)`, `2^24 ≤ q ≤ 2^25`, `k ≤ 13`, below `4` is a point `μ_J` of a region
`k' ≤ 13`, `J < 2^24`. -/
private theorem point_lane {k q : ℕ} (hk : k ≤ 13) (hq1 : 2 ^ 24 ≤ q) (hq2 : q ≤ 2 ^ 25)
    (hμ : (q : ℝ) * (2 ^ k / 2 ^ 36) < 4) :
    ∃ k' J : ℕ, k' ≤ 13 ∧ J < 2 ^ 24 ∧ (q : ℝ) * (2 ^ k / 2 ^ 36) = muR k' J := by
  unfold muR
  rcases Nat.lt_or_ge q (2 ^ 25) with h | h
  · exact ⟨k, q - 2 ^ 24, hk, by omega, by rw [show 2 ^ 24 + (q - 2 ^ 24) = q by omega]; ring⟩
  · have hq : q = 2 ^ 25 := by omega
    subst hq
    have hk' : k < 13 := by
      by_contra hc
      have : k = 13 := by omega
      subst this
      norm_num at hμ
    refine ⟨k + 1, 0, by omega, by norm_num, ?_⟩
    push_cast; rw [pow_succ]; ring

set_option maxHeartbeats 400000 in
/-- **Every input with `2^-12 ≤ arccos x ≤ π - 2^-12`, away from `π/2`, whose word is not checked
directly**: `arccos x ± 2^-49·arccos x` lies in one cell. -/
theorem cell_lanes_acos {neg : Bool} {y : ℝ} (hg : OnGrid y) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hF1 : 1 / 2 ^ 12 ≤ arccos ((if neg then -1 else 1) * y))
    (hF2 : arccos ((if neg then -1 else 1) * y) ≤ π - 1 / 2 ^ 12)
    (hpos : neg = false → arccos y ≤ π / 2 - 1 / 2 ^ 25)
    (hneg : neg = true → π / 2 + 1 / 2 ^ 22 ≤ arccos (-y))
    (hnl : ∀ N E dd : ℕ, y = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) → N < 2 ^ 24 →
      (E + dd < 25 ∨ 2 ^ 23 ≤ N) → CertAcos.listed neg (nearWord E dd N) = false) :
    ∃ n : ℕ, g25 n < arccos ((if neg then -1 else 1) * y) -
        1 / 2 ^ 49 * arccos ((if neg then -1 else 1) * y) ∧
      arccos ((if neg then -1 else 1) * y) + 1 / 2 ^ 49 * arccos ((if neg then -1 else 1) * y) <
        g25 (n + 1) := by
  set x := (if neg then -1 else 1) * y with hxdef
  set F := arccos x with hFdef
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF1
  have hpi := pi_lt_d4
  have hpi' := pi_gt_d4
  set b := 1 / 2 ^ 49 * F with hb
  have hb0 : 0 ≤ b := by positivity
  by_contra hno
  set KB := Int.log 2 F
  have hK1 : (2 : ℝ) ^ KB ≤ F := Int.zpow_log_le_self (by norm_num) hF0
  have hK2 : F < (2 : ℝ) ^ (KB + 1) := Int.lt_zpow_succ_log_self (by norm_num) F
  have hKlo : -12 ≤ KB := by
    by_contra h
    have : (2 : ℝ) ^ (KB + 1) ≤ 2 ^ (-12 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hK2, hF1]
  have hKhi : KB ≤ 1 := by
    by_contra h
    have : (2 : ℝ) ^ (2 : ℤ) ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hK1, hF2, hpi]
  obtain ⟨k0, hk0⟩ : ∃ k : ℕ, KB = k - 12 := ⟨(KB + 12).toNat, by omega⟩
  have hz1 : (2 : ℝ) ^ KB = 2 ^ 24 * (2 ^ (k0 + 12) / 2 ^ 48) := by
    rw [hk0, zpow_sub₀ (by norm_num), zpow_natCast, pow_add]; field_simp
  have hz2 : (2 : ℝ) ^ (KB + 1) = 2 ^ 25 * (2 ^ (k0 + 12) / 2 ^ 48) := by
    rw [zpow_add_one₀ (by norm_num), hz1]; ring
  rw [hz1] at hK1; rw [hz2] at hK2
  obtain ⟨q, hq1, hq2, hμq⟩ := pt_of_not_cell hK1 hK2 hno
  have hu : (2 : ℝ) ^ (k0 + 12) / 2 ^ 48 = 2 ^ k0 / 2 ^ 36 := by rw [pow_add]; field_simp
  rw [hu] at hμq
  have hbs : b < 1 / 2 ^ 40 := by rw [hb]; linarith only [hF2, hpi]
  obtain ⟨k, i, hk13, hi, hμe⟩ := point_lane (k := k0) (by omega) hq1 hq2
    (by linarith only [(abs_le.1 hμq).1, hF2, hbs, hpi])
  rw [hμe] at hμq
  have hd : |F - muR k i| ≤ 1 / 2 ^ 49 * F := hμq
  have hμF := abs_le.1 hd
  have hxy : (if neg then -1 else 1) * cos F = y := by
    rw [hFdef, cos_arccos (by cases neg <;> simp [hxdef] <;> linarith only [hy0, hy1])
      (by cases neg <;> simp [hxdef] <;> linarith only [hy0, hy1])]
    cases neg <;> simp [hxdef]
  cases neg
  · -- `x > 0`: `μ < π/2`
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hxdef
    have hFp : F ≤ π / 2 - 1 / 2 ^ 25 := by rw [hFdef, hxdef]; exact hpos rfl
    have hμp : muR k i ≤ π / 2 - 1 / 2 ^ 25 + 1 / 2 ^ 40 := by
      linarith only [hμF.1, hFp, hbs, hb]
    have hk12' : k ≤ 12 := by
      by_contra h
      have : (2 : ℝ) ≤ muR k i := by
        unfold muR
        have e : (2 : ℝ) ^ k = 2 ^ 13 * 2 ^ (k - 13) := by rw [← pow_add]; congr 1; omega
        have : (1 : ℝ) ≤ 2 ^ (k - 13) := one_le_pow₀ (by norm_num)
        have : ((2 ^ 24 : ℕ) : ℝ) ≤ ((2 ^ 24 + i : ℕ) : ℝ) := by exact_mod_cast (by omega)
        rw [e, le_div_iff₀ (by norm_num)]; push_cast at this ⊢; nlinarith only [this, ‹(1 : ℝ) ≤ _›]
      linarith only [this, hμp, hpi]
    rcases Nat.lt_or_ge k 12 with hk12 | hk12
    · obtain ⟨h, hnb, hlen⟩ := CertAcos.pos_low k hk12
      have hφ : 0 ≤ phi0 false k (2 ^ 24 - 1) := by
        unfold phi0; simp only [Bool.false_eq_true, ↓reduceIte]
        have := muR_lt k (2 ^ 24 - 1) (by norm_num)
        have : (2 : ℝ) ^ k / 2 ^ 11 ≤ 1 := by
          rw [div_le_one (by norm_num)]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        linarith only [this, hpi', ‹muR k (2 ^ 24 - 1) < _›]
      have hJ : laneJ false (2 ^ 24 - 1) (2 ^ 24 - 1 - i) = i := by unfold laneJ; simp; omega
      have hlφ := lane_phi false k (2 ^ 24 - 1) (2 ^ 24 - 1 - i) (fun _ => by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, hJ] at hlφ
      exact acos_region h hφ (l := 2 ^ 24 - 1 - i) (by rw [hnb, hlen]; omega) (fun _ => by omega)
        (by rw [hJ]; omega) (by rw [hlφ]; linarith only [show 0 ≤ muR k i by unfold muR; positivity])
        (by simp) (by rw [hJ]; exact hd) hxy.symm hg hy0 hnl
    · have hk' : k = 12 := by omega
      subst hk'
      have hit := lt_top hμp
      set J' := 9576373 - i with hJ'
      have hJ0 : 0 < J' := by omega
      set m := Nat.log 2 J'
      have hm1 : 2 ^ m ≤ J' := Nat.pow_log_le_self 2 hJ0.ne'
      have hm2 : J' < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) J'
      have hm23 : m ≤ 23 := by
        by_contra hc
        have : 2 ^ 24 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      obtain ⟨h, hcov⟩ := CertAcos.pos_band m hm23
      have hφ : 0 ≤ phi0 false 12 (9576373 - 2 ^ m) := by
        unfold phi0; simp only [Bool.false_eq_true, ↓reduceIte]
        have := muR_mono (k := 12) (show 9576373 - 2 ^ m ≤ 9576373 by omega)
        linarith only [this, muR_top.2.1]
      have hJ : laneJ false (9576373 - 2 ^ m) (J' - 2 ^ m) = i := by unfold laneJ; simp; omega
      have hlφ := lane_phi false 12 (9576373 - 2 ^ m) (J' - 2 ^ m) (fun _ => by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, hJ] at hlφ
      exact acos_region h hφ (l := J' - 2 ^ m)
        (lt_of_lt_of_le (by rw [lt_min_iff]; constructor <;> omega) hcov) (fun _ => by omega)
        (by rw [hJ]; omega) (by rw [hlφ]; linarith only [show 0 ≤ muR 12 i by unfold muR; positivity])
        (by simp) (by rw [hJ]; exact hd) hxy.symm hg hy0 hnl
  · -- `x < 0`: `μ > π/2 + 2^-22 - 2^-40`
    simp only [↓reduceIte, neg_mul, one_mul] at hxdef
    have hFn : π / 2 + 1 / 2 ^ 22 ≤ F := by rw [hFdef, hxdef]; exact hneg rfl
    have hμn : π / 2 + 1 / 2 ^ 22 - 1 / 2 ^ 40 < muR k i := by
      linarith only [hμF.2, hFn, hbs, hb]
    have hμlt := muR_lt k i hi
    have hk12' : 12 ≤ k := by
      by_contra h
      have : (2 : ℝ) ^ k ≤ 2 ^ 11 := pow_le_pow_right₀ (by norm_num) (by omega)
      have : (2 : ℝ) ^ k / 2 ^ 11 ≤ 1 := by rw [div_le_one (by norm_num)]; exact this
      linarith only [this, hμlt, hμn, hpi']
    rcases Nat.lt_or_ge k 13 with hk13 | hk13
    · have hk' : k = 12 := by omega
      subst hk'
      have hit := top_lt hμn
      obtain ⟨J', hJ'⟩ : ∃ J', i = 9576373 + J' := ⟨i - 9576373, by omega⟩
      have hJ0 : 4 ≤ J' := by omega
      have hm1 : 2 ^ Nat.log 2 J' ≤ J' := Nat.pow_log_le_self 2 (by omega)
      have hm2 : J' < 2 ^ (Nat.log 2 J' + 1) := Nat.lt_pow_succ_log_self (by norm_num) J'
      generalize Nat.log 2 J' = m at hm1 hm2
      have hm0 : 2 ≤ m := by
        by_contra hc
        have : 2 ^ (m + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hm22 : m ≤ 22 := by
        by_contra hc
        have : 2 ^ 23 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      obtain ⟨h, hJm, hcov⟩ := CertAcos.neg_band m hm0 hm22
      have hφ : 0 ≤ phi0 true 12 (9576373 + 2 ^ m) := by
        unfold phi0; simp only [↓reduceIte]
        have := muR_mono (k := 12) (show 9576374 ≤ 9576373 + 2 ^ m by
          have := Nat.one_le_two_pow (n := m); omega)
        linarith only [this, muR_top.2.2.1]
      have hJ : laneJ true (9576373 + 2 ^ m) (J' - 2 ^ m) = i := by unfold laneJ; simp; omega
      have hlφ := lane_phi true 12 (9576373 + 2 ^ m) (J' - 2 ^ m) (fun h => absurd h (by simp))
      simp only [↓reduceIte, hJ] at hlφ
      have hl : J' - 2 ^ m < (CertAcos.acosR true 12 m).nb * 2 ^ (CertAcos.acosR true 12 m).cs.length :=
        lt_of_lt_of_le (by rw [lt_min_iff]; constructor <;> omega) hcov
      exact acos_region h hφ (l := J' - 2 ^ m) hl (fun h => absurd h (by simp))
        (by rw [hJ, hJm]; omega) (by rw [hlφ]; norm_num at hμlt; linarith only [hμlt, hpi'])
        (fun _ h => absurd h (by norm_num)) (by rw [hJ]; exact hd) hxy.symm hg hy0 hnl
    · have hk' : k = 13 := by omega
      subst hk'
      have hit : i < topJ := lt_TOP (by linarith only [hμF.1, hF2, hbs, hb, pi_lt_d6])
      obtain ⟨h, hJm, hcov⟩ := CertAcos.neg_top
      have hφ : 0 ≤ phi0 true 13 0 := by
        unfold phi0; simp only [↓reduceIte]; unfold muR; norm_num; linarith only [hpi]
      have hJ : laneJ true 0 i = i := by unfold laneJ; simp
      have hlφ := lane_phi true 13 0 i (fun h => absurd h (by simp))
      simp only [↓reduceIte, hJ] at hlφ
      exact acos_region h hφ (l := i) (by unfold topJ at hit; omega) (fun h => absurd h (by simp))
        (by rw [hJ, hJm]; unfold topJ at hit; omega)
        (by rw [hlφ]; linarith only [hμF.1, hF2, hbs, hb])
        (fun _ _ => by rw [Nat.zero_add]; exact hit) (by rw [hJ]; exact hd) hxy.symm hg hy0 hnl

end Mathri.Atan.F32.CR.CellPoly
