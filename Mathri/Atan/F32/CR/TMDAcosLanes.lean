/-
The binary32 `acos` over the regions of `Mathri.Atan.F32.CR.AcosCert` (`good_lanes_acos`): for
`2^-12 ≤ arccos x ≤ π - 2^-12`, away from the midpoint next to `π/2` (`x ≥ 2^-25` or `x < -2^-26`),
the midpoint near `arccos x` is a lane of one region (`Jtop = 4788186` is the last midpoint below
`π/2`), so `x` is listed or `F ± b` round alike.
-/
module

public import Mathri.Atan.F32.CR.TMDAcosNear
public import Mathri.Atan.F32.CR.AcosCells
import Mathri.Atan.F32.CR.AcosCert
import Mathri.Log.F32.CR.TMDMid

@[expose] public section

namespace Mathri.Atan.F32.CR

open _root_.Real Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

private theorem muR_eq (k i : ℕ) (KB : ℤ) (hk : KB = k - 12) :
    (2 ^ 24 + 2 * (i : ℝ) + 1) * 2 ^ (KB - 24) = muR k i := by
  rw [hk, show (k : ℤ) - 12 - 24 = k - 36 by ring, zpow_sub₀ (by norm_num), zpow_natCast]
  unfold muR; push_cast; ring

private theorem muR_mono {k J J' : ℕ} (h : J ≤ J') : muR k J ≤ muR k J' := by
  unfold muR; gcongr

/-- `μ_Jtop < π/2 - 2^-25 + 2^-40` fails: `μ_Jtop` lies above it. -/
private theorem muR_top : π / 2 - 1 / 2 ^ 25 + 1 / 2 ^ 40 < muR 12 4788186 ∧ muR 12 4788186 < π / 2 ∧
    π / 2 < muR 12 4788187 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  unfold muR; norm_num
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h1, h2]

/-- In the binade `[1, 2)`, `μ_i ≤ π/2 - 2^-25 + 2^-40` gives `i < Jtop`, and `μ_i > π/2 + 2^-26 - 2^-40`
gives `i > Jtop`. -/
private theorem lt_top {i : ℕ} (h : muR 12 i ≤ π / 2 - 1 / 2 ^ 25 + 1 / 2 ^ 40) : i < 4788186 := by
  by_contra hc
  have := muR_mono (k := 12) (not_lt.1 hc)
  linarith only [this, h, muR_top.1]

private theorem top_lt {i : ℕ} (h : π / 2 < muR 12 i) : 4788186 < i := by
  by_contra hc
  have := muR_mono (k := 12) (not_lt.1 hc)
  linarith only [this, h, muR_top.2.1]

/-- `μ_i < 3.14135` in the binade `[2, 4)` gives `i < 4787169`. -/
private theorem lt_TOP {i : ℕ} (h : muR 13 i < 314135 / 100000) : i < 4787169 := by
  unfold muR at h
  have : ((2 ^ 24 + 2 * i + 1 : ℕ) : ℝ) * 100000 < 314135 * 2 ^ 23 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)] at h; norm_num at h ⊢; linarith only [h]
  have : (2 ^ 24 + 2 * i + 1) * 100000 < 314135 * 2 ^ 23 := by exact_mod_cast this
  omega

private theorem muR_lt (k i : ℕ) (hi : i < 2 ^ 23) : muR k i < 2 ^ k / 2 ^ 11 := by
  unfold muR
  have : ((2 ^ 24 + 2 * i + 1 : ℕ) : ℝ) < 2 ^ 25 := by exact_mod_cast (by omega : 2 ^ 24 + 2 * i + 1 < 2 ^ 25)
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  nlinarith only [this, h2]

set_option maxHeartbeats 400000 in
/-- **Every input with `2^-12 ≤ arccos x ≤ π - 2^-12`, away from `π/2`, whose word is not
listed**: `arccos x ± b` round alike. -/
theorem good_lanes_acos {neg : Bool} {y : ℝ} (hg : OnGrid y) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hF1 : 1 / 2 ^ 12 ≤ arccos ((if neg then -1 else 1) * y))
    (hF2 : arccos ((if neg then -1 else 1) * y) ≤ π - 1 / 2 ^ 12)
    (hpos : neg = false → arccos y ≤ π / 2 - 1 / 2 ^ 25)
    (hneg : neg = true → π / 2 + 1 / 2 ^ 26 ≤ arccos (-y))
    (hnl : ∀ N E dd : ℕ, y = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) → N < 2 ^ 24 →
      (E + dd < 25 ∨ 2 ^ 23 ≤ N) → AcosCells.acosListed neg (nearWord E dd N) = false) :
    GoodC ((if neg then -1 else 1) * y) := by
  set x := (if neg then -1 else 1) * y with hxdef
  set F := arccos x with hFdef
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF1
  have hpi := pi_lt_d4
  have hpi' := pi_gt_d4
  unfold GoodC atanfB; rw [← hFdef, abs_of_pos hF0]
  set b := 12 / 2 ^ 53 * F with hb
  have hb0 : 0 ≤ b := by positivity
  by_contra hne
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
  have hb30 : b ≤ F / 2 ^ 30 := by rw [hb]; linarith only [hF0]
  obtain ⟨i, hi, hμ⟩ := Mathri.Log.F32.CR.mid_of_ne (by omega) hK1 hK2 hb0 hb30 hne
  obtain ⟨k, hk⟩ : ∃ k : ℕ, KB = k - 12 := ⟨(KB + 12).toNat, by omega⟩
  rw [muR_eq k i KB hk] at hμ
  have hd : |F - muR k i| ≤ 12 / 2 ^ 53 * F := hμ
  have hbs : b ≤ 1 / 2 ^ 40 := by rw [hb]; linarith only [hF2, hpi]
  have hμF := abs_le.1 hd
  have hμlt := muR_lt k i hi
  have hk12 : (2 : ℝ) ^ KB = 2 ^ k / 2 ^ 12 := by
    rw [hk, zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
  have hk13 : (2 : ℝ) ^ (KB + 1) = 2 ^ k / 2 ^ 11 := by
    rw [zpow_add_one₀ (by norm_num), hk12]; ring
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
      have : (2 : ℝ) ^ 13 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have : (2 : ℝ) ≤ 2 ^ KB := by rw [hk12]; rw [le_div_iff₀ (by norm_num)]; linarith only [this]
      linarith only [this, hK1, hFp, hpi]
    rcases Nat.lt_or_ge k 12 with hk12 | hk12
    · obtain ⟨h, hnb, hlen⟩ := AcosCert.pos_low k hk12
      have hφ : 0 ≤ phi0 false k (2 ^ 23 - 1) := by
        unfold phi0; simp only [Bool.false_eq_true, ↓reduceIte]
        have := muR_lt k (2 ^ 23 - 1) (by norm_num)
        have : (2 : ℝ) ^ k / 2 ^ 11 ≤ 1 := by
          rw [div_le_one (by norm_num)]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        linarith only [this, hpi', ‹muR k (2 ^ 23 - 1) < _›]
      have hJ : laneJ false (2 ^ 23 - 1) (2 ^ 23 - 1 - i) = i := by unfold laneJ; simp; omega
      have hlφ := lane_phi false k (2 ^ 23 - 1) (2 ^ 23 - 1 - i) (fun _ => by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, hJ] at hlφ
      exact acos_region h hφ (l := 2 ^ 23 - 1 - i) (by rw [hnb, hlen]; omega) (fun _ => by omega)
        (by rw [hJ]; omega) (by rw [hlφ]; linarith only [show 0 ≤ muR k i by unfold muR; positivity])
        (by simp) (by rw [hJ]; exact hd) hxy.symm hg hy0 hnl
    · have hk' : k = 12 := by omega
      subst hk'
      have hit := lt_top hμp
      set J' := 4788186 - i with hJ'
      have hJ0 : 0 < J' := by omega
      set m := Nat.log 2 J'
      have hm1 : 2 ^ m ≤ J' := Nat.pow_log_le_self 2 hJ0.ne'
      have hm2 : J' < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) J'
      have hm22 : m ≤ 22 := by
        by_contra hc
        have : 2 ^ 23 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      obtain ⟨h, hcov⟩ := AcosCert.pos_band m hm22
      have hφ : 0 ≤ phi0 false 12 (4788186 - 2 ^ m) := by
        unfold phi0; simp only [Bool.false_eq_true, ↓reduceIte]
        have := muR_mono (k := 12) (show 4788186 - 2 ^ m ≤ 4788186 by omega)
        linarith only [this, muR_top.2.1]
      have hJ : laneJ false (4788186 - 2 ^ m) (J' - 2 ^ m) = i := by unfold laneJ; simp; omega
      have hlφ := lane_phi false 12 (4788186 - 2 ^ m) (J' - 2 ^ m) (fun _ => by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, hJ] at hlφ
      exact acos_region h hφ (l := J' - 2 ^ m)
        (lt_of_lt_of_le (by rw [lt_min_iff]; constructor <;> omega) hcov) (fun _ => by omega)
        (by rw [hJ]; omega) (by rw [hlφ]; linarith only [show 0 ≤ muR 12 i by unfold muR; positivity])
        (by simp) (by rw [hJ]; exact hd) hxy.symm hg hy0 hnl
  · -- `x < 0`: `μ > π/2`
    simp only [↓reduceIte, neg_mul, one_mul] at hxdef
    have hFn : π / 2 + 1 / 2 ^ 26 ≤ F := by rw [hFdef, hxdef]; exact hneg rfl
    have hμn : π / 2 < muR k i := by
      linarith only [hμF.2, hFn, hbs, hb]
    have hk12' : 12 ≤ k := by
      by_contra h
      have : (2 : ℝ) ^ k ≤ 2 ^ 11 := pow_le_pow_right₀ (by norm_num) (by omega)
      have : (2 : ℝ) ^ k / 2 ^ 11 ≤ 1 := by rw [div_le_one (by norm_num)]; exact this
      linarith only [this, hμlt, hμn, hpi']
    have hk13' : k ≤ 13 := by omega
    rcases Nat.lt_or_ge k 13 with hk13 | hk13
    · have hk' : k = 12 := by omega
      subst hk'
      have hit := top_lt hμn
      set J' := i - 4788186 with hJ'
      have hJ0 : 0 < J' := by omega
      set m := Nat.log 2 J'
      have hm1 : 2 ^ m ≤ J' := Nat.pow_log_le_self 2 hJ0.ne'
      have hm2 : J' < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) J'
      have hm21 : m ≤ 21 := by
        by_contra hc
        have : 2 ^ 22 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      obtain ⟨h, hJm, hcov⟩ := AcosCert.neg_band m hm21
      have hφ : 0 ≤ phi0 true 12 (4788186 + 2 ^ m) := by
        unfold phi0; simp only [↓reduceIte]
        have := muR_mono (k := 12) (show 4788187 ≤ 4788186 + 2 ^ m by
          have := Nat.one_le_two_pow (n := m); omega)
        linarith only [this, muR_top.2.2]
      have hJ : laneJ true (4788186 + 2 ^ m) (J' - 2 ^ m) = i := by unfold laneJ; simp; omega
      have hlφ := lane_phi true 12 (4788186 + 2 ^ m) (J' - 2 ^ m) (fun h => absurd h (by simp))
      simp only [↓reduceIte, hJ] at hlφ
      have hl : J' - 2 ^ m < (AcosCert.acosR true 12 m).nb * 2 ^ (AcosCert.acosR true 12 m).cs.length :=
        lt_of_lt_of_le (by rw [lt_min_iff]; constructor <;> omega) hcov
      exact acos_region h hφ (l := J' - 2 ^ m) hl (fun h => absurd h (by simp))
        (by rw [hJ, hJm]; omega) (by rw [hlφ]; norm_num at hμlt; linarith only [hμlt, hpi'])
        (fun _ h => absurd h (by norm_num)) (by rw [hJ]; exact hd) hxy.symm hg hy0 hnl
    · have hk' : k = 13 := by omega
      subst hk'
      have hit : i < 4787169 := lt_TOP (by linarith only [hμF.1, hF2, hbs, hb, pi_lt_d6])
      obtain ⟨h, hJm, hcov⟩ := AcosCert.neg_top
      have hφ : 0 ≤ phi0 true 13 0 := by
        unfold phi0; simp only [↓reduceIte]; unfold muR; norm_num; linarith only [hpi]
      have hJ : laneJ true 0 i = i := by unfold laneJ; simp
      have hlφ := lane_phi true 13 0 i (fun h => absurd h (by simp))
      simp only [↓reduceIte, hJ] at hlφ
      exact acos_region h hφ (l := i) (by omega) (fun h => absurd h (by simp))
        (by rw [hJ, hJm]; omega)
        (by rw [hlφ]; linarith only [hμF.1, hF2, hbs, hb])
        (fun _ _ => by omega) (by rw [hJ]; exact hd) hxy.symm hg hy0 hnl

end Mathri.Atan.F32.CR
