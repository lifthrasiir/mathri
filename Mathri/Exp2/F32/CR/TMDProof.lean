/-
The statement of the axiom `Mathri.TMD.exp2f_cell`, proved in the kernel (`exp2f_cell_proved`):
every finite binary32 `x` with `-150 < x < 128`, `|x| ≥ 2^-26` and not an integer is listed in
`Mathri.TMD.exp2fCellNear` (its lane checked with no margin, `Cert.near_ok`) or lies in a region of
`Mathri.Exp2.F32.CR.Cert` (`Mathri.Exp2.F32.CR.TMDNear`).

The default build keeps the axiom: the certificates take about twenty minutes of kernel time. The
optional target `MathriTMD` builds this module and checks it against the axiom.
-/
module

public import Mathri.Exp2.F32.CR.TMDNear
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Hard

@[expose] public section

namespace Mathri.Exp2.F32.CR

open Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `x = ±2^-k·(1 + F·2^-23)`, `k = 127 - E`, from its word's fields. -/
private theorem val_near_one {E F S : ℕ} (hS : S = 0 ∨ S = 1) (hE2 : E ≤ 127) {v : ℝ}
    (hv : v = (if S = 1 then -1 else 1) * ((2 ^ 23 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 150)) :
    (S = 0 ∧ v = ((2 ^ 23 + F : ℕ) : ℝ) / 2 ^ (23 + (127 - E))) ∨
      (S = 1 ∧ v = -(((2 ^ 23 + F : ℕ) : ℝ) / 2 ^ (23 + (127 - E)))) := by
  have hz : (2 : ℝ) ^ ((E : ℤ) - 150) = 1 / 2 ^ (23 + (127 - E)) := by
    rw [show (E : ℤ) - 150 = -((23 + (127 - E) : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  rcases hS with hS0 | hS1
  · left; refine ⟨hS0, ?_⟩; rw [hv, hz]; simp only [show ¬S = 1 by omega, ↓reduceIte]; ring
  · right; refine ⟨hS1, ?_⟩; rw [hv, hz]; simp only [hS1, ↓reduceIte]; ring

/-- A listed input, from `Cert.near_ok`. -/
private theorem near_word (x : Binary32) (hx : Fin32 x) {n : ℕ}
    (hl : exp2fCellNear.lookup (ExecFloat.Binary.toNatBits x) = some n) : CellIn (val x) n := by
  have hm := lookup_mem hl
  have hok : Cert.nearOK (ExecFloat.Binary.toNatBits x) n = true := by
    have := Cert.near_ok
    rw [List.all_eq_true] at this
    exact this _ hm
  have hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 0 := by
    simp only [Cert.nearOK, Bool.and_eq_true, Nat.ble_eq] at hok; omega
  have hv := val_of_word x hx hE0
  generalize ExecFloat.Binary.toNatBits x = w at hv hok hE0
  generalize hE : w / 2 ^ 23 % 256 = E at hv hok
  generalize hF : w % 2 ^ 23 = F at hv hok
  generalize hS : w / 2 ^ 31 = S at hv hok
  generalize val x = v at hv ⊢
  simp only [Cert.nearOK, hE, hF, hS, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
  obtain ⟨⟨⟨hE1, hE2⟩, hw⟩, hok⟩ := hok
  have hF' : F < 2 ^ 23 := by omega
  have hN : 2 ^ 24 ≤ 2 ^ 24 + n % 2 ^ 24 := by omega
  have hN' : 2 ^ 24 + n % 2 ^ 24 < 2 ^ 25 := by omega
  rcases val_near_one (show S = 0 ∨ S = 1 by omega) (by omega) hv with ⟨hS0, hv⟩ | ⟨hS1, hv⟩
  · simp only [hS0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
    have h := near_pos (by omega) (by omega) hv hok.2 hN hN'
    rwa [show cellIdx (-24) (2 ^ 24 + n % 2 ^ 24) = n by unfold cellIdx; rw [ite_eq_left hN]; omega] at h
  · simp only [hS1, show ¬(1 = 0) by omega, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
    have h := near_neg (by omega) (by omega) hv hok.2 hN hN'
    rwa [show cellIdx (-25) (2 ^ 24 + n % 2 ^ 24) = n by unfold cellIdx; rw [ite_eq_left hN]; omega] at h

/-- The words with exponent field `101 ≤ E ≤ 126`: `x = ±2^-k·(1 + F·2^-23)`, `k = 127 - E`. -/
private theorem good_near_one {w E F S : ℕ} (hw : w < 2 ^ 32) (hE : E = w / 2 ^ 23 % 256)
    (hF : F = w % 2 ^ 23) (hS : S = w / 2 ^ 31) (hE1 : 101 ≤ E) (hE2 : E ≤ 126)
    (hl : exp2fCellNear.lookup w = none) {v : ℝ}
    (hv : v = (if S = 1 then -1 else 1) * ((2 ^ 23 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 150)) :
    CellGood v := by
  have hF' : F < 2 ^ 23 := by omega
  rcases val_near_one (show S = 0 ∨ S = 1 by omega) (by omega) hv with ⟨hS0, hv⟩ | ⟨hS1, hv⟩
  · apply cell_pos (k := 127 - E) (j := F) (by omega) (by omega) hF' _ hv
    intro hm
    have h := (Cert.pos_spec (127 - E) (by omega) (by omega)).2.2.2.2.2.2.2 _ hm
    have e : 0 + (127 - (127 - E)) * 2 ^ 23 + F / 2 ^ 16 * 2 ^ 16 + F % 2 ^ 16 = w := by omega
    simp only [e, hl, Option.isSome_none, Bool.false_eq_true] at h
  · apply cell_neg (k := 127 - E) (j := F) (by omega) (by omega) hF' _ hv
    intro hm
    have h := (Cert.neg_spec (127 - E) (by omega) (by omega)).2.2.2.2.2.2.2 _ hm
    have e : 2147483648 + (127 - (127 - E)) * 2 ^ 23 + F / 2 ^ 16 * 2 ^ 16 + F % 2 ^ 16 = w := by
      omega
    simp only [e, hl, Option.isSome_none, Bool.false_eq_true] at h

/-- The words with exponent field `E ≥ 127` (`|x| ≥ 1`) that are not integers: `x = n + r·2^-23`. -/
private theorem good_large {E F S : ℕ} (hF : F < 2 ^ 23) (hE1 : 127 ≤ E) {v : ℝ}
    (hv : v = (if S = 1 then -1 else 1) * ((2 ^ 23 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 150))
    (h1 : -150 < v) (hint : ∀ k : ℤ, v ≠ k) : CellGood v := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (2 ^ 23 + F) * 2 ^ (E - 127) := ⟨_, rfl⟩
  set Vs : ℤ := if S = 1 then -(M : ℤ) else M with hVs
  have hvV : v = (Vs : ℝ) / 2 ^ 23 := by
    rw [hv, show (E : ℤ) - 150 = ((E - 127 : ℕ) : ℤ) + (-23) by omega, zpow_add₀ (by norm_num),
      zpow_natCast, hVs, hM]
    split_ifs <;> push_cast <;> field_simp
  have hb1 : (-150 * 2 ^ 23 : ℤ) < Vs := by
    have : ((-150 * 2 ^ 23 : ℤ) : ℝ) < Vs := by
      rw [hvV, lt_div_iff₀ (by norm_num)] at h1; push_cast; linarith only [h1]
    exact_mod_cast this
  set n := Vs / 2 ^ 23
  set r := Vs % 2 ^ 23
  have hdiv : Vs = 2 ^ 23 * n + r := by simp only [n, r]; omega
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
  have hr1 : r < 2 ^ 23 := Int.emod_lt_of_pos _ (by norm_num)
  have hvn : v = n + (r : ℝ) / 2 ^ 23 := by
    rw [hvV, hdiv]; push_cast; field_simp; ring
  have hrn : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr0
  rcases eq_or_ne r 0 with hr | hr
  · exact absurd (by rw [hvn, hr]; simp) (hint n)
  rcases le_or_gt (-126) n with hn | hn
  · exact cell_frac (n := n) (j := r.toNat) hn (by omega) (by omega) (by rw [hvn, hrn])
  -- `x < -126`: a subnormal result, and `E ≥ 133`
  have hS1 : S = 1 := by
    by_contra h
    have : Vs = M := by rw [hVs]; simp only [h, ↓reduceIte]
    omega
  have hE133 : 133 ≤ E := by
    by_contra h
    have hp : 2 ^ (E - 127) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : M ≤ 2 ^ 24 * 2 ^ 5 := by rw [hM]; exact Nat.mul_le_mul (by omega) hp
    have : Vs = -(M : ℤ) := by rw [hVs]; simp only [hS1, ↓reduceIte]
    omega
  obtain ⟨M', hM'⟩ : ∃ M' : ℕ, M = 64 * M' := ⟨(2 ^ 23 + F) * 2 ^ (E - 133), by
    rw [hM, show E - 127 = 6 + (E - 133) by omega, pow_add]; ring⟩
  have hV : Vs = -(64 * (M' : ℤ)) := by rw [hVs, hM']; simp only [hS1, ↓reduceIte]; push_cast; ring
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = r.toNat / 64 := ⟨_, rfl⟩
  have hj : r = 64 * (J : ℤ) := by omega
  apply cell_sub (m := (-n).toNat) (j := J) (by omega) (by omega) (by omega) (by omega)
  rw [hvn]
  have e1 : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (by omega)
  have e2 : (r : ℝ) = 64 * (J : ℝ) := by exact_mod_cast hj
  rw [e1, e2]; push_cast; ring

set_option maxRecDepth 4000 in
/-- Every input that is not listed. -/
private theorem good_word (x : Binary32) (hx : Fin32 x) (h1 : -150 < val x)
    (htiny : 1 / 2 ^ 26 ≤ |val x|) (hint : ∀ k : ℤ, val x ≠ k)
    (hl : exp2fCellNear.lookup (ExecFloat.Binary.toNatBits x) = none) : CellGood (val x) := by
  have hw := bits32_lt x
  by_cases hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · have h := abs_val_lt_of_word32 (x := x) (by omega)
    have : (2 : ℝ) ^ (-126 : ℤ) < 1 / 2 ^ 26 := by norm_num
    exact absurd (h.trans this) (not_lt.2 htiny)
  have hv := val_of_word x hx hE0
  generalize ExecFloat.Binary.toNatBits x = w at hw hE0 hv hl
  generalize hE : w / 2 ^ 23 % 256 = E at hE0 hv
  generalize hF : w % 2 ^ 23 = F at hv
  generalize hS : w / 2 ^ 31 = S at hv
  generalize val x = v at hv h1 htiny hint ⊢
  rcases (show E ≤ 100 ∨ (101 ≤ E ∧ E ≤ 126) ∨ 127 ≤ E by omega) with hE1 | hE1 | hE1
  · refine absurd htiny (not_le.2 ?_)
    rw [hv, abs_mul, abs_mul]
    have hs : |(if S = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
    rw [hs, one_mul, Nat.abs_cast, abs_of_pos (zpow_pos (by norm_num) _)]
    have hp : (2 : ℝ) ^ ((E : ℤ) - 150) ≤ 2 ^ (-50 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hn : ((2 ^ 23 + F : ℕ) : ℝ) < 2 ^ 24 := by exact_mod_cast (by omega : 2 ^ 23 + F < 2 ^ 24)
    calc _ < (2 : ℝ) ^ 24 * 2 ^ (-50 : ℤ) :=
          mul_lt_mul hn hp (zpow_pos (by norm_num) _) (by norm_num)
      _ = 1 / 2 ^ 26 := by norm_num
  · exact good_near_one hw hE.symm hF.symm hS.symm hE1.1 hE1.2 hl hv
  · exact good_large (by omega) hE1 hv h1 hint

end Mathri.Exp2.F32.CR

namespace Mathri.TMD

/-- **The statement of the axiom `exp2f_cell`, proved**, with no axiom beyond Lean's. -/
theorem exp2f_cell_proved : Exp2fCell exp2fCellNear := by
  intro x hx h1 h2 htiny hint
  split
  · rename_i n hn; exact Mathri.Exp2.F32.CR.near_word x hx hn
  · rename_i hn; exact Mathri.Exp2.F32.CR.good_word x hx h1 htiny hint hn

end Mathri.TMD
