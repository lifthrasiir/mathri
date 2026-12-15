/-
The statement of the axiom `Mathri.TMD.expf_cell`, proved in the kernel (`expf_cell_proved`): every
finite binary32 `x` with `-150·log 2 < x < 128·log 2` and `|x| ≥ 2^-26` is listed in
`Mathri.TMD.expfCellNear` (its lane checked with no margin, `Cert.near_ok`), lies in a region of
`Mathri.Exp.F32.CR.CellPoly.Cert`, or is below `2^-25` in magnitude
(`Mathri.Exp.F32.CR.CellPoly.TMDNear`).

The default build keeps the axiom: the certificates take several minutes of kernel time. The
optional target `MathriTMD` builds this module and checks it against the axiom.
-/
module

public import Mathri.Exp.F32.CR.CellPoly.TMDNear
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Hard

@[expose] public section

namespace Mathri.Exp.F32.CR.CellPoly

open Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem pos_nb : ∀ k < 31, (Cert.pos k).nb = 128 := by decide
private theorem neg_nb : ∀ k < 31, (Cert.neg k).nb = 128 := by decide
private theorem neg_M0 : ∀ k < 31, Cert.negM0 k = 2 ^ 24 - 1 := by decide
private theorem pos_M0 : ∀ k ≤ 31, Cert.posM0 k = 2 ^ 23 := by decide

/-- `2^(E-150) = 2^k/2^48`, `k = E - 102`. -/
private theorem scale_eq {E : ℕ} (hE : 102 ≤ E) :
    (2 : ℝ) ^ ((E : ℤ) - 150) = 2 ^ (E - 102) / 2 ^ 48 := by
  rw [show (E : ℤ) - 150 = ((E - 102 : ℕ) : ℤ) - 48 by omega, zpow_sub₀ (by norm_num)]; norm_num

/-- A listed input, from `Cert.near_ok`. -/
private theorem near_word (x : Binary32) (hx : Fin32 x) {n : ℕ}
    (hl : expfCellNear.lookup (ExecFloat.Binary.toNatBits x) = some n) : CellIn (val x) n := by
  have hm := lookup_mem hl
  have hok : Cert.nearOK (ExecFloat.Binary.toNatBits x) n = true :=
    List.all_eq_true.1 Cert.near_ok _ hm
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
  rw [scale_eq hE1] at hv
  rcases (show S = 0 ∨ S = 1 by omega) with hS0 | hS1
  · simp only [hS0, ↓reduceIte] at hok
    simp only [hS0, zero_ne_one, ↓reduceIte, one_mul] at hv
    refine near_region (Cert.pos_spec (E - 102) (by omega)).1 hok ?_
    rw [hv, pos_M0 _ (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
  · simp only [hS1, one_ne_zero, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hok
    simp only [hS1, ↓reduceIte, neg_mul, one_mul] at hv
    refine near_region (Cert.neg_spec (E - 102) (by omega)).1 hok.2 ?_
    rw [hv]; simp only [↓reduceIte]
    have : ((Cert.negM0 (E - 102) - 2 ^ 23 - F : ℕ) : ℝ) = (Cert.negM0 (E - 102) : ℝ) - 2 ^ 23 - F := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; push_cast; ring

/-- The words `x = (2^23 + F)·2^(k-48)`, `0 ≤ k ≤ 31`. -/
private theorem good_pos {k F : ℕ} (hk : k ≤ 31) (hF : F < 2 ^ 23) (hdom : k = 31 → F ≤ 3240472)
    (hl : expfCellNear.lookup ((k + 102) * 2 ^ 23 + F) = none) {v : ℝ}
    (hv : v = ((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ k / 2 ^ 48) : CellGood v := by
  obtain ⟨hok, hnb, hexc⟩ := Cert.pos_spec k hk
  apply cell_region hok (J := F)
  · rcases Nat.lt_or_ge k 31 with h | h
    · rw [pos_nb k h]; omega
    · obtain rfl : k = 31 := by omega
      rw [hnb]; have := hdom rfl; simp; omega
  · intro hm
    have h := hexc _ hm
    have e : (k + 102) * 2 ^ 23 + (F / 2 ^ 16 * 2 ^ 16 + F % 2 ^ 16) = (k + 102) * 2 ^ 23 + F := by
      rw [Nat.div_add_mod']
    simp only [e, hl, Option.isSome_none, Bool.false_eq_true] at h
  · rw [hv, pos_M0 k hk]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring

/-- The words `x = -(2^23 + F)·2^(k-48)`, `0 ≤ k ≤ 31`. -/
private theorem good_neg {k F : ℕ} (hk : k ≤ 31) (hF : F < 2 ^ 23)
    (hdom : k = 31 → 2 ^ 23 + F ≤ 13627828)
    (hl : expfCellNear.lookup (2147483648 + (k + 102) * 2 ^ 23 + F) = none) {v : ℝ}
    (hv : v = -(((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ k / 2 ^ 48)) : CellGood v := by
  obtain ⟨hok, hnb, hexc⟩ := Cert.neg_spec k hk
  have hM : 2 ^ 23 + F ≤ Cert.negM0 k ∧ (Cert.negM0 k - 2 ^ 23 - F < (Cert.neg k).nb * 2 ^ 16) := by
    rcases Nat.lt_or_ge k 31 with h | h
    · rw [neg_M0 k h, neg_nb k h]; omega
    · obtain rfl : k = 31 := by omega
      rw [hnb]; have := hdom rfl; simp [Cert.negM0]; omega
  apply cell_region hok (J := Cert.negM0 k - 2 ^ 23 - F) hM.2
  · intro hm
    have h := hexc _ hm
    have e : 2147483648 + (k + 102) * 2 ^ 23 + (Cert.negM0 k - 2 ^ 23 -
        ((Cert.negM0 k - 2 ^ 23 - F) / 2 ^ 16 * 2 ^ 16 + (Cert.negM0 k - 2 ^ 23 - F) % 2 ^ 16)) =
        2147483648 + (k + 102) * 2 ^ 23 + F := by
      rw [Nat.div_add_mod']; omega
    simp only [e, hl, Option.isSome_none, Bool.false_eq_true] at h
  · rw [hv]; simp only [↓reduceIte]
    have : ((Cert.negM0 k - 2 ^ 23 - F : ℕ) : ℝ) = (Cert.negM0 k : ℝ) - 2 ^ 23 - F := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; push_cast; ring

/-- `|v| = (2^23 + F)·2^(E-150)` with `E ≤ 101`: below `2^-26` for `E ≤ 100`, and between `2^-26`
and `2^-25 - 2^-49` for `E = 101`. -/
private theorem tiny_bounds {E F : ℕ} (hF : F < 2 ^ 23) (hE : E ≤ 101) :
    (E ≤ 100 → ((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 150) < 1 / 2 ^ 26) ∧
      (E = 101 → 1 / 2 ^ 26 ≤ ((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 150) ∧
        ((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 150) ≤ 1 / 2 ^ 25 - 1 / 2 ^ 49) := by
  have hn : ((2 ^ 23 + F : ℕ) : ℝ) ≤ 16777215 := by
    have : 2 ^ 23 + F ≤ 16777215 := by omega
    exact_mod_cast this
  have hn' : (8388608 : ℝ) ≤ ((2 ^ 23 + F : ℕ) : ℝ) := by
    have : 8388608 ≤ 2 ^ 23 + F := by omega
    exact_mod_cast this
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hq : (2 : ℝ) ^ ((E : ℤ) - 150) ≤ 2 ^ (-50 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hp : (0 : ℝ) < 2 ^ ((E : ℤ) - 150) := zpow_pos (by norm_num) _
    calc _ ≤ (16777215 : ℝ) * 2 ^ (-50 : ℤ) := mul_le_mul hn hq hp.le (by norm_num)
      _ < _ := by norm_num
  · subst h
    have hF1 : (F : ℝ) ≤ 8388607 := by exact_mod_cast (show F ≤ 8388607 by omega)
    have hF0 : (0 : ℝ) ≤ F := F.cast_nonneg
    push_cast
    norm_num
    constructor <;> linarith only [hF0, hF1]

set_option maxRecDepth 4000 in
/-- Every input that is not listed. -/
private theorem good_word (x : Binary32) (hx : Fin32 x) (h1 : -150 * Real.log 2 < val x)
    (h2 : val x < 128 * Real.log 2) (h3 : 1 / 2 ^ 26 ≤ |val x|)
    (hl : expfCellNear.lookup (ExecFloat.Binary.toNatBits x) = none) : CellGood (val x) := by
  have hw := bits32_lt x
  have hl1 := Real.log_two_lt_d9
  by_cases hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · exfalso
    have h := abs_val_lt_of_word32 (x := x) (by omega)
    have : (2 : ℝ) ^ (-126 : ℤ) < 1 / 2 ^ 26 := by norm_num
    exact (not_le.2 (h.trans this)) h3
  have hv := val_of_word x hx hE0
  generalize ExecFloat.Binary.toNatBits x = w at hw hE0 hv hl
  generalize hE : w / 2 ^ 23 % 256 = E at hE0 hv
  generalize hF : w % 2 ^ 23 = F at hv
  generalize hS : w / 2 ^ 31 = S at hv
  generalize val x = v at hv h1 h2 h3 ⊢
  have hF' : F < 2 ^ 23 := by omega
  have hp : (0 : ℝ) < 2 ^ ((E : ℤ) - 150) := zpow_pos (by norm_num) _
  have habs : |v| = ((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 150) := by
    rw [hv, abs_mul, abs_mul]
    have hs : |(if S = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
    rw [hs, one_mul, Nat.abs_cast, abs_of_pos hp]
  rcases (show E ≤ 101 ∨ (102 ≤ E ∧ E ≤ 133) ∨ 134 ≤ E by omega) with hE1 | hE1 | hE1
  · obtain ⟨t1, t2⟩ := tiny_bounds hF' hE1
    rcases Nat.lt_or_ge E 101 with hE2 | hE2
    · exfalso; have := t1 (by omega); rw [← habs] at this; linarith only [this, h3]
    obtain ⟨b1, b2⟩ := t2 (by omega)
    rw [← habs] at b1 b2
    rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0] at b1 b2; exact cell_tiny_pos b1 b2
    · rw [abs_of_neg hv0] at b1 b2
      exact cell_tiny_neg (by linarith only [b2]) (by linarith only [b1])
  · set k := E - 102
    rw [show (2 : ℝ) ^ ((E : ℤ) - 150) = 2 ^ k / 2 ^ 48 from scale_eq hE1.1] at hv
    rcases (show S = 0 ∨ S = 1 by omega) with hS0 | hS1
    · simp only [hS0, zero_ne_one, ↓reduceIte, one_mul] at hv
      apply good_pos (k := k) (F := F) (by omega) hF' _ _ (by rw [hv]; ring)
      · intro hk
        have hk' : (2 : ℝ) ^ k = 2 ^ 31 := by rw [hk]
        rw [hv, hk'] at h2
        have : ((2 ^ 23 + F : ℕ) : ℝ) < 11629081 := by
          have := mul_lt_mul_of_pos_left hl1 (by norm_num : (0 : ℝ) < 128)
          norm_num at h2 this ⊢; linarith only [h2, this]
        have : 2 ^ 23 + F < 11629081 := by exact_mod_cast this
        omega
      · have e : (k + 102) * 2 ^ 23 + F = w := by omega
        rwa [e]
    · simp only [hS1, ↓reduceIte, neg_mul, one_mul] at hv
      apply good_neg (k := k) (F := F) (by omega) hF' _ _ (by rw [hv]; ring)
      · intro hk
        have hk' : (2 : ℝ) ^ k = 2 ^ 31 := by rw [hk]
        rw [hv, hk'] at h1
        have : ((2 ^ 23 + F : ℕ) : ℝ) < 13627829 := by
          have := mul_lt_mul_of_pos_left hl1 (by norm_num : (0 : ℝ) < 150)
          norm_num at h1 this ⊢; linarith only [h1, this]
        have : 2 ^ 23 + F < 13627829 := by exact_mod_cast this
        omega
      · have e : 2147483648 + (k + 102) * 2 ^ 23 + F = w := by omega
        rwa [e]
  · -- `|x| ≥ 128`, outside the domain
    exfalso
    have hq : (2 : ℝ) ^ (-16 : ℤ) ≤ 2 ^ ((E : ℤ) - 150) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hn : (2 : ℝ) ^ 23 ≤ ((2 ^ 23 + F : ℕ) : ℝ) := by
      have : 2 ^ 23 ≤ 2 ^ 23 + F := by omega
      exact_mod_cast this
    have hbig : (128 : ℝ) ≤ ((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 150) := by
      calc (128 : ℝ) = 2 ^ 23 * 2 ^ (-16 : ℤ) := by norm_num
        _ ≤ _ := mul_le_mul hn hq (by norm_num) (by positivity)
    rcases (show S = 0 ∨ S = 1 by omega) with hS0 | hS1
    · simp only [hS0, zero_ne_one, ↓reduceIte, one_mul] at hv
      rw [hv] at h2; linarith only [h2, hbig, hl1]
    · simp only [hS1, ↓reduceIte, neg_mul, one_mul] at hv
      rw [hv] at h1; linarith only [h1, hbig, hl1]

end Mathri.Exp.F32.CR.CellPoly

namespace Mathri.TMD

/-- **The statement of the axiom `expf_cell`, proved**, with no axiom beyond Lean's. -/
theorem expf_cell_proved : ExpfCell expfCellNear := by
  intro x hx h1 h2 h3
  split
  · rename_i n hn; exact Mathri.Exp.F32.CR.CellPoly.near_word x hx hn
  · rename_i hn; exact Mathri.Exp.F32.CR.CellPoly.good_word x hx h1 h2 h3 hn

end Mathri.TMD
