/-
**The slow path of `compoundnf_cr`** (`Mathri.Compoundn.cmSlow`) returns the word of
`RN((1 + x)^n)` where the fast path hands over (`cmSlow_spec`): `-152 ≤ n·log2 (1 + x) ≤ 128.9`.
-/
module

public import Mathri.Compoundn.F32.CR.Slow
public import Mathri.Log2.F64.Kernel
import Mathri.Compoundn.F32.CR.BigSpec
import Mathri.Pow.F32.CR.SpecN
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow Mathri.Log2
open Mathri.F32 (wordOf wordAbs32 word_cmp32 val_word_sign)

set_option exponentiation.threshold 2000

private theorem cm_lt' {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < c) : |F32.val x| < wordAbs32 c :=
  (word_cmp32 hx hc).1 h

private theorem cm_ge' {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : wordAbs32 c ≤ |F32.val x| := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact ((word_cmp32 hx hc).2.2 h).le
  · exact ((word_cmp32 hx hc).2.1 h.symm).ge

/-- A word below `2^31` as a natural number: its `ofW32` and `toNat`. -/
private theorem ofNat_w {k : ℕ} (hk : k < 2 ^ 31) :
    (BitVec.ofNat 32 k).toNat = k ∧ ofW32 (BitVec.ofNat 32 k) = ExecFloat.Binary.ofNatBits k := by
  have e : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨e, by show ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 k).toNat = _; rw [e]⟩

/-- `x ≥ 2^53`: `log2 (1 + x) ≥ 53`. -/
private theorem log_ge53 {v : ℝ} (h : 2 ^ 53 ≤ v) : 53 ≤ Real.logb 2 (1 + v) := by
  have hp : (0 : ℝ) < 1 + v := by linarith only [h, show (0 : ℝ) < 2 ^ 53 by positivity]
  rw [Real.le_logb_iff_rpow_le (by norm_num) hp, show (2 : ℝ) ^ (53 : ℝ) = 2 ^ 53 by norm_num]
  linarith only [h]

/-- `x ≥ 2^53` and `-152 ≤ n·log2 (1 + x) ≤ 128.9`: `n ∈ {-1, -2, 2}` (`n ∉ {0, 1}`). -/
private theorem big_n {L : ℝ} (hL : 53 ≤ L) {N : ℤ} (h0 : N ≠ 0) (h1 : N ≠ 1)
    (ht1 : -152 ≤ (N : ℝ) * L) (ht2 : (N : ℝ) * L ≤ 1289 / 10) : N = -1 ∨ N = -2 ∨ N = 2 := by
  by_contra hc
  push Not at hc
  rcases le_or_gt 3 N with h3 | h3
  · have : (3 : ℝ) ≤ N := by exact_mod_cast h3
    nlinarith only [this, hL, ht2]
  · have h3' : N ≤ -3 := by omega
    have : (N : ℝ) ≤ -3 := by exact_mod_cast h3'
    nlinarith only [this, hL, ht1]

/-- **The slow path**: the word of `RN((1 + x)^n)`, below `2^31`, where
`-152 ≤ n·log2 (1 + x) ≤ 128.9`. -/
theorem cmSlow_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary32} {n : BitVec 64} (hd : CompoundnDom32 x n)
    (ht1 : -152 ≤ (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x))
    (ht2 : (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x) ≤ 1289 / 10) :
    (cmSlow D x n).toNat < 2 ^ 31 ∧ RN32 (ofW32 (cmSlow D x n)) ((1 + F32.val x) ^ n.toInt) := by
  obtain ⟨hx, hx1, hx0, hn0⟩ := hd
  have hN0 : -2 ^ 63 ≤ n.toInt := by have := n.le_toInt; simpa using this
  have hN2 : n.toInt < 2 ^ 63 := by have := n.toInt_lt; simpa using this
  have hNz : n.toInt ≠ 0 := fun h => hn0 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hpos : 0 < 1 + F32.val x := by linarith only [hx1]
  have hv0 : 0 < (1 + F32.val x) ^ n.toInt := zpow_pos hpos _
  set B := ExecFloat.Binary.toNatBits x with hB
  have hBl := F32.bits32_lt x
  unfold cmSlow
  dsimp only
  rw [← hB]
  by_cases h1 : n = 1#64
  · subst h1
    rw [ite_eq_left rfl, show (1#64 : BitVec 64).toInt = 1 by decide, zpow_one]
    exact cmOne_spec hx hx1
  rw [ite_eq_right h1]
  have hn1 : n.toInt ≠ 1 := fun h => h1 (BitVec.eq_of_toInt_eq (by rw [h]; decide))
  by_cases h2 : 0x5a000000 ≤ B ∧ B < 2 ^ 31
  · rw [ite_eq_left h2]
    -- `x ≥ 2^53`
    have hxs : 0 ≤ F32.val x := (val_word_sign x hx).1 h2.2
    have h53 : (2 : ℝ) ^ 53 ≤ F32.val x := by
      have := cm_ge' hx (c := 0x5a000000) (by norm_num) (by omega)
      rw [abs_of_nonneg hxs] at this
      have e : wordAbs32 0x5a000000 = 2 ^ 53 := by unfold wordAbs32; norm_num
      rwa [e] at this
    have hL := log_ge53 h53
    have hn := big_n hL hNz hn1 ht1 ht2
    by_cases h3 : n.toInt = -1 ∨ n.toInt = -2 ∨ B < 0x5f800000
    · rw [ite_eq_left h3]
      refine cm_rn_cell hv0 (cmBig_cell hx h53 ?_)
      rcases h3 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases hn with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · refine Or.inr (Or.inr ⟨h', ?_⟩)
          have := cm_lt' hx (c := 0x5f800000) (by norm_num) (by omega)
          rw [abs_of_nonneg hxs] at this
          have e : wordAbs32 0x5f800000 = 2 ^ 64 := by unfold wordAbs32; norm_num
          rwa [e] at this
    · rw [ite_eq_right h3]
      push Not at h3
      have hn2 : n.toInt = 2 := by
        rcases hn with h | h | h
        · exact absurd h h3.1
        · exact absurd h h3.2.1
        · exact h
      have h64 : (2 : ℝ) ^ 64 ≤ F32.val x := by
        have := cm_ge' hx (c := 0x5f800000) (by norm_num) (by omega)
        rw [abs_of_nonneg hxs] at this
        have e : wordAbs32 0x5f800000 = 2 ^ 64 := by unfold wordAbs32; norm_num
        rwa [e] at this
      refine ⟨by norm_num, rn32_huge ?_⟩
      rw [hn2, zpow_two]
      have : (2 : ℝ) ^ 64 * 2 ^ 64 ≤ (1 + F32.val x) * (1 + F32.val x) :=
        mul_le_mul (by linarith only [h64]) (by linarith only [h64]) (by positivity)
          (by linarith only [hpos])
      calc (2 : ℝ) ^ (128 : ℤ) = 2 ^ 64 * 2 ^ 64 := by norm_num
        _ ≤ _ := this
  rw [ite_eq_right h2]
  -- `x < 2^53`
  have hx53 : F32.val x < 2 ^ 53 := by
    by_cases hs : B < 2 ^ 31
    · have := cm_lt' hx (c := 0x5a000000) (by norm_num) (by omega)
      have e : wordAbs32 0x5a000000 = 2 ^ 53 := by unfold wordAbs32; norm_num
      rw [e] at this
      linarith only [this, le_abs_self (F32.val x)]
    · have := (val_word_sign x hx).2.1 (by omega)
      linarith only [this, show (0 : ℝ) < 2 ^ 53 by positivity]
  by_cases h4 : B % 2 ^ 31 < 0x13000000
  · rw [ite_eq_left h4]
    have h89 := cm_lt' hx (by norm_num) h4
    have e : wordAbs32 0x13000000 = 1 / 2 ^ 89 := by unfold wordAbs32; norm_num
    rw [e] at h89
    exact ⟨by norm_num, cm_tiny h89 hN0 hN2⟩
  rw [ite_eq_right h4]
  by_cases h5 : B % 2 ^ 31 < 0x31000000
  · rw [ite_eq_left h5]
    have h29 := cm_lt' hx (by norm_num) h5
    have e : wordAbs32 0x31000000 = 1 / 2 ^ 29 := by unfold wordAbs32; norm_num
    rw [e] at h29
    have hwneg : decide (2 ^ 31 ≤ B) = true ↔ F32.val x < 0 := by
      rw [decide_eq_true_iff]
      constructor
      · intro h; exact lt_of_le_of_ne ((val_word_sign x hx).2.1 h) hx0
      · intro h; by_contra hc
        have := (val_word_sign x hx).1 (by omega); linarith only [this, h]
    obtain ⟨hb, hrn⟩ := cmAccB_spec hD hx (by linarith only [h29]) (cmA_val hx (by omega)) hwneg
      hn1 hN0 hN2 (by linarith only [ht1]) ht2
    obtain ⟨e1, e2⟩ := ofNat_w hb
    rw [e1, e2]
    exact ⟨hb, hrn⟩
  rw [ite_eq_right h5]
  have h29 : 1 / 2 ^ 29 ≤ |F32.val x| := by
    have := cm_ge' hx (c := 0x31000000) (by norm_num) (by omega)
    have e : wordAbs32 0x31000000 = 1 / 2 ^ 29 := by unfold wordAbs32; norm_num
    rwa [e] at this
  obtain ⟨fX, vX⟩ := cm_onePlus hx hx1 h29 hx53
  obtain ⟨hb, hrn⟩ := cmAccA_spec hI hDL hD hRn hx hx1 fX vX hn1 hN0 hN2 (by linarith only [ht1])
    ht2
  obtain ⟨e1, e2⟩ := ofNat_w hb
  rw [e1, e2]
  exact ⟨hb, hrn⟩

end Mathri.Compoundn
