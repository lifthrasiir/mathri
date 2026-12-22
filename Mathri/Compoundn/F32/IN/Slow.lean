/-
The slow path of `compoundnf_in` (`cmSlowIn`): the word of `Mathri.Pow.InN` for `(1 + x)^n`, on the
arms of `compoundnf_cr`'s slow path (`Mathri.Compoundn.cmSlow`) but `n = 1`, which the core takes:

    x ≥ 2^53, n = -1, or n = -2 below 0x1.6a09e8p74, or n = 2 below 2^64
                           → the cell of `cmBig n x` (`cmCellW`)
    x ≥ 2^53 otherwise     → [0, 2^-149] for n = -2 (`(1 + x)^-2 < 2^-149`), [max, +∞] for n = 2
    |x| < 2^-89            → [1, 1⁺] or [1⁻, 1], by the signs of `x` and `n`  (`cm_tiny_in`)
    otherwise              → the high word of the accurate path, `cmFromTIn` on `cmToff`

`cmSlowIn_spec` proves it where the fast path hands over: `-152 ≤ n·log2 (1 + x) ≤ 128.9`.
-/
module

public import Mathri.Compoundn.F32.CR.Slow
public import Mathri.Compoundn.F32.CR.AccIn
public import Mathri.Compoundn.F32.IN.Tail
import Mathri.Compoundn.F32.CR.BigSpec
import Mathri.Compoundn.F32.CR.Far
import Mathri.Pow.F32.IN.Mag
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow Mathri.Log2
open Mathri.F32 (wordOf wordAbs32 word_cmp32 val_word_sign)

set_option exponentiation.threshold 2000

/-- The slow path of `compoundnf_in`, for `n ≠ 1`. -/
noncomputable def cmSlowIn (D : PAccData) (x : Binary32) (n : BitVec 64) : BitVec 32 :=
  let B := ExecFloat.Binary.toNatBits x
  let a := B % 2 ^ 31
  if 0x5a000000 ≤ B ∧ B < 2 ^ 31 then
    (if n.toInt = -1 ∨ (n.toInt = -2 ∧ B < 0x64b504f4) ∨ (n.toInt = 2 ∧ B < 0x5f800000) then
      cmCellW (cmBig n.toInt x)
    else if n.toInt = -2 then 0#32 else 0x7f800000#32)
  else if a < 0x13000000 then
    (if decide (2 ^ 31 ≤ B) = decide (n.toInt < 0) then 0x3f800000#32 else 0x3f7fffff#32)
  else BitVec.ofNat 32 (cmFromTIn D (cmToff D x n))

/-- A word of `InN` is below `2^32`. -/
theorem inN_lt {m : ℕ} {v : ℝ} (h : InN m v) : m < 2 ^ 32 := by
  obtain ⟨L, H, hL, hc, -⟩ := h
  rcases hc with ⟨-, rfl | ⟨-, rfl⟩⟩ | ⟨-, rfl⟩ <;> omega

/-- `InN` of `BitVec.ofNat 32 m`. -/
theorem inN_ofNat {m : ℕ} {v : ℝ} (h : InN m v) : InN (BitVec.ofNat 32 m).toNat v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (inN_lt h)]; exact h

/-- **`|x| < 2^-89`**: `(1 + x)^n` lies above `1` for `x` and `n` of one sign, below otherwise,
within `2^-24`. -/
theorem cm_tiny_in {x : Binary32} (hx89 : |F32.val x| < 1 / 2 ^ 89) (hx0 : F32.val x ≠ 0) {n : ℤ}
    (hn00 : n ≠ 0) (hn0 : -2 ^ 63 ≤ n) (hn2 : n < 2 ^ 63) {s : Bool}
    (hs : s = true ↔ (F32.val x < 0 ↔ n < 0)) :
    InN (if s then 0x3f800000 else 0x3f7fffff) ((1 + F32.val x) ^ n) := by
  have hp : 0 < 1 + F32.val x := by linarith only [(abs_lt.1 hx89).1]
  have ha := cm_tiny_a hx89 hn0 hn2
  rw [onePlus_zpow_eq_exp hp]
  set l := Real.log (1 + F32.val x) with hld
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  have hup : 0 < (n : ℝ) * l → InN 0x3f800000 (Real.exp ((n : ℝ) * l)) := fun h0 => by
    refine in_up (Real.one_lt_exp_iff.2 h0) ?_
    have hB : Real.exp ((n : ℝ) * l) ≤ Real.exp (1 / 2 ^ 25) := Real.exp_le_exp.2 ha2.le
    have hB' := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2 ^ 25) (by norm_num)
      (by norm_num)
    have c : (1 : ℝ) / (1 - 1 / 2 ^ 25) < 1 + 1 / 2 ^ 23 := by norm_num
    linarith only [hB, hB', c]
  have hdn : (n : ℝ) * l < 0 → InN 0x3f7fffff (Real.exp ((n : ℝ) * l)) := fun h0 => by
    refine in_dn ?_ (Real.exp_lt_one_iff.2 h0)
    have := Real.add_one_le_exp ((n : ℝ) * l)
    linarith only [this, ha1]
  have hl : (0 < l ↔ 0 < F32.val x) ∧ (l < 0 ↔ F32.val x < 0) := by
    constructor
    · constructor
      · intro h; by_contra hc
        have : l ≤ 0 := Real.log_nonpos hp.le (by linarith only [hc, not_lt.1 hc])
        linarith only [this, h]
      · intro h; exact Real.log_pos (by linarith only [h])
    · constructor
      · intro h; by_contra hc
        have : 0 ≤ l := Real.log_nonneg (by linarith only [not_lt.1 hc])
        linarith only [this, h]
      · intro h; exact Real.log_neg hp (by linarith only [h])
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn00
  rcases lt_or_gt_of_ne hx0 with hxn | hxp
  · have hl0 : l < 0 := hl.2.2 hxn
    rcases lt_or_gt_of_ne hn00 with hnn | hnp
    · have h1 : s = true := hs.2 ⟨fun _ => hnn, fun _ => hxn⟩
      have : (n : ℝ) < 0 := by exact_mod_cast hnn
      rw [h1]; exact hup (mul_pos_of_neg_of_neg this hl0)
    · have h1 : s = false := by
        cases hs' : s
        · rfl
        · have := (hs.1 hs').1 hxn; omega
      have : (0 : ℝ) < n := by exact_mod_cast hnp
      rw [h1]; exact hdn (mul_neg_of_pos_of_neg this hl0)
  · have hl0 : 0 < l := hl.1.2 hxp
    rcases lt_or_gt_of_ne hn00 with hnn | hnp
    · have h1 : s = false := by
        cases hs' : s
        · rfl
        · have := (hs.1 hs').2 hnn; linarith only [this, hxp]
      have : (n : ℝ) < 0 := by exact_mod_cast hnn
      rw [h1]; exact hdn (mul_neg_of_neg_of_pos this hl0)
    · have h1 : s = true := hs.2 ⟨fun h => by linarith only [h, hxp], fun h => by omega⟩
      have : (0 : ℝ) < n := by exact_mod_cast hnp
      rw [h1]; exact hup (mul_pos this hl0)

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

/-- `x ≥ 2^53`: `log2 (1 + x) ≥ 53`. -/
private theorem log_ge53 {v : ℝ} (h : 2 ^ 53 ≤ v) : 53 ≤ Real.logb 2 (1 + v) := by
  have hp : (0 : ℝ) < 1 + v := by linarith only [h, show (0 : ℝ) < 2 ^ 53 by positivity]
  rw [Real.le_logb_iff_rpow_le (by norm_num) hp, show (2 : ℝ) ^ (53 : ℝ) = 2 ^ 53 by norm_num]
  linarith only [h]

private theorem wa53 : wordAbs32 0x5a000000 = 2 ^ 53 := by unfold wordAbs32; norm_num
private theorem wa64 : wordAbs32 0x5f800000 = 2 ^ 64 := by unfold wordAbs32; norm_num
private theorem wa89 : wordAbs32 0x13000000 = 1 / 2 ^ 89 := by unfold wordAbs32; norm_num
private theorem wa29 : wordAbs32 0x31000000 = 1 / 2 ^ 29 := by unfold wordAbs32; norm_num
private theorem wa128 : wordAbs32 0x7f800000 = 2 ^ 128 := by unfold wordAbs32; norm_num
private theorem waM : wordAbs32 0x64b504f3 = 0x16a09e6 * 2 ^ 50 := by unfold wordAbs32; norm_num
private theorem waP : wordAbs32 0x64b504f4 = 0x16a09e8 * 2 ^ 50 := by unfold wordAbs32; norm_num

/-- `|x| < c` from the word. -/
private theorem w_lt {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < c) : |F32.val x| < wordAbs32 c :=
  (word_cmp32 hx hc).1 h

/-- `c ≤ |x|` from the word. -/
private theorem w_ge {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : wordAbs32 c ≤ |F32.val x| := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact ((word_cmp32 hx hc).2.2 h).le
  · exact ((word_cmp32 hx hc).2.1 h.symm).ge

/-- `|x| ≤ c` from the word. -/
private theorem w_le {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ c) : |F32.val x| ≤ wordAbs32 c := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact ((word_cmp32 hx hc).1 h).le
  · exact ((word_cmp32 hx hc).2.1 h).le

/-- **The big arm**, `x ≥ 2^53`, `n ∈ {-1, -2, 2}`. -/
private theorem cm_big_in {x : Binary32} (hx : F32.Fin32 x) (h53 : (2 : ℝ) ^ 53 ≤ F32.val x)
    (hB : ExecFloat.Binary.toNatBits x < 2 ^ 31) {n : ℤ} (hn : n = -1 ∨ n = -2 ∨ n = 2) :
    InN (if n = -1 ∨ (n = -2 ∧ ExecFloat.Binary.toNatBits x < 0x64b504f4) ∨
        (n = 2 ∧ ExecFloat.Binary.toNatBits x < 0x5f800000) then cmCellW (cmBig n x)
      else if n = -2 then 0#32 else 0x7f800000#32).toNat ((1 + F32.val x) ^ n) := by
  set B := ExecFloat.Binary.toNatBits x with hBd
  have hxs : 0 ≤ F32.val x := (val_word_sign x hx).1 hB
  have hBm : B % 2 ^ 31 = B := Nat.mod_eq_of_lt hB
  have hpos : 0 < 1 + F32.val x := by linarith only [hxs]
  have hmax : F32.val x < 2 ^ 128 := by
    have := w_lt hx (c := 0x7f800000) (by norm_num) (F32.word_fin hx)
    rw [wa128, abs_of_nonneg hxs] at this; exact this
  rcases hn with rfl | rfl | rfl
  · rw [ite_eq_left (.inl rfl)]
    refine cmCellW_spec (cmBig_cell hx h53 (.inl rfl)) ?_
    rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num, one_div,
      show (1 + F32.val x) ^ (-1 : ℤ) = (1 + F32.val x)⁻¹ from zpow_neg_one _]
    exact inv_anti₀ hpos (by linarith only [hmax])
  · by_cases hc : B < 0x64b504f4
    · rw [ite_eq_left (.inr (.inl ⟨rfl, hc⟩))]
      refine cmCellW_spec (cmBig_cell hx h53 (.inr (.inl rfl))) ?_
      have hle := w_le hx (c := 0x64b504f3) (by norm_num) (by omega)
      rw [waM, abs_of_nonneg hxs] at hle
      have hsq : (1 + F32.val x) ^ 2 ≤ 2 ^ 149 := by
        have h1 : 1 + F32.val x ≤ 0x16a09e6 * 2 ^ 50 + 1 := by linarith only [hle]
        calc (1 + F32.val x) ^ 2 ≤ (0x16a09e6 * 2 ^ 50 + 1) ^ 2 :=
              pow_le_pow_left₀ hpos.le h1 2
          _ ≤ 2 ^ 149 := by norm_num
      rw [show (2 : ℝ) ^ (-149 : ℤ) = (2 ^ 149)⁻¹ by norm_num,
        show (1 + F32.val x) ^ (-2 : ℤ) = ((1 + F32.val x) ^ 2)⁻¹ by
          rw [zpow_neg]; norm_cast]
      exact inv_anti₀ (by positivity) hsq
    · rw [ite_eq_right (by rintro (h | ⟨-, h⟩ | ⟨h, -⟩) <;> omega), ite_eq_left rfl]
      have hge := w_ge hx (c := 0x64b504f4) (by norm_num) (by omega)
      rw [waP, abs_of_nonneg hxs] at hge
      have hv0 : 0 < (1 + F32.val x) ^ (-2 : ℤ) := zpow_pos hpos _
      refine in_zero hv0 ?_
      have hsq : 2 ^ 149 < (1 + F32.val x) ^ 2 := by
        have h1 : 0x16a09e8 * 2 ^ 50 ≤ 1 + F32.val x := by linarith only [hge]
        calc (2 : ℝ) ^ 149 < (0x16a09e8 * 2 ^ 50) ^ 2 := by norm_num
          _ ≤ (1 + F32.val x) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      rw [show (1 + F32.val x) ^ (-2 : ℤ) = ((1 + F32.val x) ^ 2)⁻¹ by
          rw [zpow_neg]; norm_cast, one_div]
      exact inv_strictAnti₀ (by positivity) hsq
  · by_cases hc : B < 0x5f800000
    · rw [ite_eq_left (.inr (.inr ⟨rfl, hc⟩))]
      have h64 : F32.val x < 2 ^ 64 := by
        have := w_lt hx (c := 0x5f800000) (by norm_num) (by omega)
        rw [wa64, abs_of_nonneg hxs] at this; exact this
      refine cmCellW_spec (cmBig_cell hx h53 (.inr (.inr ⟨rfl, h64⟩))) ?_
      have h1 : (1 : ℝ) ≤ (1 + F32.val x) ^ (2 : ℤ) :=
        one_le_zpow₀ (by linarith only [hxs]) (by norm_num)
      exact le_trans (by norm_num) h1
    · rw [ite_eq_right (by rintro (h | ⟨h, -⟩ | ⟨-, h⟩) <;> omega),
        ite_eq_right (by omega)]
      have hge := w_ge hx (c := 0x5f800000) (by norm_num) (by omega)
      rw [wa64, abs_of_nonneg hxs] at hge
      refine in_inf ?_
      have : (2 : ℝ) ^ 64 * 2 ^ 64 ≤ (1 + F32.val x) * (1 + F32.val x) :=
        mul_le_mul (by linarith only [hge]) (by linarith only [hge]) (by positivity) hpos.le
      rw [show (1 + F32.val x) ^ (2 : ℤ) = (1 + F32.val x) * (1 + F32.val x) by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, sq]]
      linarith only [this]

/-- **The slow path of `compoundnf_in`**: a word of `InN` for `(1 + x)^n`, `n ≠ 1`, where
`-152 ≤ n·log2 (1 + x) ≤ 128.9`. -/
theorem cmSlowIn_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary32} {n : BitVec 64} (hd : CompoundnDom32 x n) (h1 : n ≠ 1#64)
    (ht1 : -152 ≤ (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x))
    (ht2 : (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x) ≤ 1289 / 10) :
    InN (cmSlowIn D x n).toNat ((1 + F32.val x) ^ n.toInt) := by
  obtain ⟨hx, hx1, hx0, hn0⟩ := hd
  have hN0 : -2 ^ 63 ≤ n.toInt := by have := n.le_toInt; simpa using this
  have hN2 : n.toInt < 2 ^ 63 := by have := n.toInt_lt; simpa using this
  have hNz : n.toInt ≠ 0 := fun h => hn0 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hn1 : n.toInt ≠ 1 := fun h => h1 (BitVec.eq_of_toInt_eq (by rw [h]; decide))
  set B := ExecFloat.Binary.toNatBits x with hB
  have hBl := F32.bits32_lt x
  unfold cmSlowIn
  dsimp only
  rw [← hB]
  by_cases h2 : 0x5a000000 ≤ B ∧ B < 2 ^ 31
  · rw [ite_eq_left h2]
    have hxs : 0 ≤ F32.val x := (val_word_sign x hx).1 h2.2
    have h53 : (2 : ℝ) ^ 53 ≤ F32.val x := by
      have := w_ge hx (c := 0x5a000000) (by norm_num) (by omega)
      rwa [abs_of_nonneg hxs, wa53] at this
    exact cm_big_in hx h53 h2.2 (big_n (log_ge53 h53) hNz hn1 ht1 ht2)
  rw [ite_eq_right h2]
  by_cases h4 : B % 2 ^ 31 < 0x13000000
  · rw [ite_eq_left h4]
    have h89 := w_lt hx (by norm_num) h4
    rw [wa89] at h89
    have hs : (decide (2 ^ 31 ≤ B) = decide (n.toInt < 0)) ↔ (F32.val x < 0 ↔ n.toInt < 0) := by
      have hw : 2 ^ 31 ≤ B ↔ F32.val x < 0 := by
        constructor
        · intro h; exact lt_of_le_of_ne ((val_word_sign x hx).2.1 h) hx0
        · intro h; by_contra hc
          have := (val_word_sign x hx).1 (by omega); linarith only [this, h]
      rw [← hw]
      constructor
      · intro h; exact decide_eq_decide.1 h
      · intro h; exact decide_eq_decide.2 h
    have := cm_tiny_in h89 hx0 hNz hN0 hN2
      (s := decide (decide (2 ^ 31 ≤ B) = decide (n.toInt < 0))) (by rw [decide_eq_true_iff]; exact hs)
    by_cases hc : decide (2 ^ 31 ≤ B) = decide (n.toInt < 0)
    · rw [ite_eq_left hc]; rw [decide_eq_true hc] at this; exact this
    · rw [ite_eq_right hc]; rw [decide_eq_false hc] at this; exact this
  rw [ite_eq_right h4]
  apply inN_ofNat
  have h89 : 1 / 2 ^ 89 ≤ |F32.val x| := by
    have := w_ge hx (c := 0x13000000) (by norm_num) (by omega); rwa [wa89] at this
  unfold cmToff
  dsimp only
  rw [← hB]
  by_cases h5 : B % 2 ^ 31 < 0x31000000
  · rw [ite_eq_left h5]
    have h29 := w_lt hx (by norm_num) h5
    rw [wa29] at h29
    have hwneg : decide (2 ^ 31 ≤ B) = true ↔ F32.val x < 0 := by
      rw [decide_eq_true_iff]
      constructor
      · intro h; exact lt_of_le_of_ne ((val_word_sign x hx).2.1 h) hx0
      · intro h; by_contra hc
        have := (val_word_sign x hx).1 (by omega); linarith only [this, h]
    exact cmAccB_in hD hx h89 (by linarith only [h29]) (cmA_val hx (by omega)) hwneg hn1 hNz hN0
      hN2 (by linarith only [ht1]) ht2
  rw [ite_eq_right h5]
  have h29 : 1 / 2 ^ 29 ≤ |F32.val x| := by
    have := w_ge hx (c := 0x31000000) (by norm_num) (by omega); rwa [wa29] at this
  have hx53 : F32.val x < 2 ^ 53 := by
    by_cases hs : B < 2 ^ 31
    · have := w_lt hx (c := 0x5a000000) (by norm_num) (by omega)
      rw [wa53] at this
      linarith only [this, le_abs_self (F32.val x)]
    · have := (val_word_sign x hx).2.1 (by omega)
      linarith only [this, show (0 : ℝ) < 2 ^ 53 by positivity]
  obtain ⟨fX, vX⟩ := cm_onePlus hx hx1 h29 hx53
  exact cmAccA_in hI hDL hD hRn hx hx1 h89 fX vX hn1 hNz hN0 hN2 (by linarith only [ht1]) ht2

end Mathri.Compoundn
