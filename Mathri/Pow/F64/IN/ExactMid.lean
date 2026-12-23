/-
**The exact check of `pow_in` passes on every binary64 value** (`pxv_complete`): where `x^y` is the
binary64 `z` the accurate path named, `pxvOK` passes. The number theory is that of `pow_cr`'s exact
path (`Mathri.Pow.px_mid_pos`, `px_mid_neg`), with `x^y = mz·2^(ez-1075)`; the case `mx = 1` is
`pxvA`, the general case `px_midW`.
-/
module

public import Mathri.Pow.F64.IN.Exact
public import Mathri.Pow.F64.Fn
import Mathri.Pow.F64.CR.Mid
import Mathri.Pow.F64.CR.MidReal
import Mathri.Pow.F64.CR.MidWord
import Mathri.Pow.F64.CR.ExactSound
import Mathri.Pow.F64.CR.ExactSpec
import Mathri.Pow.F64.P0.Spec
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.IR.LinWord

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (bv_shr)

set_option exponentiation.threshold 2200

/-- A positive finite binary64, stripped: `mz·2^(ez-1075)` with `mz` odd and at most `2^53`. -/
private theorem pxv_strip {w : BitVec 64} (hf : Fin64 (ofW64 w)) (hw : w.toNat < 2 ^ 63)
    (hpos : 0 < val (ofW64 w)) :
    val (ofW64 w) = ((pxXS w).1.toNat : ℝ) * 2 ^ (((pxXS w).2.toNat : ℤ) - 1075) ∧
      (pxXS w).1.toNat % 2 = 1 ∧ (pxXS w).1.toNat ≤ 2 ^ 53 ∧ (pxXS w).2.toNat ≤ 2110 ∧
      ((pxXS w).1.toNat = 1 → 1 ≤ (pxXS w).2.toNat ∧ (pxXS w).2.toNat ≤ 2098) := by
  have hb : ExecFloat.Binary.toNatBits (ofW64 w) = w.toNat := toNatBits_ofW64 w
  have hE : w.toNat / 2 ^ 52 % 2048 ≠ 2047 := by
    have := (Mathri.F64.fin_iff_word64 _).1 hf
    rwa [hb] at this
  obtain ⟨hv, -⟩ := px_word (ofW64 w) hf
  rw [hb, abs_of_pos hpos] at hv
  obtain ⟨X1, X2, X3⟩ := pxXS_spec hw
  have hM : pxMn w.toNat ≠ 0 := by
    intro h; rw [h] at hv; simp at hv; linarith only [hv, hpos]
  have hodd : (pxXS w).1.toNat % 2 = 1 := pxStripW_odd_of_ne fun h => by
    have : (pxXS w).1.toNat = 0 := h
    rw [this, zero_mul] at X1; exact hM (by simpa using X1.symm)
  refine ⟨by rw [hv, px_real X1], hodd, X3, X2, fun h1 => ?_⟩
  rw [h1, one_mul] at X1
  have hEn : 1 ≤ pxEn w.toNat ∧ pxEn w.toNat ≤ 2046 := by
    unfold pxEn
    have := Nat.mod_lt (w.toNat / 2 ^ 52) (show 0 < 2048 by norm_num)
    split_ifs <;> omega
  have hMlt : pxMn w.toNat < 2 ^ 53 := by
    unfold pxMn
    have := Nat.mod_lt w.toNat (show 0 < 2 ^ 52 by positivity)
    split_ifs <;> omega
  constructor
  · have : 2 ^ 1 ≤ 2 ^ (pxXS w).2.toNat := by
      rw [X1]
      exact le_trans (Nat.pow_le_pow_right (by norm_num) hEn.1)
        (Nat.le_mul_of_pos_left _ (by omega))
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  · have : 2 ^ (pxXS w).2.toNat < 2 ^ (53 + 2046) := by
      rw [X1, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_le hMlt (Nat.pow_le_pow_right (by norm_num) hEn.2)
        (by positivity)
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    omega

/-- **`mx = 1`**: `x = 2^d`, `y = ±N/2^k` and `x^y = 2^f` with `d·(±N) = f·2^k`
pass `pxvOKA`. -/
private theorem pxvA {ex my ey sy ez : BitVec 64} {k N : ℕ} (hex1 : 1 ≤ ex.toNat)
    (hex : ex.toNat ≤ 2098) (hez1 : 1 ≤ ez.toNat) (hez : ez.toNat ≤ 2098) (hN1 : 1 ≤ N)
    (hmy : my.toNat % 2 = 1)
    (hshape : (ey.toNat < 1075 ∧ k = 1075 - ey.toNat ∧ N = my.toNat) ∨
      (1075 ≤ ey.toNat ∧ k = 0 ∧ N = my.toNat * 2 ^ (ey.toNat - 1075)))
    (hsy : (sy = 0#64 ∧ ((ex.toNat : ℤ) - 1075) * N = ((ez.toNat : ℤ) - 1075) * 2 ^ k) ∨
      (sy = 1#64 ∧ ((ex.toNat : ℤ) - 1075) * N = -(((ez.toNat : ℤ) - 1075) * 2 ^ k))) :
    pxvOKA sy ey my ex 1#64 ez = true := by
  unfold pxvOKA
  simp only [decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hx1 : ex.toNat = 1075
  · left
    have hez' : ez.toNat = 1075 := by
      have h0 : ((ez.toNat : ℤ) - 1075) * 2 ^ k = 0 := by
        rcases hsy with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [hx1] at h <;> simp at h <;> simp [h]
      rcases mul_eq_zero.1 h0 with h | h
      · omega
      · exact absurd h (by positivity)
    exact ⟨BitVec.eq_of_toNat_eq (by rw [hx1]; rfl), BitVec.eq_of_toNat_eq (by rw [hez']; rfl)⟩
  right
  -- `D = |ex - 1075|`, `F = |ez - 1075|`, `D·N = F·2^k`
  set D := (pxD ex).toNat with hDd
  set F := ((ez.toNat : ℤ) - 1075).natAbs with hFd
  have hDv : D = ((ex.toNat : ℤ) - 1075).natAbs := by
    rw [hDd]; unfold pxD
    by_cases h : ex.toNat < 1075
    · rw [ite_eq_left (by simpa using h), bv_rsub_small (by norm_num) h.le]; omega
    · rw [ite_eq_right (by simpa using h), bv_sub_small (by norm_num) (by omega)]; omega
  have hD : D * N = F * 2 ^ k := by
    have h2 : ((2 : ℤ) ^ k).natAbs = 2 ^ k := by rw [Int.natAbs_pow]; rfl
    rw [hDv, hFd, ← Int.natAbs_natCast N, ← h2, ← Int.natAbs_mul, ← Int.natAbs_mul]
    rcases hsy with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    rw [Int.natAbs_neg]
  have hD0 : 0 < D := by omega
  have hD1 : D ≤ 1074 := by omega
  have hF1 : F ≤ 1074 := by omega
  -- `2^k ∣ D`, `k ≤ 10`, `N ≤ 1074`
  have hdvd : 2 ^ k ∣ D := by
    rcases hshape with ⟨-, -, h⟩ | ⟨-, h, -⟩
    · have hc : Nat.Coprime (2 ^ k) N := by
        rw [h]; exact Nat.Coprime.pow_left k (Nat.coprime_two_left.2 (Nat.odd_iff.2 hmy))
      exact hc.dvd_of_dvd_mul_right ⟨F, by rw [hD, mul_comm]⟩
    · rw [h]; exact one_dvd _
  have hk10 : k ≤ 10 := by
    by_contra h
    have : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.le_of_dvd hD0 hdvd
    omega
  obtain ⟨D', hD'⟩ := hdvd
  have hq : D / 2 ^ k = D' := by rw [hD', Nat.mul_div_cancel_left _ (by positivity)]
  have hND : D' * N = F := by
    rw [hD', mul_assoc, mul_comm F] at hD
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k) hD
  have hD'1 : 1 ≤ D' := by
    rcases Nat.eq_zero_or_pos D' with h | h
    · rw [h, mul_zero] at hD'; omega
    · exact h
  have hNF : N ≤ 1074 := le_trans (by rw [← hND]; exact Nat.le_mul_of_pos_left _ hD'1) hF1
  have hmyN : my.toNat ≤ N := by
    rcases hshape with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · omega
    · rw [h]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hD'le : D' ≤ 1074 := by
    have : D' ≤ 2 ^ k * D' := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have h2k : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hk10
  -- the words `k` and `N`
  have hkn : (if ey.toNat < 1075 then decide ((1075#64 - ey).toNat < 11)
        else decide ((ey - 1075#64).toNat < 11)) = true ∧
      (pxvK ey).toNat = k ∧ (pxvN ey my).toNat = N := by
    unfold pxvK pxvN
    rcases hshape with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hk' : (1075#64 - ey).toNat = k := by rw [bv_rsub_small (by norm_num) h1.le, h2]
      simp only [h1, decide_true, ite_true, hk', decide_eq_true_eq]
      exact ⟨by omega, trivial, h3.symm⟩
    · have hsh : (ey - 1075#64).toNat = ey.toNat - 1075 := bv_sub_small (by norm_num) h1
      have hj : 2 ^ (ey.toNat - 1075) ≤ N := by
        rw [h3]; exact Nat.le_mul_of_pos_left _ (by omega)
      have hj10 : ey.toNat - 1075 ≤ 10 := by
        by_contra h
        have : 2 ^ 11 ≤ 2 ^ (ey.toNat - 1075) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hnlt : ¬ ey.toNat < 1075 := by omega
      simp only [hnlt, decide_false, Bool.false_eq_true, ite_false, hsh, decide_eq_true_eq]
      refine ⟨by omega, by rw [h2]; rfl, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega : ey.toNat - 1075 < 64), bv_shl_small (by rw [← h3]; omega),
        h3]
  obtain ⟨hk, hkv, hNv⟩ := hkn
  have hkm : (pxvK ey).toNat % 64 = k := by rw [hkv]; exact Nat.mod_eq_of_lt (by omega)
  have hsh : (pxD ex >>> k).toNat = D' := by rw [bv_shr, ← hDd, hq]
  have hP : (pxvP ey my ex).toNat = F := by
    unfold pxvP
    have : D' * N ≤ 1074 * 1074 := Nat.mul_le_mul hD'le hNF
    rw [hkm, bv_mul_small (by rw [hsh, hNv]; omega), hsh, hNv, hND]
  refine ⟨hk, by omega, ?_, ?_⟩
  · rw [hkm]
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_small (by rw [hsh]; exact lt_of_le_of_lt (Nat.mul_le_mul hD'le h2k) (by norm_num)),
      hsh, ← hDd, hD', mul_comm]
  · -- the sign of `ez - 1075`
    have h2 : (0 : ℤ) < 2 ^ k := by positivity
    have hN0 : (0 : ℤ) < N := by exact_mod_cast hN1
    have plus : ((ez.toNat : ℤ) - 1075 < 0) → ez + pxvP ey my ex = 1075#64 := fun h => by
      apply BitVec.eq_of_toNat_eq
      rw [bv_add_small (by rw [hP]; omega), hP, show (1075#64).toNat = 1075 from rfl]
      omega
    have minus : (0 ≤ (ez.toNat : ℤ) - 1075) → ez = 1075#64 + pxvP ey my ex := fun h => by
      have h5 : (1075#64).toNat = 1075 := rfl
      apply BitVec.eq_of_toNat_eq
      rw [bv_add_small (by rw [hP, h5]; omega), hP, h5]
      omega
    have neg : (ex.toNat : ℤ) - 1075 < 0 → ((ex.toNat : ℤ) - 1075) * N < 0 :=
      fun h => mul_neg_of_neg_of_pos h hN0
    have pos : 0 < (ex.toNat : ℤ) - 1075 → 0 < ((ex.toNat : ℤ) - 1075) * N :=
      fun h => mul_pos h hN0
    have fneg : (ez.toNat : ℤ) - 1075 < 0 ↔ ((ez.toNat : ℤ) - 1075) * 2 ^ k < 0 :=
      ⟨fun h => mul_neg_of_neg_of_pos h h2, fun h => neg_of_mul_neg_left h h2.le⟩
    have fpos : 0 < (ez.toNat : ℤ) - 1075 ↔ 0 < ((ez.toNat : ℤ) - 1075) * 2 ^ k :=
      (mul_pos_iff_of_pos_right h2).symm
    by_cases hlt : ex.toNat < 1075
    · have hn := neg (by omega)
      rcases hsy with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · simp only [hlt, ite_true]
        rw [ite_eq_left (by decide), decide_eq_true_eq]
        exact plus (fneg.2 (by omega))
      · simp only [hlt, ite_true]
        rw [ite_eq_right (by decide), decide_eq_true_eq]
        exact minus (fpos.2 (by omega)).le
    · have hp := pos (by omega)
      rcases hsy with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · simp only [hlt, ite_false]
        rw [ite_eq_right (by decide), decide_eq_true_eq]
        exact minus (fpos.2 (by omega)).le
      · simp only [hlt, ite_false]
        rw [ite_eq_left (by decide), decide_eq_true_eq]
        exact plus (fneg.2 (by omega))

/-- **The general case**: `mx = r^(2^k) ≠ 1`, `y = N/2^k`, `mz = r^N` and
`(ex - 1075)·N = (ez - 1075)·2^k` pass `pxvOKB`. -/
private theorem pxvB {mx ex my ey mz ez : BitVec 64} {r k N : ℕ} (hmx1 : mx.toNat ≠ 1)
    (hmxo : mx.toNat % 2 = 1) (hmx53 : mx.toNat ≤ 2 ^ 53) (hex : ex.toNat ≤ 2110)
    (hmy : my.toNat % 2 = 1)
    (hshape : (ey.toNat < 1075 ∧ k = 1075 - ey.toNat ∧ N = my.toNat) ∨
      (1075 ≤ ey.toNat ∧ k = 0 ∧ N = my.toNat * 2 ^ (ey.toNat - 1075)))
    (hr1 : mx.toNat = r ^ 2 ^ k) (hr2 : mz.toNat = r ^ N) (hmz : mz.toNat ≤ 2 ^ 53)
    (hd : ((ex.toNat : ℤ) - 1075) * N = ((ez.toNat : ℤ) - 1075) * 2 ^ k) :
    pxvOKB 0#64 ey my (pxQ mx ex my ey) mx mz ez = true := by
  obtain ⟨hw, hmv, hABv⟩ :=
    px_midW hmx1 hmxo hmx53 hex hmy hshape hr1 (by rw [← hr2]; omega) hd
  unfold pxvOKB
  refine hw _ ?_
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨BitVec.eq_of_toNat_eq (by rw [hmv, hr2]), BitVec.eq_of_toNat_eq hABv⟩

set_option maxRecDepth 100000 in
/-- **Where `x^y = z`, the test passes.** -/
theorem pxv_complete {ax : BitVec 64} {y : Binary64} {aw : BitVec 64} (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hy0 : val y ≠ 0) (hz : Fin64 (ofW64 (pxvL aw)))
    (heq : val (ofW64 ax) ^ val y = val (ofW64 (pxvL aw))) :
    pxvOK ax y aw = true := by
  have word63 : ∀ w : BitVec 64, Fin64 (ofW64 w) → 0 < val (ofW64 w) → w.toNat < 2 ^ 63 := by
    intro w hf hp
    have := (val_word_sign (ofW64 w) hf).2.1
    rw [toNatBits_ofW64] at this
    by_contra h; push Not at h; linarith only [this h, hp]
  have hzpos : 0 < val (ofW64 (pxvL aw)) := heq ▸ Real.rpow_pos_of_pos hpos _
  obtain ⟨hxv, hmxo, hmx53, hex, hx1⟩ := pxv_strip hx (word63 ax hx hpos) hpos
  obtain ⟨hzv, hmzo, hmz53, -, hz1⟩ := pxv_strip hz (word63 _ hz hzpos) hzpos
  set wy := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) with hwyd
  have hwy : wy.toNat = ExecFloat.Binary.toNatBits y := Mathri.F64.word64_toNat y
  obtain ⟨hyv, hys⟩ := px_word y fy
  rw [← hwy] at hyv hys
  have hyneg : 2 ^ 63 ≤ wy.toNat → val y ≤ 0 := by
    rw [hwy]; exact (val_word_sign y fy).2.1
  obtain ⟨Y1, -, -⟩ := pxYS_spec wy
  have hMy : pxMn wy.toNat ≠ 0 := by
    intro h; rw [h] at hyv; simp at hyv; exact hy0 hyv
  have hmyo : (pxYS wy).1.toNat % 2 = 1 := pxStripW_odd_of_ne fun h => by
    have : (pxYS wy).1.toNat = 0 := h
    rw [this, zero_mul] at Y1; exact hMy (by simpa using Y1.symm)
  rw [← px_real Y1] at hyv
  have hsy : (wy >>> 63).toNat = wy.toNat / 2 ^ 63 := bv_shr wy 63
  have hwlt : wy.toNat < 2 ^ 64 := wy.isLt
  dsimp only [pxvOK]
  rw [← hwyd]
  rw [hzv] at heq
  generalize pxXS ax = X at *
  generalize pxYS wy = Y at *
  generalize pxXS (pxvL aw) = Z at *
  obtain ⟨mx, ex⟩ := X
  obtain ⟨my, ey⟩ := Y
  obtain ⟨mz, ez⟩ := Z
  simp only at hxv hyv hzv hmxo hmx53 hex hx1 hmzo hmz53 hz1 hmyo heq ⊢
  rw [pxKN_real] at hyv
  have hshape := pxKN_shape my.toNat ey.toNat
  have hcop := pxKN_cop (ey := ey.toNat) hmyo
  generalize pxK ey.toNat = k at *
  generalize pxN my.toNat ey.toNat = N at *
  generalize val (ofW64 ax) = xv at *
  generalize val y = yv at *
  have hN1 : 1 ≤ N := by
    rcases hshape with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · omega
    · rw [h]; exact Nat.mul_pos (by omega) (by positivity)
  have one_word : ∀ w : BitVec 64, w.toNat = 1 → w = 1#64 := fun w h =>
    BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  by_cases hs : wy.toNat < 2 ^ 63
  · -- `y > 0`
    have hs0 : wy >>> 63 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hsy]; simp; omega)
    rw [abs_of_nonneg (hys hs)] at hyv
    obtain ⟨r, hr1, hr2, hd⟩ := px_mid_pos hxv hyv hmxo hmzo hcop heq
    rw [hs0]
    by_cases h1 : mx = 1#64
    · simp only [h1, decide_true, ite_true]
      have hmx1 : mx.toNat = 1 := by rw [h1]; rfl
      have hr : r = 1 := by
        rw [hmx1] at hr1
        exact (pow_eq_one_iff.1 hr1.symm).resolve_right (by positivity)
      have hmz1 : mz.toNat = 1 := by rw [hr2, hr, one_pow]
      rw [one_word mz hmz1]
      exact pxvA (hx1 hmx1).1 (hx1 hmx1).2 (hz1 hmz1).1 (hz1 hmz1).2 hN1 hmyo hshape
        (Or.inl ⟨rfl, hd⟩)
    · simp only [h1, decide_false, Bool.false_eq_true, ite_false]
      have hmx1 : mx.toNat ≠ 1 := fun h => h1 (one_word mx h)
      exact pxvB hmx1 hmxo hmx53 hex hmyo hshape hr1 hr2 hmz53 hd
  · -- `y < 0`
    have hs1 : wy >>> 63 = 1#64 := BitVec.eq_of_toNat_eq (by rw [hsy]; simp; omega)
    have hyn : yv < 0 := lt_of_le_of_ne (hyneg (by omega)) hy0
    rw [abs_of_neg hyn] at hyv
    obtain ⟨hmx1, hmz1, hd⟩ := px_mid_neg hxv (by rw [← hyv]; ring) hN1 hmxo hmzo heq
    rw [one_word mx hmx1, one_word mz hmz1, hs1]
    simp only [decide_true, ite_true]
    exact pxvA (hx1 hmx1).1 (hx1 hmx1).2 (hz1 hmz1).1 (hz1 hmz1).2 hN1 hmyo hshape
      (Or.inr ⟨rfl, hd⟩)

end Mathri.Pow
