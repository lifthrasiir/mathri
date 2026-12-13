/-
**The exact path of the correctly rounded binary64 `pow` takes every midpoint** (`px_mid`): for
finite `x > 0` and finite `y ≠ 0`, where `x^y` is a midpoint of binary64, its test `pxOK` passes.
`x = mx·2^(ex-1075)` and `|y| = N/2^k` from the stripped words, then the number theory of
`Mathri.Pow.px_mid_pos` and `px_mid_neg`, then the checks (`px_midA`, `px_midB`).
-/
module

import Mathri.Pow.F64.CR.MidReal
public import Mathri.Pow.F64.CR.MidWord
public import Mathri.Pow.F64.CR.TMD
public import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.IR.LinWord
import Mathri.Pow.F64.CR.ExactSpec
public import Mathri.Pow.F64.Fn
import Mathri.Pow.F64.P0.Spec

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (bv_shr)

set_option exponentiation.threshold 2000

private theorem pxStripW_zero : ∀ (ss : List ℕ) (e : BitVec 64), (pxStripW ss 0#64 e).1 = 0#64
  | [], _ => rfl
  | s :: ss, e => by
    unfold pxStripW
    have : (0#64 : BitVec 64) &&& pxMask s = 0#64 := by simp
    simp only [this, decide_true, ite_true]
    rw [show (0#64 : BitVec 64) >>> s = 0#64 by simp]
    exact pxStripW_zero ss _

/-- A nonzero stripped significand is odd. -/
private theorem pxStripW_odd_of_ne {m e : BitVec 64} (h : (pxStripW pxShifts m e).1.toNat ≠ 0) :
    (pxStripW pxShifts m e).1.toNat % 2 = 1 := by
  refine pxStrip_odd e fun h0 => h ?_
  rw [show m = 0#64 from BitVec.eq_of_toNat_eq h0, pxStripW_zero]; rfl

/-- `k` of `|y| = N/2^k`. -/
def pxK (ey : ℕ) : ℕ := if ey < 1075 then 1075 - ey else 0

/-- `N` of `|y| = N/2^k`. -/
def pxN (my ey : ℕ) : ℕ := if ey < 1075 then my else my * 2 ^ (ey - 1075)

private theorem pxKN_shape (my ey : ℕ) :
    (ey < 1075 ∧ pxK ey = 1075 - ey ∧ pxN my ey = my) ∨
      (1075 ≤ ey ∧ pxK ey = 0 ∧ pxN my ey = my * 2 ^ (ey - 1075)) := by
  unfold pxK pxN
  by_cases h : ey < 1075
  · left; simp [h]
  · right; simp [h]; omega

private theorem pxKN_real (my ey : ℕ) :
    (my : ℝ) * (2 : ℝ) ^ ((ey : ℤ) - 1075) = (pxN my ey : ℝ) / 2 ^ pxK ey := by
  rcases pxKN_shape my ey with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h2, h3, show ((ey : ℤ) - 1075) = -((1075 - ey : ℕ) : ℤ) by push_cast [h1.le]; ring,
      zpow_neg, zpow_natCast, div_eq_mul_inv]
  · rw [h2, h3, show ((ey : ℤ) - 1075) = ((ey - 1075 : ℕ) : ℤ) by push_cast [h1]; ring, zpow_natCast]
    push_cast; ring

private theorem pxKN_cop {my ey : ℕ} (hmy : my % 2 = 1) : (pxN my ey).Coprime (2 ^ pxK ey) := by
  rcases pxKN_shape my ey with ⟨-, -, h3⟩ | ⟨-, h2, -⟩
  · rw [h3]; exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 (Nat.odd_iff.2 hmy))
  · rw [h2]; exact Nat.coprime_one_right _

set_option maxRecDepth 100000 in
/-- **The exact path takes every midpoint**: where `x^y` is a midpoint, `pxOK` passes. -/
theorem px_mid {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax))
    (fy : Fin64 y) (hy0 : val y ≠ 0) (hmid : IsMid64 (val (ofW64 ax) ^ val y)) :
    pxOK ax y = true := by
  have hxw : ExecFloat.Binary.toNatBits (ofW64 ax) = ax.toNat := toNatBits_ofW64 ax
  have hax63 : ax.toNat < 2 ^ 63 := by
    have := (val_word_sign (ofW64 ax) hx).2.1
    rw [hxw] at this
    by_contra h; push Not at h; linarith only [this h, hpos]
  set wy := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) with hwyd
  have hwy : wy.toNat = ExecFloat.Binary.toNatBits y := Mathri.F64.word64_toNat y
  obtain ⟨hxv, -⟩ := px_word (ofW64 ax) hx
  rw [hxw, abs_of_pos hpos] at hxv
  obtain ⟨hyv, hys⟩ := px_word y fy
  rw [← hwy] at hyv hys
  have hyneg : 2 ^ 63 ≤ wy.toNat → val y ≤ 0 := by
    rw [hwy]; exact (val_word_sign y fy).2.1
  obtain ⟨X1, X2, X3⟩ := pxXS_spec hax63
  obtain ⟨Y1, Y2, Y3⟩ := pxYS_spec wy
  -- the significands are odd
  have hMx : pxMn ax.toNat ≠ 0 := by
    intro h; rw [h] at hxv; simp at hxv; linarith only [hxv, hpos]
  have hMy : pxMn wy.toNat ≠ 0 := by
    intro h; rw [h] at hyv; simp at hyv; exact hy0 hyv
  have hmxo : (pxXS ax).1.toNat % 2 = 1 := pxStripW_odd_of_ne fun h => by
    have : (pxXS ax).1.toNat = 0 := h
    rw [this, zero_mul] at X1; exact hMx (by simpa using X1.symm)
  have hmyo : (pxYS wy).1.toNat % 2 = 1 := pxStripW_odd_of_ne fun h => by
    have : (pxYS wy).1.toNat = 0 := h
    rw [this, zero_mul] at Y1; exact hMy (by simpa using Y1.symm)
  have hEx : 1 ≤ pxEn ax.toNat := by unfold pxEn; split_ifs <;> omega
  have hexlo : (pxXS ax).1.toNat = 1 → 1 ≤ (pxXS ax).2.toNat := by
    intro h1
    rw [h1, one_mul] at X1
    have : 2 ^ 1 ≤ 2 ^ (pxXS ax).2.toNat := by
      rw [X1]
      exact le_trans (Nat.pow_le_pow_right (by norm_num) hEx) (Nat.le_mul_of_pos_left _ (by omega))
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  rw [← px_real X1] at hxv
  rw [← px_real Y1] at hyv
  have hsy : (wy >>> 63).toNat = wy.toNat / 2 ^ 63 := bv_shr wy 63
  have hwlt : wy.toNat < 2 ^ 64 := wy.isLt
  dsimp only [pxOK]
  rw [← hwyd]
  generalize pxXS ax = X at *
  generalize pxYS wy = Y at *
  obtain ⟨mx, ex⟩ := X
  obtain ⟨my, ey⟩ := Y
  simp only at X2 X3 Y2 hxv hyv hmxo hmyo hexlo ⊢
  rw [pxKN_real] at hyv
  have hshape := pxKN_shape my.toNat ey.toNat
  have hcop := pxKN_cop (ey := ey.toNat) hmyo
  generalize pxK ey.toNat = k at *
  generalize pxN my.toNat ey.toNat = N at *
  generalize val (ofW64 ax) = xv at *
  generalize val y = yv at *
  obtain ⟨P, eb, hP, heb, hn, hm⟩ := hmid
  have hMo : (2 * P + 1) % 2 = 1 := by omega
  have hxv' : xv = (mx.toNat : ℝ) * 2 ^ ((ex.toNat : ℤ) - 1075) := hxv
  have hN1 : 1 ≤ N := by
    rcases hshape with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · omega
    · rw [h]; exact Nat.mul_pos (by omega) (by positivity)
  -- `P = 0`, `eb = 0` where `x^y = 2^f`
  have hP0 : 2 * P + 1 = 1 → (eb : ℤ) - 1075 = -1075 := by
    intro h; have : P = 0 := by omega
    subst this; rcases hn with h | h
    · omega
    · rw [h]; norm_num
  by_cases hs : wy.toNat < 2 ^ 63
  · -- `y > 0`
    have hs0 : wy >>> 63 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hsy]; simp; omega)
    rw [abs_of_nonneg (hys hs)] at hyv
    obtain ⟨r, hr1, hr2, hd⟩ := px_mid_pos hxv' hyv hmxo hMo hcop hm
    rw [hs0]
    by_cases h1 : mx = 1#64
    · simp only [h1, decide_true, ite_true]
      have hmx1 : mx.toNat = 1 := by rw [h1]; rfl
      have hr : r = 1 := by
        rw [hmx1] at hr1
        exact ((pow_eq_one_iff.1 hr1.symm).resolve_right (by positivity))
      rw [hr, one_pow] at hr2
      rw [hP0 hr2] at hd
      exact px_midA (hexlo hmx1) X2 hmyo hshape (Or.inl ⟨rfl, by rw [hd]; ring⟩)
    · simp only [h1, decide_false, Bool.false_eq_true, ite_false]
      have hmx1 : mx.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      exact px_midB hmx1 hmxo X3 X2 hmyo hshape hr1 hr2 hd hP heb hn
  · -- `y < 0`
    have hs1 : wy >>> 63 = 1#64 := BitVec.eq_of_toNat_eq (by rw [hsy]; simp; omega)
    have hyn : yv < 0 := lt_of_le_of_ne (hyneg (by omega)) hy0
    rw [abs_of_neg hyn] at hyv
    obtain ⟨hmx1, hM1, hd⟩ := px_mid_neg hxv' (by rw [← hyv]; ring) hN1 hmxo hMo hm
    rw [hP0 hM1] at hd
    have h1 : mx = 1#64 := BitVec.eq_of_toNat_eq (by rw [hmx1]; rfl)
    rw [hs1]
    simp only [h1, decide_true, ite_true]
    exact px_midA (hexlo hmx1) X2 hmyo hshape (Or.inr ⟨rfl, by rw [hd]; ring⟩)

end Mathri.Pow
