/-
The special inputs of the binary64 `gamma_p_inv` and `gamma_q_inv` (`invT_ends`), and which program the others run (`invT_mid`).
-/
module

public import Mathri.Special.GammaIncInv.Spec64
public import Mathri.Special.GammaIncInv.F64.IrC
public import Mathri.Special.GammaInc.F64.Prog
public import Mathri.Special.GammaIncInv.F64.Word
import Mathri.F64.Interval
import Mathri.F64.Word
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Beta (Pos64 Zero64 Neg64)
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F64

private theorem bw (x : Binary64) : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x

/-- The word of `v`, `-0` as `0`. -/
private theorem v0_w (x : Binary64) : (if decide (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x8000000000000000#64) = true then 0#64 else
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = if ExecFloat.Binary.toNatBits x = 2 ^ 63 then 0 else ExecFloat.Binary.toNatBits x := by
  have e : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x8000000000000000#64 ↔ ExecFloat.Binary.toNatBits x = 2 ^ 63 := by
    rw [← BitVec.toNat_inj, bw]; rfl
  by_cases h : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x8000000000000000#64
  · rw [ite_eq_left (decide_eq_true h), ite_eq_left (e.1 h)]; rfl
  · rw [ite_eq_right (by rwa [decide_eq_true_iff]), ite_eq_right fun k => h (e.2 k), bw]

private theorem sub1 (u : BitVec 64) (n : ℕ) (hn : n < 2 ^ 64 - 1) : (u - 1#64).toNat < n ↔ 0 < u.toNat ∧ u.toNat ≤ n := by
  rw [BitVec.toNat_sub]; have := u.isLt; change (2 ^ 64 - 1 + u.toNat) % 2 ^ 64 < n ↔ _
  omega

/-- The ends by the words. -/
private theorem ends_cases (f : Bool) (K : Ker64) (T : Tabs) (c : Bool) {a v : Binary64} {u w : ℕ} (hu : ExecFloat.Binary.toNatBits a = u)
    (hw : (if ExecFloat.Binary.toNatBits v = 2 ^ 63 then 0 else ExecFloat.Binary.toNatBits v) = w) :
    endsT f K T a v (cw32 c) = if u = 0 ∨ 0x7ff0000000000000 ≤ u ∨ 0x3ff0000000000000 < w then d64 9221120237041090560 else if w = 0 then at0D c
      else if w = 0x3ff0000000000000 then at1D c else if u < 0x4710000000000000 then
        bisLT f K T a (pairsT v c).1 (pairsT v c).2.1 (pairsT v c).2.2.1 (pairsT v c).2.2.2.1 else a := by
  have hc : decide (cw32 c = 1#32) = c := by cases c <;> decide
  have h0 := v0_w v
  rw [hw] at h0
  unfold endsT GammaInc.F64.bnd
  dsimp only
  rw [hc]
  generalize (if decide (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) = 0x8000000000000000#64) = true then 0x0#64 else
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)) = m at h0
  have e1 : m = 0#64 ↔ w = 0 := by rw [← BitVec.toNat_inj, h0]; rfl
  have e2 : m = 0x3ff0000000000000#64 ↔ w = 0x3ff0000000000000 := by rw [← BitVec.toNat_inj, h0]; rfl
  have e3 := sub1 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) 0x7fefffffffffffff (by norm_num)
  have e7 := bw a
  rw [hu] at e3 e7
  rw [e7] at e3
  have e4 : (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 := rfl
  have e5 : (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff := rfl
  have e6 : (0x4710000000000000#64).toNat = 0x4710000000000000 := rfl
  have a0 : (if c = true then d64 9218868437227405312 else d64 0) = at0D c := by cases c <;> rfl
  have a1 : (if c = true then d64 0 else d64 9218868437227405312) = at1D c := by cases c <;> rfl
  simp only [e4, e5, e6, h0, hu, e7, e1, e2, decide_eq_true_eq, a0, a1]
  refine if_congr ?_ rfl rfl
  rw [hu] at *
  by_cases h : (BitVec.ofNat 64 u - 1#64).toNat < 0x7fefffffffffffff
  · rw [ite_eq_left h, decide_eq_true_iff]; have := e3.1 h; omega
  · rw [ite_eq_right h]; have := mt e3.2 h; exact ⟨fun _ => by omega, fun _ => rfl⟩

private theorem inv_ends (f : Bool) (K : Ker64) (T : Tabs) (w : BitVec 32) {a v : Binary64}
    (h : ExecFloat.Binary.toNatBits a = 0 ∨ 0x4530000000000000 ≤ ExecFloat.Binary.toNatBits a ∨ ExecFloat.Binary.toNatBits v = 0 ∨
      0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits v) : invT f K T a v w = endsT f K T a v w := by
  have e1 := sub1 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) 0x452fffffffffffff (by norm_num)
  have e2 := sub1 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)) 0x3fefffffffffffff (by norm_num)
  rw [bw] at e1 e2
  unfold invT GammaInc.F64.bnd
  dsimp only
  rw [show (0x452fffffffffffff#64).toNat = 0x452fffffffffffff from rfl, show (0x3fefffffffffffff#64).toNat = 0x3fefffffffffffff from rfl]
  refine ite_eq_right fun k => ?_
  by_cases h1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) - 1#64).toNat < 0x452fffffffffffff
  · rw [ite_eq_left (decide_eq_true h1), decide_eq_true_iff] at k
    have := e1.1 h1; have := e2.1 k; omega
  · rw [ite_eq_right (by rw [decide_eq_true_iff]; exact h1)] at k; exact absurd k Bool.false_ne_true

private theorem w_bad {x : Binary64} (h : ¬ Pos64 x) : ExecFloat.Binary.toNatBits x = 0 ∨ 0x7ff0000000000000 ≤ ExecFloat.Binary.toNatBits x := by
  by_contra k
  exact h (pos_of_word (by omega) (by omega))

private theorem nan_ok : ExecFloat.Binary.isNaN (d64 9221120237041090560 : Binary64) = true := by decide

private theorem v_bad {p : Binary64} (h : ExecFloat.Binary.isNaN p = true ∨ Neg64 p ∨ p = inf64 ∨ Fin64 p ∧ 1 < val p) :
    0x3ff0000000000000 < ExecFloat.Binary.toNatBits p ∧ ExecFloat.Binary.toNatBits p ≠ 2 ^ 63 := by
  rcases h with h | (rfl | ⟨f, h⟩) | rfl | ⟨f, h⟩
  · have := sp64_nan_word h; omega
  · rw [show ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 from sp64_ninf_val]; norm_num
  · obtain ⟨h1, -, -, h4⟩ := val_word_sign p f
    have a : ¬ ExecFloat.Binary.toNatBits p < 2 ^ 63 := fun j => absurd (h1 j) (not_le.2 h)
    have b : ¬ ExecFloat.Binary.toNatBits p % 2 ^ 63 = 0 := fun j => absurd (h4 j) h.ne
    omega
  · rw [show ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 from sp64_inf_val]; norm_num
  · have h0 : Pos64 p := ⟨f, by linarith only [h]⟩
    have h1 : 0 < ExecFloat.Binary.toNatBits p ∧ ExecFloat.Binary.toNatBits p < 0x7ff0000000000000 := word_pos h0.1 h0.2
    refine ⟨?_, by omega⟩
    by_contra k
    have := (wT (w := 0x3ff0000000000000) (q := 1) (by decide +kernel) (by norm_num) h0).2.2 (not_lt.1 k)
    push_cast at this; exact absurd this (not_le.2 h)

theorem invT_ends (f : Bool) (K : Ker64) (T : Tabs) (c : Bool) : Ends64 c fun a p => invT f K T a p (cw32 c) := by
  refine ⟨fun a p h => ?_, fun a p h => ?_, fun a p ha hp => ?_, fun a p ha hp => ?_⟩ <;> dsimp only
  · have := w_bad h
    rw [inv_ends f K T _ (by omega), ends_cases f K T c rfl rfl, ite_eq_left (by omega)]; exact nan_ok
  · have := v_bad h
    rw [inv_ends f K T _ (by omega), ends_cases f K T c rfl rfl, ite_eq_left (by rw [ite_eq_right this.2]; omega)]; exact nan_ok
  · have h1 := sp64_zero hp.1 hp.2
    have h2 := toNatBits_lt64 p
    have h3 : 0 < ExecFloat.Binary.toNatBits a ∧ ExecFloat.Binary.toNatBits a < 0x7ff0000000000000 := word_pos ha.1 ha.2
    have h4 : (if ExecFloat.Binary.toNatBits p = 2 ^ 63 then 0 else ExecFloat.Binary.toNatBits p) = 0 := by split_ifs <;> omega
    rw [inv_ends f K T _ (by omega), ends_cases f K T c rfl h4, ite_eq_right (by omega), ite_eq_left rfl]
  · have h1 : ExecFloat.Binary.toNatBits p = 0x3ff0000000000000 := by rw [hp]; decide +kernel
    have h3 : 0 < ExecFloat.Binary.toNatBits a ∧ ExecFloat.Binary.toNatBits a < 0x7ff0000000000000 := word_pos ha.1 ha.2
    have h4 : (if ExecFloat.Binary.toNatBits p = 2 ^ 63 then 0 else ExecFloat.Binary.toNatBits p) = 0x3ff0000000000000 := by rw [h1]; norm_num
    rw [inv_ends f K T _ (by omega), ends_cases f K T c rfl h4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

/-- What the other arguments run. -/
theorem invT_mid (f : Bool) (K : Ker64) (T : Tabs) (c : Bool) {a v : Binary64} (ha : Pos64 a) (hv : 0 < ExecFloat.Binary.toNatBits v)
    (h1 : ExecFloat.Binary.toNatBits v < 0x3ff0000000000000) :
    invT f K T a v (cw32 c) = if ExecFloat.Binary.toNatBits a < 0x4530000000000000 then coreT f K T a v (cw32 c) else
      if ExecFloat.Binary.toNatBits a < 0x4710000000000000 then
        bisLT f K T a (pairsT v c).1 (pairsT v c).2.1 (pairsT v c).2.2.1 (pairsT v c).2.2.2.1 else a := by
  have h3 : 0 < ExecFloat.Binary.toNatBits a ∧ ExecFloat.Binary.toNatBits a < 0x7ff0000000000000 := word_pos ha.1 ha.2
  by_cases h : ExecFloat.Binary.toNatBits a < 0x4530000000000000
  · rw [ite_eq_left h]
    have e1 := sub1 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) 0x452fffffffffffff (by norm_num)
    have e2 := sub1 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)) 0x3fefffffffffffff (by norm_num)
    rw [bw] at e1 e2
    unfold invT GammaInc.F64.bnd
    dsimp only
    rw [show (0x452fffffffffffff#64).toNat = 0x452fffffffffffff from rfl, show (0x3fefffffffffffff#64).toNat = 0x3fefffffffffffff from rfl]
    exact ite_eq_left (by rw [ite_eq_left (decide_eq_true (e1.2 (by omega)))]; exact decide_eq_true (e2.2 (by omega)))
  · rw [ite_eq_right h, inv_ends f K T _ (by omega), ends_cases f K T c rfl (ite_eq_right (by omega)), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

end Mathri.Special.GammaIncInv.F64
