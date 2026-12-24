/-
The words of the fast path of `mathri_cbrt_cr` with FMA (`Mathri.Cbrt.F64.CR.FastD6`): on the word
`w` of a normal number, with the exponent field `E = 3k + i`, `g = ±G[n]·2^(k - 341)` (`dG_val`) and
`lam` its pair (`dL_eq`).
-/
module

public import Mathri.Cbrt.F64.CR.FastD6
public import Mathri.Cbrt.Dec
import Mathri.Cbrt.F32.Dec
import Mathri.F64.Bits
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.Cbrt Mathri.F64 FloatLib.Floats

private theorem and_mask63 {w : ℕ} (hw : w < 2 ^ 64) :
    (BitVec.ofNat 64 w &&& 0x7fffffffffffffff#64).toNat = w % 2 ^ 63 := by
  rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]

/-- The normal words. -/
theorem dNormal_iff {w : ℕ} (hw : w < 2 ^ 64) :
    dNormal (BitVec.ofNat 64 w) ↔ 2 ^ 52 ≤ w % 2 ^ 63 ∧ w % 2 ^ 63 < 2047 * 2 ^ 52 := by
  unfold dNormal
  rw [BitVec.toNat_sub, and_mask63 hw, show (0x10000000000000#64).toNat = 2 ^ 52 from rfl,
    show (0x7fe0000000000000#64).toNat = 2046 * 2 ^ 52 from rfl]
  omega

private theorem dK_toNat {w : ℕ} (hw : w < 2 ^ 64) :
    (dK (BitVec.ofNat 64 w)).toNat = w % 2 ^ 63 / 2 ^ 52 / 3 := by
  rw [dK, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ushiftRight, and_mask63 hw,
    show (0x5556#64).toNat = 21846 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hE : w % 2 ^ 63 / 2 ^ 52 < 2048 := by omega
  generalize w % 2 ^ 63 / 2 ^ 52 = E at hE ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dN_toNat {w : ℕ} (hw : w < 2 ^ 64) :
    (dN (BitVec.ofNat 64 w)).toNat =
      2 * (128 * (w % 2 ^ 63 / 2 ^ 52 % 3) + w % 2 ^ 52 / 2 ^ 45) := by
  rw [dN, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub,
    BitVec.toNat_mul, dK_toNat hw, idxJ hw, BitVec.toNat_ushiftRight, and_mask63 hw,
    show (3#64).toNat = 3 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

/-- **`lam`.** -/
theorem dL_eq {w : ℕ} (hw : w < 2 ^ 64) (hT : D6Data.T.length = 1024) :
    dL (BitVec.ofNat 64 w) = ExecFloat.Binary.ofNatBits (D6Data.T.getD
      (2 * (128 * (w % 2 ^ 63 / 2 ^ 52 % 3) + w % 2 ^ 52 / 2 ^ 45) + 1) 0).toNat := by
  unfold dL
  rw [hT, BitVec.toNat_setWidth, BitVec.toNat_add, dN_toNat hw, show (1#64).toNat = 1 from rfl]
  congr 4
  omega

/-- **`g`.** -/
theorem dG_val {w : ℕ} (hw : w < 2 ^ 64) (h1 : 2 ^ 52 ≤ w % 2 ^ 63) (h2 : w % 2 ^ 63 < 2047 * 2 ^ 52)
    (hT : D6Data.T.length = 1024) {gw : BitVec 64}
    (hgw : D6Data.T.getD (2 * (128 * (w % 2 ^ 63 / 2 ^ 52 % 3) + w % 2 ^ 52 / 2 ^ 45)) 0 = gw)
    (hg : gw.toNat / 2 ^ 52 = 1023) :
    Fin64 (dG (BitVec.ofNat 64 w)) ∧ val (dG (BitVec.ofNat 64 w)) =
      (if w < 2 ^ 63 then 1 else -1) * (val (ExecFloat.Binary.ofNatBits gw.toNat : Binary64) *
        2 ^ (((w % 2 ^ 63 / 2 ^ 52 / 3 : ℕ) : ℤ) - 341)) := by
  have hgl := gw.isLt
  set k := w % 2 ^ 63 / 2 ^ 52 / 3 with hk
  have hk2 : k ≤ 682 := by omega
  have e : dG (BitVec.ofNat 64 w) = ExecFloat.Binary.ofNatBits
      ((gw.toNat + k * 2 ^ 52 - 341 * 2 ^ 52) + if w < 2 ^ 63 then 0 else 2 ^ 63) := by
    unfold dG
    refine congrArg ExecFloat.Binary.ofNatBits ?_
    have hidx : ((dN (BitVec.ofNat 64 w)).setWidth 32).toNat % D6Data.T.length =
        2 * (128 * (w % 2 ^ 63 / 2 ^ 52 % 3) + w % 2 ^ 52 / 2 ^ 45) := by
      rw [hT, BitVec.toNat_setWidth, dN_toNat hw]; omega
    rw [hidx, hgw, BitVec.toNat_or, F32.signW hw, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_sub, dK_toNat hw, ← hk, show (341#64).toNat = 341 from rfl, Nat.shiftLeft_eq]
    have hsum : (gw.toNat + (2 ^ 64 - 341 + k) % 2 ^ 64 * 2 ^ 52 % 2 ^ 64) % 2 ^ 64 =
        gw.toNat + k * 2 ^ 52 - 341 * 2 ^ 52 := by omega
    rw [hsum]
    split_ifs with hs
    · rw [Nat.or_zero, add_zero]
    · rw [Nat.or_two_pow_eq_add_of_lt (by omega)]
  have hs : (if w < 2 ^ 63 then 0 else 2 ^ 63) = 0 ∨ (if w < 2 ^ 63 then 0 else 2 ^ 63) = 2 ^ 63 := by
    split_ifs
    exacts [.inl rfl, .inr rfl]
  obtain ⟨f, v⟩ := ofWord_val (v := gw.toNat + k * 2 ^ 52 - 341 * 2 ^ 52) (by omega) (by omega)
    (by omega) hs
  rw [e]
  refine ⟨f, ?_⟩
  have hσ : (if (if w < 2 ^ 63 then 0 else 2 ^ 63) = 0 then (1 : ℝ) else -1) =
      if w < 2 ^ 63 then 1 else -1 := by
    by_cases h : w < 2 ^ 63
    · rw [ite_eq_left h, ite_eq_left rfl, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right (by norm_num), ite_eq_right h]
  rw [v, hσ, (F32.g_val hg).2]
  refine congrArg _ ?_
  unfold wordAbs
  rw [show (gw.toNat + k * 2 ^ 52 - 341 * 2 ^ 52) % 2 ^ 52 = gw.toNat % 2 ^ 52 by omega,
    show (gw.toNat + k * 2 ^ 52 - 341 * 2 ^ 52) / 2 ^ 52 = 682 + k by omega, hg, mul_assoc,
    ← zpow_add₀ (by norm_num)]
  congr 2
  push_cast; ring

end Mathri.Cbrt.F64
