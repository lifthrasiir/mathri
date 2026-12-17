/-
The binary64 inputs whose `log10p1` is exact and nonzero, `10^k - 1` for `k = 1 … 15` (beyond, `10^k -
1` is no binary64 number), and how `log10p1_cr` finds them: the table `l1pPowT`, indexed by the
exponent field modulo `64` (the exponents of `10^k - 1` differ modulo `64`), holds the word of
`10^k - 1` with that exponent, or `0`, and `l1pPowK` holds `k`. The table is checked (`l1pPowOK`): a
hit is `10^k - 1` and the slot of `l1pPowK` holds `log10(1 + x) = k` (`l1pPow_hit`).
-/
module

import Mathri.F64.Word
import Mathri.F64.Exact
import Mathri.F64.Special
import Mathri.F64.Bits
public import Mathri.F64.Ops
public import Mathri.Log10p1.Spec

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The words of `10^k - 1`, `k = 1 … 15`, by their exponent field modulo `64`; `0` in the other
slots. -/
def l1pPowT : List (BitVec 64) := [
0x0000000000000000#64, 0x0000000000000000#64, 0x4022000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x4058c00000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x408f380000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x40c3878000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x40f869f000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x412e847e00000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x416312cfe0000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x4197d783fc000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x41cdcd64ff800000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x4202a05f1ff80000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x42374876e7ff0000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x426d1a94a1ffe000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x42a2309ce53ffe00#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x42d6bcc41e8fffc0#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x430c6bf52633fff8#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64]

/-- `k` in the slot of `10^k - 1`. -/
def l1pPowK : List (BitVec 64) := [
    0x0000000000000000#64, 0x0000000000000000#64, 0x3ff0000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x4000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x4008000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x4010000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x4014000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x4018000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x401c000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x4020000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x4022000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x4024000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x4026000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x4028000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x402a000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x402c000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x402e000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64]

/-- The slot of a word. -/
def l1pPowI (ux : BitVec 64) : ℕ := ((ux >>> 52).setWidth 32).toNat % 64

/-- The check of the tables: every slot is empty or holds `10^k - 1` and `k`. -/
def l1pPowOK : Bool :=
  (List.range 64).all fun i => l1pPowT.getD i 0 == 0 ||
    (List.range 16).any fun k =>
      decodes (l1pPowT.getD i 0).toNat ((10 : ℚ) ^ k - 1) && decodes (l1pPowK.getD i 0).toNat k

set_option maxRecDepth 100000 in
theorem l1pPowOK_true : l1pPowOK = true := by decide +kernel

theorem l1pPowI_lt (u : BitVec 64) : l1pPowI u < 64 := Nat.mod_lt _ (by norm_num)

set_option maxRecDepth 8000 in
/-- **A hit in the table is `10^k - 1`**, and the slot of `l1pPowK` holds `log10(1 + x)`. -/
theorem l1pPow_hit_exact {x : Binary64} (hx0 : val x ≠ 0)
    (h : l1pPowT.getD (l1pPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) :
    Fin64 (ExecFloat.Binary.ofNatBits
        (l1pPowK.getD (l1pPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits
        (l1pPowK.getD (l1pPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0).toNat : Binary64) =
        l10p1 (val x) := by
  set i := l1pPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
  have hw := toNatBits_lt64 x
  have hxw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; omega
  have hc := List.all_eq_true.1 l1pPowOK_true i (List.mem_range.2 (l1pPowI_lt _))
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hc
  rcases hc with h0 | ⟨k, -, hd1, hd2⟩
  · exfalso
    rw [h0] at h
    have : ExecFloat.Binary.toNatBits x = 0 := by
      rw [← hxw, ← h]; rfl
    obtain ⟨-, v0⟩ := Mathri.F64.zero64_spec
    rw [zero64, ← this, ExecFloat.Binary.ofNatBits_toNatBits] at v0
    exact hx0 v0
  · rw [h, hxw] at hd1
    obtain ⟨-, vx⟩ := of_decodes hd1
    obtain ⟨fk, vk⟩ := of_decodes hd2
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at vx
    have hF : l10p1 (val x) = (k : ℝ) := by
      unfold l10p1
      rw [vx]; push_cast
      rw [show (1 : ℝ) + ((10 : ℝ) ^ k - 1) = 10 ^ k by ring, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
    have hk : (((k : ℚ) : ℝ)) = (k : ℝ) := by push_cast; rfl
    exact ⟨fk, by rw [hF, vk, hk]⟩

/-- **A hit in the table is `10^k - 1`**, and the slot of `l1pPowK` holds `RN(log10(1 + x)) =
log10(1 + x)`. -/
theorem l1pPow_hit {x : Binary64} (hx0 : val x ≠ 0)
    (h : l1pPowT.getD (l1pPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) :
    Fin64 (ExecFloat.Binary.ofNatBits
        (l1pPowK.getD (l1pPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits
        (l1pPowK.getD (l1pPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0).toNat : Binary64) =
        Model.roundAt fmt (l10p1 (val x)) := by
  obtain ⟨fk, vk⟩ := l1pPow_hit_exact hx0 h
  refine ⟨fk, ?_⟩
  have := onGrid_val fk
  rw [← vk, roundAt_of_onGrid this]

end Mathri.Log10p1
