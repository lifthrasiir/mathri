/-
The binary64 inputs whose `log10` is exact, the powers of ten `10^0 … 10^22`, and how the programs
find them: the table `lgPowT`, indexed by the exponent field modulo `128` (the exponents of the
powers of ten differ modulo `128`), holds the word of the power of ten with that exponent, or `0`,
and `lgPowK` its `log10`, `k`. The tables are checked (`lgPowOK`, `lgPowAll`): a hit is `10^k` with
`k` in `lgPowK` (`lgPow_hit`), and a miss is no power of ten (`lgPow_miss`).
-/
module

import Mathri.F64.Word
import Mathri.F64.Exact
import Mathri.F64.Special
import Mathri.F64.Sign
import Mathri.F64.Interval
import Mathri.F64.Bits
public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Log10

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The words of the powers of ten `10^0 … 10^22` by their exponent field modulo `128`; `0` in the
other slots. -/
def lgPowT : List (BitVec 64) := [
    0x0000000000000000#64, 0x0000000000000000#64, 0x4024000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x4059000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x408f400000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x40c3880000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x40f86a0000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x412e848000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x416312d000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x4197d78400000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x41cdcd6500000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x4202a05f20000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x42374876e8000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x426d1a94a2000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x42a2309ce5400000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x42d6bcc41e900000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x430c6bf526340000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x4341c37937e08000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x4376345785d8a000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x43abc16d674ec800#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x43e158e460913d00#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x4415af1d78b58c40#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x444b1ae4d6e2ef50#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x4480f0cf064dd592#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x3ff0000000000000#64]

/-- The words of their `log10`, `k`, in the same slots. -/
def lgPowK : List (BitVec 64) := [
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
    0x4030000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x4031000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x4032000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x4033000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x4034000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x4035000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x4036000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
    0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64]

/-- The slot of a word: its exponent field modulo `128`. -/
def lgPowI (ux : BitVec 64) : ℕ := ((ux >>> 52).setWidth 32).toNat % 128

/-- The words of `10^0 … 10^22`. -/
def log10Pow : List Nat :=
  [0x3ff0000000000000, 0x4024000000000000, 0x4059000000000000, 0x408f400000000000,
   0x40c3880000000000, 0x40f86a0000000000, 0x412e848000000000, 0x416312d000000000,
   0x4197d78400000000, 0x41cdcd6500000000, 0x4202a05f20000000, 0x42374876e8000000,
   0x426d1a94a2000000, 0x42a2309ce5400000, 0x42d6bcc41e900000, 0x430c6bf526340000,
   0x4341c37937e08000, 0x4376345785d8a000, 0x43abc16d674ec800, 0x43e158e460913d00,
   0x4415af1d78b58c40, 0x444b1ae4d6e2ef50, 0x4480f0cf064dd592]

/-! ## The powers of ten -/

/-- The check of the tables: every slot is empty or holds `10^k` and `k`. -/
def lgPowOK : Bool :=
  (List.range 128).all fun i => lgPowT.getD i 0 == 0 ||
    (List.range 23).any fun k =>
      decodes (lgPowT.getD i 0).toNat ((10 : ℚ) ^ k) && decodes (lgPowK.getD i 0).toNat k

set_option maxRecDepth 100000 in
theorem lgPowOK_true : lgPowOK = true := by decide +kernel

/-- Every power of ten is in its slot. -/
def lgPowAll : Bool :=
  Mathri.Log10.log10Pow.all fun w => lgPowT.getD (lgPowI (BitVec.ofNat 64 w)) 0 == BitVec.ofNat 64 w

set_option maxRecDepth 100000 in
theorem lgPowAll_true : lgPowAll = true := by decide +kernel

theorem lgPowI_lt (u : BitVec 64) : lgPowI u < 128 := Nat.mod_lt _ (by norm_num)

set_option maxRecDepth 8000 in
/-- **A hit in the table is a power of ten**, and the slot of `lgPowK` holds its `log10`. -/
theorem lgPow_hit {x : Binary64} (_hx : Fin64 x) (hpos : 0 < val x)
    (h : lgPowT.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) :
    Fin64 (ExecFloat.Binary.ofNatBits
        (lgPowK.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits
        (lgPowK.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0).toNat : Binary64) =
        Real.logb 10 (val x) := by
  set i := lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
  have hw := toNatBits_lt64 x
  have hxw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; omega
  have hc := List.all_eq_true.1 lgPowOK_true i (List.mem_range.2 (lgPowI_lt _))
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hc
  rcases hc with h0 | ⟨k, -, hd1, hd2⟩
  · exfalso
    rw [h0] at h
    have : ExecFloat.Binary.toNatBits x = 0 := by
      rw [← hxw, ← h]; rfl
    obtain ⟨-, v0⟩ := Mathri.F64.zero64_spec
    rw [zero64, ← this, ExecFloat.Binary.ofNatBits_toNatBits] at v0
    rw [v0] at hpos; norm_num at hpos
  · rw [h, hxw] at hd1
    obtain ⟨-, vx⟩ := of_decodes hd1
    obtain ⟨fk, vk⟩ := of_decodes hd2
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at vx
    refine ⟨fk, ?_⟩
    rw [vk, vx]
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- **A hit in the table is a power of ten whose `log10` rounds to the slot of `lgPowK`.** -/
theorem lgPow_hit_round {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x)
    (h : lgPowT.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) :
    Fin64 (ExecFloat.Binary.ofNatBits
        (lgPowK.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits
        (lgPowK.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0).toNat : Binary64) =
        Model.roundAt fmt (Real.logb 10 (val x)) := by
  obtain ⟨fk, vk⟩ := lgPow_hit hx hpos h
  refine ⟨fk, ?_⟩
  rw [← vk, roundAt_of_onGrid (onGrid_val fk)]

/-- **A miss in the table is no power of ten.** -/
theorem lgPow_miss {x : Binary64}
    (h : ¬ lgPowT.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) :
    ExecFloat.Binary.toNatBits x ∉ Mathri.Log10.log10Pow := fun hm => by
  have := List.all_eq_true.1 lgPowAll_true _ hm
  rw [beq_iff_eq] at this
  exact h this

set_option maxRecDepth 8000 in
/-- The word of `1`. -/
theorem word_one {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) (h : val x = 1) :
    ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 := by
  obtain ⟨f1, v1⟩ := Mathri.F64.wOne64_spec
  have hb1 : ExecFloat.Binary.toNatBits (d64 wOne64) =
      0x3ff0000000000000 := ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by decide)
  have hs : ∀ y : Binary64, Fin64 y → 0 < val y → ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
    intro y hy hp
    by_contra h; push Not at h
    have := (val_word_sign y hy).2.1 h; linarith only [this, hp]
  have e1 := val_eq_wordVal hx (hs x hx hpos)
  have e2 := val_eq_wordVal f1 (hs _ f1 (by rw [v1]; norm_num))
  rw [hb1] at e2
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) 0x3ff0000000000000 with c | c | c
  · have := wordVal_lt c; linarith only [this, e1, e2, h, v1]
  · exact c
  · have := wordVal_lt c; linarith only [this, e1, e2, h, v1]

end Mathri.Log10
