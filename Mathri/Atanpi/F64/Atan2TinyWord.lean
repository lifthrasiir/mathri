/-
**The tiny branch of the binary64 `atan2pi_p0` is faithful** (`a2pTiny_faith`): on finite
`0 < a ≤ b`, `b ≥ 2^-967`, `Q = a/b ≤ 2^-55`, `a2pTiny` is within an ulp of `arctan(Q)/π`,
subnormal results and those below the least subnormal included. The words give `A`, `B` and the
exponent field `f` of `Mathri.Atanpi.tiny_out` (`Mathri.Atan2.w64_norm`), after `a·2^64` (exact)
for a subnormal `a`.
-/
module

public import Mathri.Atanpi.F64.Atan2TinySpec
import Mathri.Atan2.F64.Word
import Mathri.F64.Ops
import Mathri.F64.Scale
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atanpi

set_option maxRecDepth 8000 in
/-- The exponent field `E(a1) + C - E(b)`, shifted into place. -/
private theorem fld_eq (wa1 wb C : ℕ) (h1 : wa1 < 2 ^ 63) (h2 : wb < 2 ^ 63) (hC : C < 4096)
    (h : wb / 2 ^ 52 < wa1 / 2 ^ 52 + C) :
    (((BitVec.ofNat 64 wa1 >>> 52) + BitVec.ofNat 64 C - (BitVec.ofNat 64 wb >>> 52)) <<< 52).toNat =
      (wa1 / 2 ^ 52 + C - wb / 2 ^ 52) * 2 ^ 52 % 2 ^ 64 := by
  generalize hx1 : wa1 / 2 ^ 52 = x1
  generalize hx2 : wb / 2 ^ 52 = x2
  rw [hx1, hx2] at h
  have hx : ((BitVec.ofNat 64 wa1 >>> 52) + BitVec.ofNat 64 C - (BitVec.ofNat 64 wb >>> 52)).toNat =
      x1 + C - x2 := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : wa1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : wb < 2 ^ 64), Nat.mod_eq_of_lt (by omega : C < 2 ^ 64)]
    omega
  rw [BitVec.toNat_shiftLeft, hx, Nat.shiftLeft_eq]

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan2 (a2Norm w64_norm w64_pos_word w64_val_normal)

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- **The tiny branch on a normal `a1`**, `a = a1·2^-c`, the constant `C = 2098 - c` of the
exponent field. -/
private theorem tiny_word (fm : Bool) {a1 b : Binary64} {c C : ℕ} {Q : ℝ} (fa1 : Fin64 a1)
    (fb : Fin64 b) (ha1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a1) (hb : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b)
    (hcC : c + C = 2098) (hC : 2047 ≤ ExecFloat.Binary.toNatBits a1 / 2 ^ 52 + C)
    (hQd : Q = val a1 * 2 ^ (-(c : ℤ)) / val b) (hQ : Q ≤ 1 / 2 ^ 55) :
    Fin64 ((a2pZ fm (a2Norm (bits64 a1) (bits64 a1 + 0x0010000000000000#64))
        (a2Norm (bits64 b) (bits64 b)) *
      d64 ((((bits64 a1 >>> 52) + BitVec.ofNat 64 C - (bits64 b >>> 52)) <<< 52).toNat)) * d64 1) ∧
    |val ((a2pZ fm (a2Norm (bits64 a1) (bits64 a1 + 0x0010000000000000#64))
        (a2Norm (bits64 b) (bits64 b)) *
      d64 ((((bits64 a1 >>> 52) + BitVec.ofNat 64 C - (bits64 b >>> 52)) <<< 52).toNat)) * d64 1) -
        Real.arctan Q / Real.pi| ≤ ulp (Real.arctan Q / Real.pi) := by
  have ha1p : 0 < val a1 := lt_of_lt_of_le (two_zpow_pos _) ha1
  have hbp : 0 < val b := lt_of_lt_of_le (two_zpow_pos _) hb
  obtain ⟨wa63, wa52, va1⟩ := pos_word fa1 ha1
  obtain ⟨wb63, wb52, vb⟩ := pos_word fb hb
  have waI := w64_pos_word fa1 ha1p
  have wbI := w64_pos_word fb hbp
  set wa := ExecFloat.Binary.toNatBits a1 with hwa
  set wb := ExecFloat.Binary.toNatBits b with hwb
  have ba : bits64 a1 = BitVec.ofNat 64 wa := rfl
  have bb : bits64 b = BitVec.ofNat 64 wb := rfl
  -- `A = a1·2^(1021 - E(a1))`
  have eA : bits64 a1 + 0x0010000000000000#64 = BitVec.ofNat 64 (wa + 2 ^ 52) := by
    rw [ba, BitVec.ofNat_add]; rfl
  have hEA : (((wa + 2 ^ 52) / 2 ^ 52 : ℕ) : ℤ) = ((wa / 2 ^ 52 : ℕ) : ℤ) + 1 := by
    rw [Nat.add_div_right _ (by norm_num)]; push_cast; ring
  obtain ⟨b1, b2⟩ := wordAbs_bounds wa
  rw [← va1] at b1 b2
  set Ea : ℤ := ((wa / 2 ^ 52 : ℕ) : ℤ) with hEa
  have hkA := two_zpow_pos (1021 - Ea)
  have kA1 : (2 : ℝ) ^ (Ea - 1023) * 2 ^ (1021 - Ea) = 1 / 4 := by
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have kA2 : (2 : ℝ) ^ (Ea - 1022) * 2 ^ (1021 - Ea) = 1 / 2 := by
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have A1 : 1 / 4 ≤ val a1 * 2 ^ (1021 - Ea) := by
    rw [← kA1]; exact mul_le_mul_of_nonneg_right b1 hkA.le
  have A2 : val a1 * 2 ^ (1021 - Ea) < 1 / 2 := by
    rw [← kA2]; exact mul_lt_mul_of_pos_right b2 hkA
  have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 4 := le_trans (by norm_num) (le_refl _)
  have n2 : (1 : ℝ) < 2 ^ (1024 : ℤ) := one_lt_zpow₀ (by norm_num) (by norm_num)
  obtain ⟨fA, vA⟩ := w64_norm fa1 (wa + 2 ^ 52) (by omega) ha1
    (by rw [hEA, show (1022 : ℤ) - (Ea + 1) = 1021 - Ea by ring]; exact n1.trans A1)
    (by rw [hEA, show (1022 : ℤ) - (Ea + 1) = 1021 - Ea by ring]; linarith only [A2, n2])
  rw [hEA, show (1022 : ℤ) - (Ea + 1) = 1021 - Ea by ring] at vA
  rw [eA]
  -- `B = b·2^(1022 - E(b))`
  obtain ⟨c1, c2⟩ := wordAbs_bounds wb
  rw [← vb] at c1 c2
  set Eb : ℤ := ((wb / 2 ^ 52 : ℕ) : ℤ) with hEb
  have hkB := two_zpow_pos (1022 - Eb)
  have kB1 : (2 : ℝ) ^ (Eb - 1023) * 2 ^ (1022 - Eb) = 1 / 2 := by
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have kB2 : (2 : ℝ) ^ (Eb - 1022) * 2 ^ (1022 - Eb) = 1 := by
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have B1 : 1 / 2 ≤ val b * 2 ^ (1022 - Eb) := by
    rw [← kB1]; exact mul_le_mul_of_nonneg_right c1 hkB.le
  have B2 : val b * 2 ^ (1022 - Eb) < 1 := by
    rw [← kB2]; exact mul_lt_mul_of_pos_right c2 hkB
  obtain ⟨fB, vB⟩ := w64_norm fb wb wb63 hb (n1.trans (by rw [← hEb]; linarith only [B1]))
    (by rw [← hEb]; linarith only [B2, n2])
  rw [← bb] at vB fB
  rw [← hEb] at vB
  -- the exponent field
  have hf := fld_eq wa wb C wa63 wb63 (by omega) (by omega)
  rw [← ba, ← bb] at hf
  rw [hf]
  have hf1 : 1 ≤ wa / 2 ^ 52 + C - wb / 2 ^ 52 := by omega
  -- `Q = (A/B)·2^(f - 2097)`
  have hf' : (((wa / 2 ^ 52 + C - wb / 2 ^ 52 : ℕ) : ℤ)) - 2097 = Ea + 1 - c - Eb := by
    rw [hEa, hEb]; omega
  have ha' : val a1 = val (a2Norm (bits64 a1) (BitVec.ofNat 64 (wa + 2 ^ 52))) * 2 ^ (Ea - 1021) := by
    rw [vA, mul_assoc, ← zpow_add₀ (by norm_num), show 1021 - Ea + (Ea - 1021) = 0 by ring,
      zpow_zero, mul_one]
  have hb' : val b = val (a2Norm (bits64 b) (bits64 b)) * 2 ^ (Eb - 1022) := by
    rw [vB, mul_assoc, ← zpow_add₀ (by norm_num), show 1022 - Eb + (Eb - 1022) = 0 by ring,
      zpow_zero, mul_one]
  have hQe : Q = val (a2Norm (bits64 a1) (BitVec.ofNat 64 (wa + 2 ^ 52))) /
      val (a2Norm (bits64 b) (bits64 b)) *
        2 ^ ((((wa / 2 ^ 52 + C - wb / 2 ^ 52 : ℕ) : ℤ)) - 2097) := by
    rw [hQd, ha', hb', hf', mul_assoc, ← zpow_add₀ (by norm_num), mul_div_mul_comm,
      ← zpow_sub₀ (by norm_num), show Ea - 1021 + -(c : ℤ) - (Eb - 1022) = Ea + 1 - c - Eb by ring]
  exact tiny_out fm fA fB (by rw [vA]; exact A1) (by rw [vA]; exact A2) (by rw [vB]; exact B1)
    (by rw [vB]; exact B2) hf1 hQe hQ

set_option maxRecDepth 8000 in
/-- **The tiny branch is faithful**: on finite `0 < a`, `b ≥ 2^-967`, `Q = a/b ≤ 2^-55`, within an
ulp of `arctan(Q)/π`. -/
theorem a2pTiny_faith (fm : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : (2 : ℝ) ^ (-967 : ℤ) ≤ val b) (hQ : val a / val b ≤ 1 / 2 ^ 55) :
    Fin64 (a2pTiny fm a b) ∧
      |val (a2pTiny fm a b) - Real.arctan (val a / val b) / Real.pi| ≤
        ulp (Real.arctan (val a / val b) / Real.pi) := by
  have hb' : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hb
  have waI := w64_pos_word fa ha
  have da : d64 (ExecFloat.Binary.toNatBits a) = a := ExecFloat.Binary.ofNatBits_toNatBits a
  have hab : (bits64 a).toNat = ExecFloat.Binary.toNatBits a := sp64_bits a
  simp only [a2pTiny, a2pField]
  by_cases hs : (bits64 a).toNat < (0x0010000000000000#64).toNat
  · -- a subnormal `a`: `a1 = a·2^64`
    have hw : ExecFloat.Binary.toNatBits a < 2 ^ 52 := by
      have h := hs; rw [hab, BitVec.toNat_ofNat] at h; omega
    simp only [hs, decide_true, ↓reduceIte]
    have vs : val a = (ExecFloat.Binary.toNatBits a : ℝ) * 2 ^ (-1074 : ℤ) := by
      have h := (val_sub_word hw).2; rwa [ExecFloat.Binary.ofNatBits_toNatBits] at h
    have hw0 : 1 ≤ ExecFloat.Binary.toNatBits a := by
      by_contra h0
      have : ExecFloat.Binary.toNatBits a = 0 := by omega
      rw [this] at vs; simp at vs; linarith only [vs, ha]
    obtain ⟨f64, v64⟩ := a2pPow_word (f := 1087) (by norm_num) (by norm_num)
    rw [show (1087 * 2 ^ 52 : ℕ) = w2p64 by norm_num [w2p64]] at f64 v64
    norm_num at v64
    have e1 : val a * val (d64 w2p64) = ((ExecFloat.Binary.toNatBits a : ℤ) : ℝ) * 2 ^ (-1010 : ℤ) := by
      rw [vs, v64, mul_assoc]; push_cast
      rw [show (18446744073709551616 : ℝ) = 2 ^ (64 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      norm_num
    have hwr : (1 : ℝ) ≤ ((ExecFloat.Binary.toNatBits a : ℤ) : ℝ) := by exact_mod_cast hw0
    have hwr2 : ((ExecFloat.Binary.toNatBits a : ℤ) : ℝ) < 2 ^ 52 := by exact_mod_cast hw
    have fa1 : Fin64 (a * d64 w2p64) := by
      refine mul_fin fa f64 ?_
      rw [e1, abs_of_pos (by positivity)]
      calc _ ≤ (2 : ℝ) ^ 52 * 2 ^ (-1010 : ℤ) :=
            mul_le_mul_of_nonneg_right hwr2.le (two_zpow_pos _).le
        _ ≤ _ := by
            rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
            exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have va1 : val (a * d64 w2p64) = val a * val (d64 w2p64) := by
      refine mul_exact fa1 ?_
      rw [e1]; exact onGrid_of_int _ _ (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : (ExecFloat.Binary.toNatBits a : ℤ) < 2 ^ 53)) (by norm_num)
    have hlo : (2 : ℝ) ^ (-1010 : ℤ) ≤ val (a * d64 w2p64) := by
      rw [va1, e1]
      calc (2 : ℝ) ^ (-1010 : ℤ) = 1 * 2 ^ (-1010 : ℤ) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hwr (two_zpow_pos _).le
    have ha1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (a * d64 w2p64) :=
      le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hlo
    -- its exponent field is at least `13`
    obtain ⟨-, -, vw⟩ := pos_word fa1 ha1
    have hE : 13 ≤ ExecFloat.Binary.toNatBits (a * d64 w2p64) / 2 ^ 52 := by
      have := (wordAbs_bounds (ExecFloat.Binary.toNatBits (a * d64 w2p64))).2
      rw [← vw] at this
      have h2 := lt_of_le_of_lt hlo this
      rw [zpow_lt_zpow_iff_right₀ (by norm_num)] at h2
      omega
    refine tiny_word fm (c := 64) (C := 2034) fa1 fb ha1 hb' (by norm_num) (by omega) ?_ hQ
    rw [va1, v64, mul_assoc]
    norm_num
  · -- a normal `a`
    have hw : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits a := by
      have h := hs; rw [hab, BitVec.toNat_ofNat] at h; omega
    simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
    have ha1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a := by
      rw [← da, w64_val_normal hw waI]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) (wordAbs_bounds _).1
    refine tiny_word fm (c := 0) (C := 2098) fa fb ha1 hb' (by norm_num) (by omega) ?_ hQ
    simp

end Mathri.Atanpi
