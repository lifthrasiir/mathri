/-
The words of `mathri_cbrtf_cr` with FMA (`Mathri.Cbrt.F32.CR.FastD3`), which reads the binary32 word
of a normal `x`, against those of the program without, which reads its binary64 word `w`: the same
significand, table entries and scale (`d3_words`).
-/
module

public import Mathri.Cbrt.F32.CR.FastD3
public import Mathri.Cbrt.F32.Dec
import Mathri.F32.Bits
import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathri.F64.Scale
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- Two finite values of one nonzero real have one word, when one of them is normal. -/
private theorem word_inj {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (hb : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits b % 2 ^ 63) (hv : val a = val b) :
    ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits b := by
  obtain ⟨c1, c2, c3⟩ := word_cmp fa hb
  have hbv := (word_cmp fb hb).2.1 rfl
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits b % 2 ^ 63 := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits a % 2 ^ 63)
      (ExecFloat.Binary.toNatBits b % 2 ^ 63) with h | h | h
    · have := c1 h; rw [hv, hbv] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := c3 h; rw [hv, hbv] at this; exact absurd this (lt_irrefl _)
  have la := toNatBits_lt64 a
  have lb := toNatBits_lt64 b
  have va := val_word fa (hm ▸ hb)
  have vb := val_word fb hb
  have h0 := wordAbs_pos (ExecFloat.Binary.toNatBits b % 2 ^ 63)
  rw [hv, vb, hm] at va
  by_cases h1 : ExecFloat.Binary.toNatBits a < 2 ^ 63 <;>
    by_cases h2 : ExecFloat.Binary.toNatBits b < 2 ^ 63
  · omega
  · rw [ite_eq_left h1, ite_eq_right h2] at va; linarith only [va, h0]
  · rw [ite_eq_right h1, ite_eq_left h2] at va; linarith only [va, h0]
  · omega

/-- **The binary64 word of a normal binary32**, from its word `n`. -/
theorem ext_word (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x)
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    ExecFloat.Binary.toNatBits (extM m x) =
      ((ExecFloat.Binary.toNatBits x % 2 ^ 31 / 2 ^ 23 + 896) * 2 ^ 52 +
        ExecFloat.Binary.toNatBits x % 2 ^ 23 * 2 ^ 29) +
        if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0 else 2 ^ 63 := by
  obtain ⟨fd, vd⟩ := extM_spec m hx
  have hw := Mathri.F32.bits32_lt x
  have hfin := (Mathri.F32.fin_iff_word x).1 hx
  have hv := Mathri.F32.val_of_word x hx (by omega)
  generalize ExecFloat.Binary.toNatBits x = n at *
  set v := (n % 2 ^ 31 / 2 ^ 23 + 896) * 2 ^ 52 + n % 2 ^ 23 * 2 ^ 29 with hvd
  have hs : (if n < 2 ^ 31 then 0 else 2 ^ 63) = 0 ∨ (if n < 2 ^ 31 then 0 else 2 ^ 63) = 2 ^ 63 := by
    split_ifs
    exacts [.inl rfl, .inr rfl]
  obtain ⟨fo, vo⟩ := ofWord_val (v := v) (by omega) (by omega) (by omega) hs
  have hb := toNatBits_ofNatBits_lt (v + if n < 2 ^ 31 then 0 else 2 ^ 63) (by split_ifs <;> omega)
  rw [← hb]
  refine word_inj fd fo (by rw [hb]; split_ifs <;> omega) ?_
  rw [vd, hv, vo]
  have e1 : ((2 ^ 23 + n % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (((n / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) =
      wordAbs v := by
    unfold wordAbs
    rw [show v % 2 ^ 52 = n % 2 ^ 23 * 2 ^ 29 by omega,
      show v / 2 ^ 52 = n / 2 ^ 23 % 256 + 896 by omega,
      show (((n / 2 ^ 23 % 256 + 896 : ℕ) : ℤ) - 1075) = ((n / 2 ^ 23 % 256 : ℕ) : ℤ) - 150 - 29 by
        push_cast; ring, zpow_sub₀ (by norm_num) _ (29 : ℤ)]
    push_cast; norm_num; ring
  rw [mul_assoc, e1]
  by_cases h : n < 2 ^ 31
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_left (by omega), ite_eq_right (by norm_num)]

private theorem and_mask31 (u : BitVec 32) : (u &&& 0x7fffffff#32).toNat = u.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem uJ_toNat (u : BitVec 32) : (uJ u).toNat = u.toNat % 2 ^ 31 / 2 ^ 16 % 128 := by
  rw [uJ, BitVec.toNat_and, BitVec.toNat_ushiftRight, and_mask31, Nat.shiftRight_eq_div_pow,
    show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem uN_toNat (u : BitVec 32) : (uN u).toNat = u.toNat % 2 ^ 31 / 2 ^ 23 + 2 := by
  have := u.isLt
  rw [uN, BitVec.toNat_add, BitVec.toNat_ushiftRight, and_mask31, Nat.shiftRight_eq_div_pow,
    show (2#32).toNat = 2 from rfl]
  omega

private theorem uK_toNat (u : BitVec 32) : (uK u).toNat = (u.toNat % 2 ^ 31 / 2 ^ 23 + 2) / 3 := by
  have := u.isLt
  have h := uN_toNat u
  rw [uK, BitVec.toNat_ushiftRight, BitVec.toNat_mul, h, show (21846#32).toNat = 21846 from rfl,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  exact div3 _ (by omega)

/-- **The two programs read the same values** off the word `n` of a normal `x`. -/
theorem d3_words {n w : ℕ} (hn : n < 2 ^ 32) (h1 : 2 ^ 23 ≤ n % 2 ^ 31) (h2 : n % 2 ^ 31 < 255 * 2 ^ 23)
    (hw : w = ((n % 2 ^ 31 / 2 ^ 23 + 896) * 2 ^ 52 + n % 2 ^ 23 * 2 ^ 29) +
      if n < 2 ^ 31 then 0 else 2 ^ 63) :
    uSig (BitVec.ofNat 32 n) = cbSig (BitVec.ofNat 64 w) ∧
      uR (BitVec.ofNat 32 n) = cbR (BitVec.ofNat 64 w) ∧
      uG (BitVec.ofNat 32 n) = cbScale (BitVec.ofNat 64 w) := by
  have hwl : w < 2 ^ 64 := by rw [hw]; split_ifs <;> omega
  have w1 : w % 2 ^ 52 = n % 2 ^ 23 * 2 ^ 29 := by rw [hw]; split_ifs <;> omega
  have w2 : w % 2 ^ 63 / 2 ^ 52 = n % 2 ^ 31 / 2 ^ 23 + 896 := by rw [hw]; split_ifs <;> omega
  have w3 : w < 2 ^ 63 ↔ n < 2 ^ 31 := by rw [hw]; split_ifs <;> omega
  clear hw
  have hu : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hu' : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwl]
  obtain ⟨hRl, hGl, ht⟩ := cbTabOK_spec Data.tabOK
  have hj : n % 2 ^ 31 / 2 ^ 16 % 128 = w % 2 ^ 52 / 2 ^ 45 := by omega
  refine ⟨?_, ?_, ?_⟩
  · unfold uSig cbSig
    refine congrArg ExecFloat.Binary.ofNatBits ?_
    rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.toNat_and, BitVec.toNat_and, hu, hu',
      show (0x7fffff#32).toNat = 2 ^ 23 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, w1,
      Nat.shiftLeft_eq]
    refine congrArg (· ||| (0x3ff0000000000000#64).toNat) ?_
    omega
  · rw [cbR_eq hwl hRl, uR, uJ_toNat, hu, hRl, hj, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨-, -, hti⟩ := ht (w % 2 ^ 52 / 2 ^ 45) (by omega)
    obtain ⟨hgE, -, -⟩ := hti ((w % 2 ^ 63 / 2 ^ 52 - 573) % 3) (by omega)
    rw [cbScale_eq hwl (by omega) (by omega) hGl hgE, uG]
    have hidx : (((uN (BitVec.ofNat 32 n) - uK (BitVec.ofNat 32 n) * 3#32) <<< 7) +
        uJ (BitVec.ofNat 32 n)).toNat % Data.G.length =
          128 * ((w % 2 ^ 63 / 2 ^ 52 - 573) % 3) + w % 2 ^ 52 / 2 ^ 45 := by
      rw [hGl, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_mul,
        uK_toNat, uN_toNat, uJ_toNat, hu, show (3#32).toNat = 3 from rfl, Nat.shiftLeft_eq, hj, w2]
      omega
    rw [hidx]
    refine congrArg ExecFloat.Binary.ofNatBits ?_
    generalize Data.G.getD (128 * ((w % 2 ^ 63 / 2 ^ 52 - 573) % 3) + w % 2 ^ 52 / 2 ^ 45) 0 = gw at *
    have hgl := gw.isLt
    have hsg : (((BitVec.ofNat 32 n &&& 0x80000000#32).setWidth 64) <<< 32).toNat =
        if n < 2 ^ 31 then 0 else 2 ^ 63 := by
      have h3 : (BitVec.ofNat 32 n &&& 0x80000000#32).toNat = if n < 2 ^ 31 then 0 else 2 ^ 31 := by
        rw [BitVec.toNat_and, hu, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow,
          Nat.testBit_eq_decide_div_mod_eq]
        by_cases h : n < 2 ^ 31
        · rw [ite_eq_left h, Nat.div_eq_of_lt h]; norm_num
        · rw [ite_eq_right h, show n / 2 ^ 31 = 1 by omega]; norm_num
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, h3, Nat.shiftLeft_eq]
      split_ifs <;> norm_num
    rw [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub,
      BitVec.toNat_setWidth, uK_toNat, hu, show (43#64).toNat = 43 from rfl, Nat.shiftLeft_eq, hsg, w2]
    have hsum : (gw.toNat + (2 ^ 64 - 43 + (n % 2 ^ 31 / 2 ^ 23 + 2) / 3 % 2 ^ 64) % 2 ^ 64 *
        2 ^ 52 % 2 ^ 64) % 2 ^ 64 =
          gw.toNat + (n % 2 ^ 31 / 2 ^ 23 + 896 - 573) / 3 * 2 ^ 52 - 150 * 2 ^ 52 := by omega
    rw [hsum]
    by_cases hs : n < 2 ^ 31
    · rw [ite_eq_left hs, ite_eq_left (w3.2 hs), Nat.or_zero, add_zero]
    · rw [ite_eq_right hs, ite_eq_right (fun h => hs (w3.1 h)), Nat.or_two_pow_eq_add_of_lt (by omega)]

end Mathri.Cbrt.F32
