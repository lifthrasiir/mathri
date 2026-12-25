/-
`sech a` and `csch a` for `26 ≤ a < 1075·log 2`, where each is `2·e^-a` within `2^-74` relatively:
`exp2`'s main path (`Mathri.Exp2.e64MainG`) on the kernel of `exp` at `-a` with one added to the
exponent (`Mathri.Special.Sech.bigK`) is within an ulp of it (`bigK_spec`), subnormal results included,
which are rounded once.

`main_near` is `Mathri.Exp2.e64MainG_spec` for any value `T = t·2^ie` with `th + fl` near `t`: there
`T` is the power of two itself.
-/
module

public import Mathri.Special.Sech.F64.Fn
public import Mathri.Exp2.F64.Spec
import all Mathri.Exp2.F64.Spec
import Mathri.F64.Scale
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Special.Sech

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 100000 in
/-- `RN(th + fl)·2^ie`, normal. -/
private theorem near_normal {t T ε : ℝ} {th fl : Binary64} {ie : ℤ} (hT1 : 1 / 2 ≤ t)
    (hT2 : t ≤ 2 * (1 - 1 / 2 ^ 17)) (hX : T = t * 2 ^ ie) (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ T)
    (hie : ie ≤ 0) (hε0 : 0 ≤ ε) (hε : ε ≤ 7 / 2 ^ 57) (fth : Fin64 th) (ffl : Fin64 fl)
    (herr : |val th + val fl - t| ≤ ε * t) :
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th + fl)) +
        BitVec.ofInt 64 (ie * 2 ^ 52)).toNat : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th + fl)) +
        BitVec.ofInt 64 (ie * 2 ^ 52)).toNat : Binary64) - T| ≤ ulp T := by
  obtain ⟨fy, vy, hv1, hv2, hy1, hy2, hf⟩ := e64Y hT1 hT2 hε0 hε fth ffl herr
  have hP := two_zpow_pos ie
  have hεt : 1 / 2 * (1 - ε) ≤ t * (1 - ε) :=
    mul_le_mul_of_nonneg_right hT1 (by norm_num at hε ⊢; linarith only [hε])
  have hie1 : -1022 ≤ ie := by
    by_contra hc
    have h1 : (2 : ℝ) ^ ie ≤ 2 ^ (-1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) = 2 * 2 ^ (-1023 : ℤ) := by
      rw [show (-1022 : ℤ) = 1 + -1023 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    have h3 : t * 2 ^ ie < 2 * 2 ^ (-1023 : ℤ) :=
      mul_lt_mul (by linarith only [hT2]) h1 hP (by norm_num)
    linarith only [h2, h3, hX, hlo]
  have hlow : (2 : ℝ) ^ (-1022 : ℤ) ≤ Model.roundAt fmt (val th + val fl) * 2 ^ ie := by
    rcases eq_or_lt_of_le hie1 with he | he
    · subst he
      have hT : 1 ≤ t := by
        by_contra hc
        have := mul_lt_mul_of_pos_right (not_le.1 hc) (two_zpow_pos (-1022))
        linarith only [this, hlo, hX]
      have hTe : 1 - ε ≤ t * (1 - ε) :=
        le_mul_of_one_le_left (by norm_num at hε ⊢; linarith only [hε]) hT
      have h0 := roundAt_ge_pow' (j := 0) (w := val th + val fl) (by norm_num)
        (by rw [zpow_zero]; linarith only [hv1, hTe, hε])
      rw [zpow_zero] at h0
      exact le_mul_of_one_le_left (two_zpow_pos _).le h0
    · have e1 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      have := roundAt_ge_pow' (j := -1) (w := val th + val fl) (by norm_num)
        (by rw [e1]; linarith only [hv1, hεt, hε])
      have hp : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ ie := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have e : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ (-1 : ℤ) * 2 ^ (-1021 : ℤ) := by
        rw [← zpow_add₀ (by norm_num)]; norm_num
      rw [e]
      exact mul_le_mul this hp (two_zpow_pos _).le (by linarith only [hy1])
  have hhigh : Model.roundAt fmt (val th + val fl) * 2 ^ ie < 2 ^ (1024 : ℤ) := by
    have h1 : (2 : ℝ) ^ ie ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hie
    have h4 : (4 : ℝ) ≤ 2 ^ (1024 : ℤ) := le_of_eq_of_le (by norm_num : (4 : ℝ) = 2 ^ (2 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have := mul_le_mul hy2 h1 hP.le (by norm_num)
    linarith only [this, h4]
  have hT0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |t| := by
    rw [abs_of_pos (by linarith only [hT1])]; exact le_trans m1022_le (by linarith only [hT1])
  have h2x : (2 : ℝ) ^ (-1022 : ℤ) ≤ |t * 2 ^ ie| := by
    rw [← hX, abs_of_pos (lt_of_lt_of_le (two_zpow_pos _) hlo)]; exact hlo
  have hulp := ulp_mul_two_zpow ie hT0 h2x
  obtain ⟨fr, vr⟩ := scale_word fy ie (by rw [vy]; exact le_trans m1022_le (by linarith only [hy1]))
    (by rw [vy]; exact hlow) (by rw [vy]; exact hhigh)
  refine ⟨fr, ?_⟩
  rw [vr, vy, hX, hulp, ← sub_mul, abs_mul, abs_of_pos hP]
  exact mul_le_mul_of_nonneg_right hf hP.le

set_option maxRecDepth 100000 in
/-- `RN(th + fl)·2^ie` below `2^-1022`, rounded once. -/
private theorem near_sub {T' T ε : ℝ} {th fl : Binary64} {ie : ℤ} (hT1 : 1 / 2 ≤ T)
    (hT2 : T ≤ 2 * (1 - 1 / 2 ^ 17)) (hX : T' = T * 2 ^ ie) (hhi : T' < (2 : ℝ) ^ (-1022 : ℤ))
    (hie2 : -1075 ≤ ie) (hε0 : 0 ≤ ε) (hε : ε ≤ 7 / 2 ^ 57) (fth : Fin64 th) (ffl : Fin64 fl)
    (herr : |val th + val fl - T| ≤ ε * T) :
    Fin64 ((ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th + fl)) +
        BitVec.ofInt 64 (ie * 2 ^ 52) + 0x0400000000000000#64).toNat : Binary64) * d64 wM64) ∧
      |val ((ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th + fl)) +
        BitVec.ofInt 64 (ie * 2 ^ 52) + 0x0400000000000000#64).toNat : Binary64) * d64 wM64) - T'| ≤
        ulp T' := by
  obtain ⟨fy, vy, hv1, hv2, hy1, hy2, -⟩ := e64Y hT1 hT2 hε0 hε fth ffl herr
  set v := val th + val fl
  have hie1 : ie ≤ -1022 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ ie := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-1021 : ℤ) = 2 * 2 ^ (-1022 : ℤ) := by
      rw [show (-1021 : ℤ) = 1 + -1022 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    have h3 := mul_le_mul hT1 h1 (two_zpow_pos _).le (by linarith only [hT1])
    rw [h2, ← hX] at h3
    generalize (2 : ℝ) ^ (-1022 : ℤ) = P at *
    linarith only [h3, hhi]
  have hw : BitVec.ofInt 64 (ie * 2 ^ 52) + 0x0400000000000000#64 =
      BitVec.ofInt 64 ((ie + 64) * 2 ^ 52) := by
    rw [show (0x0400000000000000#64) = BitVec.ofInt 64 (64 * 2 ^ 52) from rfl, ← BitVec.ofInt_add]
    congr 1; ring
  rw [BitVec.add_assoc, hw]
  have hQ1 : (2 : ℝ) ^ (-1011 : ℤ) ≤ 2 ^ (ie + 64) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hQ2 : (2 : ℝ) ^ (ie + 64) ≤ 2 ^ (-958 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hQ0 := two_zpow_pos (ie + 64)
  obtain ⟨fr, vr⟩ := scale_word fy (ie + 64) (by rw [vy]; exact le_trans m1022_le (by linarith only [hy1]))
    (by
      rw [vy]
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 4 * 2 ^ (-1011 : ℤ) := by
            rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
            exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ _ := mul_le_mul hy1 hQ1 (by positivity) (by linarith))
    (by
      rw [vy]
      calc _ ≤ 3 * (2 : ℝ) ^ (-958 : ℤ) := mul_le_mul hy2 hQ2 hQ0.le (by norm_num)
        _ < 2 ^ (1024 : ℤ) := by
            have h3 : (2 : ℝ) ^ (-958 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
            have h4 : (4 : ℝ) ≤ 2 ^ (1024 : ℤ) := le_of_eq_of_le (by norm_num : (4 : ℝ) = 2 ^ (2 : ℤ))
              (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
            generalize (2 : ℝ) ^ (-958 : ℤ) = c at h3 ⊢
            generalize (2 : ℝ) ^ (1024 : ℤ) = d at h4 ⊢
            linarith only [h3, h4])
  rw [vy] at vr
  obtain ⟨fm, vm⟩ := wM64_spec
  set r : Binary64 := ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th + fl)) +
    BitVec.ofInt 64 ((ie + 64) * 2 ^ 52)).toNat
  have hrm : val r * val (d64 wM64) = Model.roundAt fmt v * 2 ^ ie := by
    rw [vr, vm, mul_assoc]
    congr 1
    rw [zpow_add₀ (by norm_num), mul_assoc]
    norm_num
  have fp : Fin64 (r * d64 wM64) := mul_fin fr fm (by
    rw [hrm]
    have hp : (2 : ℝ) ^ ie ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hy0 : (0 : ℝ) < Model.roundAt fmt v := by linarith only [hy1]
    have := mul_le_mul hy2 hp (two_zpow_pos ie).le (by norm_num)
    exact le_2_1023 (by rw [abs_of_pos (mul_pos hy0 (two_zpow_pos ie))]; linarith))
  refine ⟨fp, ?_⟩
  rw [mul_val fp, hrm, hX]
  apply faithful
  have hu := ulp64_ge_min (T * 2 ^ ie)
  have hP := two_zpow_pos ie
  -- `|RN(v) - T|·2^ie ≤ 2^-1075`
  have key : |Model.roundAt fmt v - T| * 2 ^ ie ≤ 2 ^ (-1075 : ℤ) := by
    rcases eq_or_lt_of_le hie1 with he | he
    · have hT : T < 1 := by
        by_contra hc
        have := mul_le_mul_of_nonneg_right (not_lt.1 hc) (two_zpow_pos (-1022)).le
        rw [he] at hX
        linarith only [this, hhi, hX]
      have hεT : ε * T ≤ 7 / 2 ^ 57 := by
        have := mul_le_mul hε hT.le (by linarith only [hT1]) (by norm_num); linarith only [this]
      have hεT0 : 0 ≤ ε * T := mul_nonneg hε0 (by linarith only [hT1])
      have hv : v ≤ 1 + 1 / 2 ^ 54 := by linarith only [hv2, hT, hεT]
      have hd := (rn_err_small (v := v) (by linarith only [hv1, hT1, hεT])
        (by linarith only [hv2, hT2, hεT])).2 hv
      have : |Model.roundAt fmt v - T| ≤ 1 / 2 ^ 53 := by
        have := abs_sub_le (Model.roundAt fmt v) v T
        linarith only [this, hd, herr, hεT]
      rw [he]
      calc _ ≤ 1 / 2 ^ 53 * (2 : ℝ) ^ (-1022 : ℤ) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = 2 ^ (-1075 : ℤ) := by
            rw [show (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    · have hεT : ε * T ≤ 7 / 2 ^ 57 * 2 := by
        have := mul_le_mul hε (show T ≤ 2 by linarith only [hT2]) (by linarith only [hT1]) (by norm_num)
        linarith only [this]
      have hεT0 : 0 ≤ ε * T := mul_nonneg hε0 (by linarith only [hT1])
      have hd := (rn_err_small (v := v) (by linarith only [hv1, hT1, hεT])
        (by linarith only [hv2, hT2, hεT])).1
      have : |Model.roundAt fmt v - T| ≤ 1 / 2 ^ 52 := by
        have := abs_sub_le (Model.roundAt fmt v) v T
        linarith only [this, hd, herr, hεT]
      have hp : (2 : ℝ) ^ ie ≤ 2 ^ (-1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      calc _ ≤ 1 / 2 ^ 52 * (2 : ℝ) ^ (-1023 : ℤ) := mul_le_mul this hp hP.le (by norm_num)
        _ = 2 ^ (-1075 : ℤ) := by
            rw [show (1 : ℝ) / 2 ^ 52 = 2 ^ (-52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
  rw [← sub_mul, abs_mul, abs_of_pos hP]
  have e : (2 : ℝ) ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) / 2 := by
    rw [show (-1075 : ℤ) = -1074 + -1 by norm_num, zpow_add₀ (by norm_num), zpow_neg_one]; ring
  rw [e] at key
  exact key.trans (div_le_div_of_nonneg_right hu (by norm_num))

private theorem sb_nat (s : ℕ) (_ : s < 18446744073709551616) :
    (s + 4096) % 18446744073709551616 / 4096 * 4503599627370496 % 18446744073709551616 =
      (s / 4096 * 4503599627370496 % 18446744073709551616 + 4503599627370496) %
        18446744073709551616 := by
  omega

/-- Adding `2^12` to the word `sb` adds one to its exponent. -/
private theorem sb_succ {sb : BitVec 64} {ie : ℤ}
    (h : (sb >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52)) :
    ((sb + 0x1000#64) >>> 12) <<< 52 = BitVec.ofInt 64 ((ie + 1) * 2 ^ 52) := by
  rw [show (ie + 1) * 2 ^ 52 = ie * 2 ^ 52 + 2 ^ 52 by ring, BitVec.ofInt_add, ← h]
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.ofInt 64 (2 ^ 52)).toNat = 4503599627370496 := by decide
  rw [BitVec.toNat_add, e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add,
    BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  exact sb_nat _ sb.isLt

private theorem rpow_16384 : (2 : ℝ) ^ (1 - 1 / 16384 : ℝ) ≤ 2 * (1 - 1 / 2 ^ 16) := by
  have h1 := Real.log_two_gt_d9
  have e : (2 : ℝ) ^ (1 - 1 / 16384 : ℝ) = 2 * (Real.exp (1 / 16384 * Real.log 2))⁻¹ := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, Mathri.Real.two_rpow_eq, div_eq_mul_inv]
  have h2 : 1 + 1 / 2 ^ 15 ≤ Real.exp (1 / 16384 * Real.log 2) := by
    have := Real.add_one_le_exp (1 / 16384 * Real.log 2)
    norm_num at *; linarith only [this, h1]
  rw [e]
  refine mul_le_mul_of_nonneg_left ((inv_anti₀ (by norm_num) h2).trans (by norm_num)) (by norm_num)

private theorem wSub_lo : wordAbs 0x408628b76e3a7b60 = 6237217781087072 / 2 ^ 43 := by
  unfold wordAbs; norm_num
private theorem wSub_hi : wordAbs 0x408628b76e3a7b61 = 6237217781087073 / 2 ^ 43 := by
  unfold wordAbs; norm_num

private theorem sub_lo : (6237217781087072 : ℝ) / 2 ^ 43 + 1 / 2 ^ 45 ≤ 1023 * Real.log 2 := by
  have h : (6237217781087072 / 2 ^ 43 + 1 / 2 ^ 45 : ℚ) ≤ 1023 * Mathri.Real.ln2Lo := by
    unfold Mathri.Real.ln2Lo; norm_num
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this
  linarith only [this, Mathri.Real.ln2_mem.1]
private theorem sub_hi : 1023 * Real.log 2 + 1 / 2 ^ 46 ≤ (6237217781087073 : ℝ) / 2 ^ 43 := by
  have h : (1023 * Mathri.Real.ln2Hi + 1 / 2 ^ 46 : ℚ) ≤ 6237217781087073 / 2 ^ 43 := by
    unfold Mathri.Real.ln2Hi; norm_num
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this
  linarith only [this, Mathri.Real.ln2_mem.2]

private theorem exp_split (a : ℝ) :
    2 * Real.exp (-a) = 2 ^ (-1022 : ℤ) * Real.exp (1023 * Real.log 2 - a) := by
  rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
  congr 1
  have : Real.exp (1023 * Real.log 2) = 2 ^ (1023 : ℤ) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf
  rw [this, ← zpow_add₀ (by norm_num)]; norm_num

/-- The word `wSubS` tests whether the result is normal. -/
private theorem sub_iff {a : Binary64} (fa : Fin64 a) (h26 : 26 ≤ val a) {T : ℝ}
    (hT : |T - 2 * Real.exp (-val a)| ≤ 2 * Real.exp (-val a) / 2 ^ 70) :
    ExecFloat.Binary.toNatBits a < wSubS.toNat ↔ (2 : ℝ) ^ (-1022 : ℤ) ≤ T := by
  have h0 : 0 < val a := by linarith only [h26]
  have hs : ExecFloat.Binary.toNatBits a < 2 ^ 63 := by
    by_contra hc
    exact absurd ((val_word_sign a fa).2.1 (not_lt.1 hc)) (not_le.2 h0)
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a := Nat.mod_eq_of_lt hs
  have hP := two_zpow_pos (-1022)
  rw [exp_split] at hT
  obtain ⟨t1, t2⟩ := abs_le.1 hT
  rw [show wSubS.toNat = 0x408628b76e3a7b61 from rfl]
  constructor
  · intro h
    have hb := Mathri.Exp.word_le fa (c := 0x408628b76e3a7b60) (by norm_num) (by omega)
    rw [wSub_lo, abs_of_pos h0] at hb
    have he := Real.add_one_le_exp (1023 * Real.log 2 - val a)
    have h1 : 1 + 1 / 2 ^ 45 ≤ Real.exp (1023 * Real.log 2 - val a) := by
      linarith only [he, hb, sub_lo]
    have h2 := mul_le_mul_of_nonneg_left h1 hP.le
    generalize (2 : ℝ) ^ (-1022 : ℤ) = P at *
    generalize Real.exp (1023 * Real.log 2 - val a) = Z at *
    norm_num at *; linarith only [t1, h2, hP]
  · intro h
    by_contra hc
    have hb := word_ge fa (c := 0x408628b76e3a7b61) (by norm_num) (by rw [hm]; exact hc)
    rw [wSub_hi, abs_of_pos h0] at hb
    have he := Real.add_one_le_exp (-(1023 * Real.log 2 - val a))
    have h1 : Real.exp (1023 * Real.log 2 - val a) ≤ 1 - 1 / 2 ^ 47 := by
      have h3 : 1 + 1 / 2 ^ 46 ≤ Real.exp (-(1023 * Real.log 2 - val a)) := by
        linarith only [he, hb, sub_hi]
      rw [Real.exp_neg] at h3
      have := inv_anti₀ (by norm_num) h3
      rw [inv_inv] at this
      exact this.trans (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 hP.le
    generalize (2 : ℝ) ^ (-1022 : ℤ) = P at *
    generalize Real.exp (1023 * Real.log 2 - val a) = Z at *
    norm_num at *; linarith only [t2, h2, hP, h]

set_option maxRecDepth 100000 in
/-- **`2·e^-a` for a value `T` within `2^-70` of it**: `bigK` is within an ulp of `T`. -/
theorem bigK_spec {ker : Ker64} {a : Binary64} (fa : Fin64 a) (h26 : 26 ≤ val a)
    (hhi : val a < 1075 * Real.log 2) (hK : E64KerOK (-val a / Real.log 2) (ker (-a))) {T : ℝ}
    (hT : |T - 2 * Real.exp (-val a)| ≤ 2 * Real.exp (-val a) / 2 ^ 70) :
    Fin64 (bigK ker a) ∧ |val (bigK ker a) - T| ≤ ulp T := by
  have hL := Mathri.Real.log2_pos
  have hiff := sub_iff fa h26 hT
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr, -⟩ := hK
  set Y := -val a / Real.log 2 with hY
  have hY1 : -1075 < Y := by rw [hY, lt_div_iff₀ hL]; linarith only [hhi]
  have hY2 : Y ≤ -26 := by
    have := Real.log_two_lt_d9
    rw [hY, div_le_iff₀ hL]; linarith only [this, h26]
  have hexp : Real.exp (-val a) = (2 : ℝ) ^ Y := Mathri.Real.exp_eq_two_rpow _
  obtain ⟨g1, -, g3⟩ := e64T h1 h2
  have g1' : 3 / 4 ≤ (2 : ℝ) ^ (Y - ie) := by
    have h3 := Mathri.Real.two_rpow_le (show -(1 / 4096 : ℝ) ≤ Y - ie by linarith only [h2])
    refine le_trans ?_ h3
    rw [Mathri.Real.two_rpow_eq]
    have := Real.add_one_le_exp (-(1 / 4096) * Real.log 2)
    have := Real.log_two_lt_d9
    linarith
  have g2' : (2 : ℝ) ^ (Y - ie) ≤ 2 * (1 - 1 / 2 ^ 16) :=
    (Mathri.Real.two_rpow_le (by linarith only [h1])).trans rpow_16384
  set t0 := (2 : ℝ) ^ (Y - ie) with ht0
  have hP := two_zpow_pos (ie + 1)
  have hP' : (2 : ℝ) ^ (ie + 1) = 2 * 2 ^ ie := by rw [zpow_add_one₀ (by norm_num)]; ring
  have hTe : 2 * Real.exp (-val a) = t0 * 2 ^ (ie + 1) := by rw [hexp, g3, hP']; ring
  rw [hTe] at hT
  -- `T = t·2^(ie+1)`, `t` near `t0`
  set t := T / 2 ^ (ie + 1) with ht
  have hTt : T = t * 2 ^ (ie + 1) := by rw [ht]; field_simp
  have htt : |t - t0| ≤ t0 / 2 ^ 70 := by
    have e : T - t0 * 2 ^ (ie + 1) = (t - t0) * 2 ^ (ie + 1) := by rw [hTt]; ring
    rw [e, abs_mul, abs_of_pos hP, show t0 * 2 ^ (ie + 1) / 2 ^ 70 = t0 / 2 ^ 70 * 2 ^ (ie + 1) by ring]
      at hT
    exact le_of_mul_le_mul_right hT hP
  obtain ⟨d1, d2⟩ := abs_le.1 htt
  obtain ⟨e1, e2⟩ := abs_le.1 herr
  have ht1 : 1 / 2 ≤ t := by norm_num at *; linarith only [d1, g1']
  have ht2 : t ≤ 2 * (1 - 1 / 2 ^ 17) := by norm_num at *; linarith only [d2, g2']
  have herr' : |val (ker (-a)).1 + val (ker (-a)).2.1 - t| ≤ 1 / 2 ^ 60 * t := by
    norm_num at *
    rw [abs_le]; constructor <;> linarith only [d1, d2, e1, e2, g1']
  have hie1 : -1075 ≤ ie + 1 := by
    have : (-1077 : ℝ) < ie := by linarith only [h1, hY1]
    have : (-1077 : ℤ) < ie := by exact_mod_cast this
    omega
  have hie2 : ie + 1 ≤ 0 := by
    have : (ie : ℝ) < -24 := by linarith only [h2, hY2]
    have : ie < -24 := by exact_mod_cast this
    omega
  unfold bigK e64MainG scaleF bigKer
  simp only [word64_toNat, sb_succ hsb]
  by_cases hs : ExecFloat.Binary.toNatBits a < wSubS.toNat
  · simp only [hs, ite_true]
    exact near_normal ht1 ht2 hTt (hiff.1 hs) hie2 (by norm_num) (by norm_num) fth ffl herr'
  · simp only [hs, ite_false]
    exact near_sub ht1 ht2 hTt (not_le.1 (mt hiff.2 hs)) hie1 (by norm_num) (by norm_num) fth ffl herr'

end Mathri.Special.Sech
