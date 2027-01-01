/-
`cotpi` in binary64 as MathriIR and its correctness, in round-to-nearest, with FMA or without:

    2^-60 ≤ |x| < 2^43     `Mathri.Special.Cotpi.F64.core`: minus the kernel of `tanpi` half a period on
    2^43 ≤ |x| < 2^52      the same at `x - 2·rint(x/2)`, exact, of the same parity
    2^-1026 < |x| < 2^-60  `1/(πx)` (`tinyP`)
    |x| ≤ 2^-1026          `±∞`: the pole at `±0`, else an overflow
    2^52 ≤ |x| finite      an integer: `±∞`, the sign that of `x` and the parity
    otherwise              NaN

All but the first are in a cold function.
-/
module

public import Mathri.Special.Cotpi.F64.Core
public import Mathri.Special.Cotpi.F64.Small
public import Mathri.Special.Cotpi.Red
public import Mathri.F64.Word
import Mathri.Pi.F64.FastRed
import Mathri.Tan.F64.TableRot
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Special.Cotpi.F64

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pi (wLoPi wSpanPi rowsOK ax_fast_iff)
open Mathri.Tan (tabRot)
open Mathri.Special.Cotpi.Data

set_option exponentiation.threshold 3000
set_option maxRecDepth 10000

/-! ## The program -/

/-- `±∞` with the sign bit of `s`. -/
def infS (s : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (s &&& 0x8000000000000000#64 ||| 0x7ff0000000000000#64).toNat

/-- `x` less an even integer, for `2^43 ≤ |x| < 2^52`. -/
def redTwo (x : Binary64) : Binary64 := tOf (x * d64 0x3fe0000000000000) + tOf (x * d64 0x3fe0000000000000)

/-- Outside `[2^-60, 2^43)`. -/
def slowF (b : Bool) (T W : List (BitVec 64)) (x : Binary64) : Binary64 :=
  if (absW x).toNat < (0x4330000000000000#64).toNat then
    if (absW x).toNat < (0x3c30000000000000#64).toNat then
      if (absW x).toNat < (0x0001000000000001#64).toNat then infS (bits64 x)
      else a64Sgn (tinyP (d64 (absW x).toNat)) x
    else core b T W (bits64 x) (redTwo x)
  else if (absW x).toNat < (0x7ff0000000000000#64).toNat then
    infS (bits64 x ^^^ (if (absW x).toNat < (0x4340000000000000#64).toNat then bits64 x <<< 63 else 0#64))
  else d64 0x7ff8000000000000

/-- The model. -/
def cF (b : Bool) (T W : List (BitVec 64)) (x : Binary64) : Binary64 :=
  if (absW x - wLoPi).toNat < wSpanPi.toNat then core b T W (bits64 x) x else slowF b T W x

/-- `infS`. -/
def infIR {Γ : List Ty} (s : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.or (.and s (.word 0x8000000000000000#64)) (.word 0x7ff0000000000000#64))

/-- The call of `coreIR`. -/
def coreCall (b : Bool) (T W : List (BitVec 64)) {Γ : List Ty} (ux : Exp Γ .u64) (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.u64, .f64]) (params := ["ux", "x"]) (if b then "cotpi_core" else "cotpi_core_nf") .hot
    (coreIR b T W) (.tcons ux (.tcons x .tnil))

/-- `slowF`, in the context `[x]`. -/
def slowIR (b : Bool) (T W : List (BitVec 64)) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  -- [ax, ux, x]
  .ite (.ult (v# 0) (.word 0x4330000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3c30000000000000#64))
      (.ite (.ult (v# 0) (.word 0x0001000000000001#64))
        (.note (.rem "|x| <= 2^-1026: the pole at 0, or an overflow.") <|
        .ite (.eq (v# 0) (.word 0#64)) (.flag .divByZero (.f64 0) (infIR (v# 1)))
          (.flag .overflow (.f64 0x7e70000000000000) (infIR (v# 1))))
        (.let_ "a" (.ofBits64 (v# 0)) <|
         .let_ "q" tinyIR <|
         .ofBits64 (.xor (.bits64 (v# 0)) (.and (v# 3) (.word 0x8000000000000000#64)))))
      (.note (.rem "2^43 <= |x| < 2^52: w = x - 2*rint(x/2) exactly.") <|
       .let_ "h" (.mul64 (v# 2) (.f64 0x3fe0000000000000)) <|
       .let_ "r" (.sub64 (v# 0) (.sub64 (.add64 (v# 0) (.f64 wSh)) (.f64 wSh))) <|
       .let_ "w" (.add64 (v# 0) (v# 0)) <|
       coreCall b T W (v# 4) (v# 0)))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
      (.note (.rem "|x| >= 2^52: an integer, even from 2^53 on.") <|
      .flag .divByZero (.f64 0) (infIR (.xor (v# 1)
        (.ite (.ult (v# 0) (.word 0x4340000000000000#64)) (.shl (v# 1) 63) (.word 0#64)))))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))

theorem slowIR_eval (b : Bool) (T W : List (BitVec 64)) (x : Binary64) :
    (slowIR b T W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = slowF b T W x := by
  unfold slowIR slowF infIR coreCall
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, tinyIR_eval, ite_self]
  exact if_congr Iff.rfl (if_congr Iff.rfl (if_congr Iff.rfl rfl rfl) (coreIR_eval b T W _ _)) (if_congr Iff.rfl rfl rfl)

/-- The program. -/
def cFn (b : Bool) (T W : List (BitVec 64)) (name slow : String) : Fn1D := ⟨name,
  .note (.rem "The main path: 2^-60 <= |x| < 2^43.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word wLoPi)) (.word wSpanPi)) true) (coreCall b T W (v# 1) (v# 2))
    (.call (ps := [.f64]) (params := ["x"]) slow .cold (slowIR b T W) (.tcons (v# 2) .tnil))⟩

theorem cFn_run (b : Bool) (T W : List (BitVec 64)) (name slow : String) (x : Binary64) :
    (cFn b T W name slow).run x = cF b T W x := by
  unfold cFn cF Fn1D.run Exp.eval coreCall
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  exact if_congr Iff.rfl (coreIR_eval b T W _ _) (slowIR_eval b T W x)

/-! ## The slow path -/

private theorem infS_word (s : BitVec 64) :
    ExecFloat.Binary.toNatBits (infS s) = 0x7ff0000000000000 + s.toNat / 2 ^ 63 * 2 ^ 63 := by
  have h := s.isLt
  have k : s &&& 0x8000000000000000#64 = (BitVec.ofNat 64 (s.toNat / 2 ^ 63)) <<< 63 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, BitVec.toNat_and,
      show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases (by omega : s.toNat / 2 ^ 63 = 0 ∨ s.toNat / 2 ^ 63 = 1) with e | e <;> rw [e] <;> decide
  unfold infS
  rw [toNatBits_ofNatBits64 _ (BitVec.isLt _), k]
  rcases (by omega : s.toNat / 2 ^ 63 = 0 ∨ s.toNat / 2 ^ 63 = 1) with e | e <;> rw [e] <;> decide

private theorem xor_top (u v : BitVec 64) : (u ^^^ v <<< 63).toNat / 2 ^ 63 = (u.toNat / 2 ^ 63 + v.toNat) % 2 := by
  have hu := u.isLt
  have e2 : (v <<< 63).toNat / 2 ^ 63 = v.toNat % 2 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_xor, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, e2, Nat.add_mod]
  rcases (by omega : u.toNat / 2 ^ 63 = 0 ∨ u.toNat / 2 ^ 63 = 1) with a | a <;>
    rcases (by omega : v.toNat % 2 = 0 ∨ v.toNat % 2 = 1) with c | c <;> rw [a, c] <;> decide

private theorem half_spec : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
  have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  push_cast at this; exact this

/-- The reduction by an even integer. -/
private theorem redTwo_spec {x : Binary64} (fx : Fin64 x) (h0 : 2 ^ 43 ≤ |val x|) (h1 : |val x| < 2 ^ 52) :
    ∃ K : ℤ, Fin64 (redTwo x) ∧ val (redTwo x) = val x - 2 * K ∧ |val (redTwo x)| ≤ 1 ∧
      (val (redTwo x) = 0 ∨ 1 / 2 ^ 9 ≤ |val (redTwo x)|) := by
  obtain ⟨fh, vh⟩ := half_spec
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) 43 (by exact_mod_cast h0)
  norm_num at hn
  have hN : |n| < 2 ^ 62 := by
    have : |((n : ℤ) : ℝ)| < 2 ^ 62 := by
      rw [hn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 512)] at h1; norm_num at h1 ⊢; linarith only [h1]
    exact_mod_cast this
  have gh : OnGrid (val x * (1 / 2)) := by
    obtain ⟨m, e, hm, h2, h3⟩ := onGrid_val fx
    refine ⟨m, e - 1, by rw [hm, zpow_sub_one₀ (by norm_num)]; ring, h2, ?_⟩
    by_contra hc
    have : (2 : ℝ) ^ e ≤ 2 ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hm' : |(m : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast h2.le
    have k := mul_le_mul hm' this (two_zpow_pos _).le (by norm_num)
    rw [hm, abs_mul, abs_of_pos (two_zpow_pos e)] at h0
    norm_num at k h0; linarith only [k, h0]
  have hb : |val x * (1 / 2)| < 2 ^ 51 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num at h1 ⊢; linarith only [h1]
  have fm : Fin64 (x * d64 0x3fe0000000000000) := mul_fin fx fh (by
    rw [vh]; exact big64 (hb.le.trans (by norm_num)))
  have vm : val (x * d64 0x3fe0000000000000) = val x * (1 / 2) := by
    rw [mul_val fm, vh]; exact roundAt_of_onGrid gh
  obtain ⟨K, k1, -, -, ft, vt⟩ := red_val fm (by rw [vm]; exact hb)
  rw [vm] at k1 vt
  have gt : OnGrid (val (tOf (x * d64 0x3fe0000000000000)) + val (tOf (x * d64 0x3fe0000000000000))) := by
    obtain ⟨m, e, hm, h2, h3⟩ := onGrid_val ft
    exact ⟨m, e + 1, by rw [hm, zpow_add_one₀ (by norm_num)]; ring, h2, by omega⟩
  have e2 : val (tOf (x * d64 0x3fe0000000000000)) + val (tOf (x * d64 0x3fe0000000000000)) = val x - 2 * K := by
    rw [vt]; ring
  have a1 : |val x - 2 * K| ≤ 1 := by
    rw [show val x - 2 * K = 2 * (val x * (1 / 2) - K) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [k1]
  obtain ⟨fw, vw⟩ := add_ex ft ft gt (by rw [e2]; exact a1.trans (by norm_num))
  rw [e2] at vw
  refine ⟨K, fw, vw, by rw [show val (redTwo x) = _ from vw]; exact a1, ?_⟩
  rw [show val (redTwo x) = _ from vw]
  have e3 : val x - 2 * K = ((n - 1024 * K : ℤ) : ℝ) / 2 ^ 9 := by rw [hn]; push_cast; ring
  rw [e3]
  by_cases hz : n - 1024 * K = 0
  · left; rw [hz]; norm_num
  · right
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 9)]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz

private theorem cot_shift (x : ℝ) (K : ℤ) : cotpiR (x - K) = cotpiR x := by
  unfold cotpiR
  rw [mul_sub, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, mul_comm Real.pi (K : ℝ), Real.cos_sub_int_mul_pi,
    Real.sin_sub_int_mul_pi, mul_div_mul_left _ _ (by
      rcases Int.even_or_odd K with h | h <;> simp [h.neg_one_zpow])]

private theorem cot_neg (x : ℝ) : cotpiR (-x) = -cotpiR x := by
  unfold cotpiR
  rw [mul_neg, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

/-- What a result owes to `Spec64` at a finite `x`. -/
def OKat (x y : Binary64) : Prop :=
  ((∀ n : ℤ, 2 * val x ≠ n) → Close64 y (cotpiR (val x)) 0) ∧
  (∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits y =
    0x7ff0000000000000 + (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
  (∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits y = n.natAbs % 2 * 2 ^ 63)

section
variable (b : Bool) {T : D1Tab} (hok : T.ok = true)
  (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hr : tabRot T.ws = true)
  {W : List (BitVec 64)} {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true)
include hok hcr hr hW

private theorem fast_ok {x : Binary64} (fx : Fin64 x) (h0 : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x|) (h1 : |val x| < 2 ^ 43) :
    OKat x (core b T.ws W (bits64 x) x) := by
  obtain ⟨a1, a2, a3⟩ := core_spec b hok hcr hr hW (bits64 x) fx h0 h1
  rw [sp64_bits] at a2
  exact ⟨fun h => Or.inl (by rw [zpow_zero, one_mul]; exact a1 h), a2, a3⟩

private theorem mid_ok {x : Binary64} (fx : Fin64 x) (h0 : 2 ^ 43 ≤ |val x|) (h1 : |val x| < 2 ^ 52) :
    OKat x (core b T.ws W (bits64 x) (redTwo x)) := by
  obtain ⟨K, fw, vw, w1, hw⟩ := redTwo_spec fx h0 h1
  rcases hw with hw | hw
  · have z := core_zero b T.ws W (bits64 x) fw hw
    rw [sp64_bits] at z
    rw [hw] at vw
    have vx : val x = ((2 * K : ℤ) : ℝ) := by push_cast; linarith only [vw]
    refine ⟨fun h => absurd ?_ (h (4 * K)), fun n hn => ?_, fun n hn => ?_⟩
    · rw [vx]; push_cast; ring
    · rw [z]
      have : n = 2 * K := by rw [vx] at hn; exact_mod_cast hn.symm
      have := toNatBits_lt64 x
      omega
    · rw [vx] at hn
      have : ((2 * n + 1 : ℤ) : ℝ) = ((4 * K : ℤ) : ℝ) := by push_cast at hn ⊢; linarith only [hn]
      have : 2 * n + 1 = 4 * K := by exact_mod_cast this
      omega
  · obtain ⟨a1, a2, a3⟩ := core_spec b hok hcr hr hW (bits64 x) fw (le_trans (by norm_num) hw)
      (w1.trans_lt (by norm_num))
    rw [sp64_bits] at a2
    have ec : cotpiR (val (redTwo x)) = cotpiR (val x) := by
      rw [vw, show (2 : ℝ) * K = ((2 * K : ℤ) : ℝ) by push_cast; ring, cot_shift]
    rw [ec] at a1
    refine ⟨fun h => Or.inl (by
      rw [zpow_zero, one_mul]
      exact a1 fun n hn => h (n + 4 * K) (by rw [vw] at hn; push_cast; linarith only [hn])), fun n hn => ?_, fun n hn => ?_⟩
    · rw [a2 (n - 2 * K) (by rw [vw, hn]; push_cast; ring)]
      have : (n - 2 * K).natAbs % 2 = n.natAbs % 2 := by omega
      rw [Nat.add_mod, this, ← Nat.add_mod]
    · rw [a3 (n - 2 * K) (by rw [vw, hn]; push_cast; ring)]
      have : (n - 2 * K).natAbs % 2 = n.natAbs % 2 := by omega
      rw [this]
end

/-- From `2^52` up. -/
private theorem big_ok {x : Binary64} (fx : Fin64 x) (h : ¬ (absW x).toNat < (0x4330000000000000#64).toNat) :
    OKat x (infS (bits64 x ^^^ (if (absW x).toNat < (0x4340000000000000#64).toNat then bits64 x <<< 63 else 0#64))) := by
  have key : ∃ n : ℤ, val x = n ∧ (((bits64 x ^^^ (if (absW x).toNat < (0x4340000000000000#64).toNat then
      bits64 x <<< 63 else 0#64)).toNat / 2 ^ 63 : ℕ) =
        (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2) := by
    have hw := toNatBits_lt64 x
    have hf := word_fin fx
    rw [sp64_absW, show (0x4330000000000000#64).toNat = 0x4330000000000000 from rfl] at h
    have v := val_of_word x fx (by omega)
    rw [sp64_absW, show (0x4340000000000000#64).toNat = 0x4340000000000000 from rfl]
    set w := ExecFloat.Binary.toNatBits x with hwd
    have sg : ∀ m : ℕ, (if w / 2 ^ 63 = 1 then (-1 : ℝ) else 1) * m =
        (((if w / 2 ^ 63 = 1 then -1 else 1) * (m : ℤ) : ℤ) : ℝ) := fun m => by split_ifs <;> push_cast <;> ring
    have sa : ∀ m : ℕ, ((if w / 2 ^ 63 = 1 then -1 else 1) * (m : ℤ) : ℤ).natAbs = m := fun m => by
      split_ifs <;> simp
    by_cases h2 : w % 2 ^ 63 < 0x4340000000000000
    · have e : w / 2 ^ 52 % 2048 = 1075 := by omega
      rw [e, show ((1075 : ℕ) : ℤ) - 1075 = 0 by norm_num, zpow_zero, mul_one, sg] at v
      refine ⟨_, v, ?_⟩
      rw [ite_eq_left h2, xor_top, sp64_bits, sa]
      omega
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, w / 2 ^ 52 % 2048 = 1076 + j := ⟨w / 2 ^ 52 % 2048 - 1076, by omega⟩
      rw [hj, show ((1076 + j : ℕ) : ℤ) - 1075 = ((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        show (2 : ℝ) ^ (j + 1) = ((2 ^ (j + 1) : ℕ) : ℝ) by push_cast; ring, mul_assoc, ← Nat.cast_mul, sg] at v
      refine ⟨_, v, ?_⟩
      have ev : (2 ^ 52 + w % 2 ^ 52) * 2 ^ (j + 1) % 2 = 0 := by
        rw [show (2 ^ 52 + w % 2 ^ 52) * 2 ^ (j + 1) = (2 ^ 52 + w % 2 ^ 52) * 2 ^ j * 2 by ring]; exact Nat.mul_mod_left _ _
      rw [ite_eq_right h2, sa, BitVec.xor_zero, sp64_bits, Nat.add_mod, ev]
      omega
  obtain ⟨n, hn, hk⟩ := key
  refine ⟨fun h' => absurd ?_ (h' (2 * n)), fun m hm => ?_, fun m hm => ?_⟩
  · rw [hn]; push_cast; ring
  · have : m = n := by rw [hn] at hm; exact_mod_cast hm.symm
    rw [infS_word, hk, this]
  · rw [hn] at hm
    have : ((2 * m + 1 : ℤ) : ℝ) = ((2 * n : ℤ) : ℝ) := by push_cast; linarith only [hm]
    have : 2 * m + 1 = 2 * n := by exact_mod_cast this
    omega

private theorem close_neg {z : Binary64} {F : ℝ} (hF : 0 < F) (h : Close64 z F 0) : Close64 (-z) (-F) 0 := by
  have hu : ulp (-F) = ulp F :=
    le_antisymm (Model.ulpAt_mono fmt (by rw [abs_neg])) (Model.ulpAt_mono fmt (by rw [abs_neg]))
  rcases h with ⟨hf, hb⟩ | ⟨hi, hb⟩
  · refine Or.inl ⟨neg_fin hf, ?_⟩
    rw [val_neg hf, hu, ← neg_sub', abs_neg]; exact hb
  · refine Or.inr ⟨?_, by rw [abs_neg, hu]; exact hb⟩
    rw [hi]
    unfold infOf64
    rw [ite_eq_right (not_lt.2 hF.le), ite_eq_left (by linarith only [hF])]
    decide +kernel

/-- `r` or `-r`, by the sign of `x`. -/
private theorem sgn_cases (r x : Binary64) :
    (ExecFloat.Binary.toNatBits x < 2 ^ 63 → a64Sgn r x = r) ∧ (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x → a64Sgn r x = -r) := by
  have hw := toNatBits_lt64 x
  have k : bits64 x &&& wSgn64 = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0#64 else 0x8000000000000000#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, sp64_bits, show wSgn64.toNat = 2 ^ 63 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [ite_eq_left h, (by omega : ExecFloat.Binary.toNatBits x / 2 ^ 63 = 0)]; decide
    · rw [ite_eq_right h, (by omega : ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1)]; decide
  constructor <;> intro h <;> unfold a64Sgn <;> rw [k]
  · rw [ite_eq_left h, BitVec.xor_zero, sp64_bits, ExecFloat.Binary.ofNatBits_toNatBits]
  · rw [ite_eq_right (not_lt.2 h)]; exact sp64_xor_neg r

/-- `|x|` from its word. -/
private theorem abs_spec {x : Binary64} (fx : Fin64 x) : Fin64 (d64 (absW x).toNat) ∧ val (d64 (absW x).toNat) = |val x| := by
  have e : d64 (absW x).toNat = ExecFloat.Binary.abs x := by rw [abs_eq_word, sp64_absW]
  rw [e]; exact ⟨abs_fin fx, val_abs fx⟩

private theorem w60 : wordAbs 0x3c30000000000000 = 2 ^ (-60 : ℤ) := by unfold wordAbs; norm_num
private theorem w52 : wordAbs 0x4330000000000000 = 2 ^ (52 : ℤ) := by unfold wordAbs; norm_num

/-- Subnormals up to `2^-1026` and beyond. -/
private theorem w1026 {x : Binary64} (fx : Fin64 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x0001000000000001 → |val x| ≤ 2 ^ (-1026 : ℤ)) ∧
    (0x0001000000000001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 → 2 ^ (-1026 : ℤ) ≤ |val x|) := by
  have hw := toNatBits_lt64 x
  have sub : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52 →
      |val x| = ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ) := fun h => by
    have v := val_of_word_sub x (by omega)
    rw [(by omega : ExecFloat.Binary.toNatBits x % 2 ^ 52 = ExecFloat.Binary.toNatBits x % 2 ^ 63)] at v
    rw [v, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _), Nat.abs_cast]
    split_ifs <;> simp
  have e : (2 : ℝ) ^ (-1026 : ℤ) = 2 ^ 48 * 2 ^ (-1074 : ℤ) := by
    rw [show (-1026 : ℤ) = 48 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  constructor <;> intro h
  · rw [sub (by omega), e]
    refine mul_le_mul_of_nonneg_right ?_ (two_zpow_pos _).le
    exact_mod_cast (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 2 ^ 48)
  · by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
    · rw [sub h2, e]
      refine mul_le_mul_of_nonneg_right ?_ (two_zpow_pos _).le
      exact_mod_cast (by omega : 2 ^ 48 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    · have k : wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) := by unfold wordAbs; norm_num
      have c := word_cmp fx (c := 2 ^ 52) le_rfl
      rw [k] at c
      refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1026 : ℤ) ≤ -1022)).trans ?_
      rcases (not_lt.1 h2).lt_or_eq with h3 | h3
      · exact (c.2.2 h3).le
      · exact (c.2.1 h3.symm).ge

/-- Up to `2^-1026`. -/
private theorem zero_ok {x : Binary64} (fx : Fin64 x) (h : |val x| ≤ 2 ^ (-1026 : ℤ)) : OKat x (infS (bits64 x)) := by
  have hw := toNatBits_lt64 x
  have hlt : |val x| < 1 / 2 := h.trans_lt (lt_of_le_of_lt
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1026 : ℤ) ≤ -2)) (by norm_num))
  have h' := abs_lt.1 hlt
  refine ⟨fun hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · have h0 : val x ≠ 0 := fun h => hn 0 (by rw [h]; norm_num)
    have hp : 0 < |val x| := abs_pos.2 h0
    have ut : Real.pi * |val x| ≤ 1 / 2 ^ 58 := by
      have := mul_le_mul Real.pi_le_four (h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1026 : ℤ) ≤ -60)))
        hp.le (by norm_num)
      refine this.trans ?_; norm_num
    have hc := cot_tiny (mul_pos Real.pi_pos hp) ut
    change |_ - cotpiR (|val x|)| ≤ _ at hc
    have hbig : 5 / 4 * 2 ^ 1024 ≤ 1 / (Real.pi * |val x|) := by
      rw [le_div_iff₀ (mul_pos Real.pi_pos hp)]
      have a := mul_le_mul (by linarith only [Real.pi_lt_d2] : Real.pi ≤ 16 / 5) h hp.le (by norm_num)
      refine (mul_le_mul_of_nonneg_left a (by positivity)).trans (le_of_eq ?_)
      rw [show (2 : ℝ) ^ 1024 = 2 ^ (1024 : ℤ) by norm_cast,
        show (5 : ℝ) / 4 * 2 ^ (1024 : ℤ) * (16 / 5 * 2 ^ (-1026 : ℤ)) = 4 * (2 ^ (1024 : ℤ) * 2 ^ (-1026 : ℤ)) by ring,
        ← zpow_add₀ (by norm_num)]
      norm_num
    have T0 : (0 : ℝ) < 2 ^ 1024 := by positivity
    have hC : 2 ^ 1024 ≤ cotpiR (|val x|) := by
      have := (abs_le.1 hc).2
      generalize 1 / (Real.pi * |val x|) = V at *
      generalize (2 : ℝ) ^ 1024 = T at *
      norm_num at this; linarith only [this, hbig, T0]
    have cl : Close64 (d64 0x7ff0000000000000) (cotpiR (|val x|)) 0 := by
      refine Or.inr ⟨?_, ?_⟩
      · unfold infOf64; rw [ite_eq_right (not_lt.2 (T0.le.trans hC))]
      · rw [abs_of_nonneg (T0.le.trans hC), zpow_zero, one_mul, max64_def]
        have u0 : 0 ≤ ulp (cotpiR (|val x|)) := (mul_nonneg (two_zpow_pos _).le (abs_nonneg _)).trans (ulp_ge _)
        have : (0 : ℝ) < 2 ^ 971 := by positivity
        linarith only [hC, u0, this]
    obtain ⟨sp, sn, -, -⟩ := val_word_sign x fx
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have e : infS (bits64 x) = d64 0x7ff0000000000000 := by
        rw [← ExecFloat.Binary.ofNatBits_toNatBits (infS (bits64 x)), infS_word, sp64_bits,
          (by omega : ExecFloat.Binary.toNatBits x / 2 ^ 63 = 0)]
        decide +kernel
      rwa [e, ← abs_of_nonneg (sp hs)]
    · have e : infS (bits64 x) = -d64 0x7ff0000000000000 := by
        rw [← ExecFloat.Binary.ofNatBits_toNatBits (infS (bits64 x)), infS_word, sp64_bits,
          (by omega : ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1)]
        decide +kernel
      have := close_neg (lt_of_lt_of_le T0 hC) cl
      rwa [← e, ← cot_neg, abs_of_nonpos (sn (not_lt.1 hs)), neg_neg] at this
  · rw [infS_word, sp64_bits]
    have k : |((n : ℤ) : ℝ)| < 1 := by rw [← hn]; exact hlt.trans (by norm_num)
    have : |n| < 1 := by exact_mod_cast k
    have : n = 0 := by rw [abs_lt] at this; omega
    subst this
    simp only [Int.natAbs_zero, add_zero]
    omega
  · have a : (-1 : ℝ) < (n : ℝ) := by linarith only [h'.1, hn]
    have c : (n : ℝ) < 0 := by linarith only [h'.2, hn]
    have a' : (-1 : ℤ) < n := by exact_mod_cast a
    have c' : n < 0 := by exact_mod_cast c
    omega

/-- Between `2^-1026` and `2^-60`. -/
private theorem tiny_ok {x : Binary64} (fx : Fin64 x) (h0 : 2 ^ (-1026 : ℤ) ≤ |val x|) (h1 : |val x| ≤ 2 ^ (-60 : ℤ)) :
    OKat x (a64Sgn (tinyP (d64 (absW x).toNat)) x) := by
  obtain ⟨fa, va⟩ := abs_spec fx
  obtain ⟨C, cl⟩ := tinyP_spec fa (by rw [va]; exact h0) (by rw [va]; exact h1)
  rw [va] at C cl
  have hp : 0 < |val x| := lt_of_lt_of_le (two_zpow_pos _) h0
  have hlt : |val x| < 1 / 2 := h1.trans_lt (by norm_num)
  have h' := abs_lt.1 hlt
  obtain ⟨sp, sn, -, -⟩ := val_word_sign x fx
  obtain ⟨g1, g2⟩ := sgn_cases (tinyP (d64 (absW x).toNat)) x
  refine ⟨fun hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rwa [g1 hs, ← abs_of_nonneg (sp hs)]
    · have := close_neg C cl
      rwa [← g2 (not_lt.1 hs), ← cot_neg, abs_of_nonpos (sn (not_lt.1 hs)), neg_neg] at this
  · have k : |((n : ℤ) : ℝ)| < 1 := by rw [← hn]; exact hlt.trans (by norm_num)
    have : |n| < 1 := by exact_mod_cast k
    have : n = 0 := by rw [abs_lt] at this; omega
    rw [hn, this] at hp; norm_num at hp
  · have a : (-1 : ℝ) < (n : ℝ) := by linarith only [h'.1, hn]
    have c : (n : ℝ) < 0 := by linarith only [h'.2, hn]
    have a' : (-1 : ℤ) < n := by exact_mod_cast a
    have c' : n < 0 := by exact_mod_cast c
    omega

/-- The slow path at a finite `x`. -/
private theorem slow_ok (b : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hr : tabRot T.ws = true)
    {W : List (BitVec 64)} {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) {x : Binary64} (fx : Fin64 x)
    (hf : ¬ ((2 : ℝ) ^ (-60 : ℤ) ≤ |val x| ∧ |val x| < 2 ^ 43)) : OKat x (slowF b T.ws W x) := by
  have aw := sp64_absW x
  unfold slowF
  by_cases h1 : (absW x).toNat < (0x4330000000000000#64).toNat
  · rw [ite_eq_left h1]
    by_cases h2 : (absW x).toNat < (0x3c30000000000000#64).toNat
    · rw [ite_eq_left h2]
      by_cases h3 : (absW x).toNat < (0x0001000000000001#64).toNat
      · rw [ite_eq_left h3]
        rw [aw] at h3
        exact zero_ok fx ((w1026 fx).1 h3)
      · rw [ite_eq_right h3]
        have c60 := (word_cmp fx (c := 0x3c30000000000000) (by norm_num)).1 (by rw [← aw]; exact h2)
        rw [w60] at c60
        rw [aw] at h3
        exact tiny_ok fx ((w1026 fx).2 (not_lt.1 h3)) c60.le
    · rw [ite_eq_right h2]
      have c52 := (word_cmp fx (c := 0x4330000000000000) (by norm_num)).1 (by rw [← aw]; exact h1)
      have c60 := (word_cmp fx (c := 0x3c30000000000000) (by norm_num)).2
      rw [w52] at c52; rw [w60, ← aw] at c60
      have a1 : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x| := by
        rcases (not_lt.1 h2).lt_or_eq with h | h
        · exact (c60.2 h).le
        · exact (c60.1 h.symm).ge
      exact mid_ok b hok hcr hr hW fx (not_lt.1 fun hc => hf ⟨a1, hc⟩) (by exact_mod_cast c52)
  · rw [ite_eq_right h1, ite_eq_left (by rw [aw]; exact word_fin fx)]
    exact big_ok fx h1

/-- **The program is within one ulp of `cot(πx)`**, with the poles and the zeros of `Spec64`. -/
theorem cFn_spec (b : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hr : tabRot T.ws = true)
    {W : List (BitVec 64)} {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) (name slow : String) :
    Spec64 (cFn b T.ws W name slow).run 0 := by
  rw [show (cFn b T.ws W name slow).run = cF b T.ws W from funext (cFn_run b T.ws W name slow)]
  have key : ∀ x, Fin64 x → OKat x (cF b T.ws W x) := by
    intro x fx
    have F := ax_fast_iff fx
    unfold cF
    by_cases hf : (absW x - wLoPi).toNat < wSpanPi.toNat
    · rw [ite_eq_left hf]
      exact fast_ok b hok hcr hr hW fx (F.1 hf).1 (F.1 hf).2
    · rw [ite_eq_right hf]
      exact slow_ok b hok hcr hr hW fx fun h => hf (F.2 h)
  refine ⟨fun x hx => (key x hx).1, fun x hx => (key x hx).2.1, fun x hx => (key x hx).2.2, fun x hx => ?_⟩
  have h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := fun h => hx (fin_of_magword h)
  have e1 : ¬ (absW x - wLoPi).toNat < wSpanPi.toNat := by
    rw [BitVec.toNat_sub, sp64_absW, show wLoPi.toNat = 0x3c30000000000000 from rfl,
      show wSpanPi.toNat = 0x0670000000000000 from rfl]
    omega
  unfold cF slowF
  rw [ite_eq_right e1, ite_eq_right (by
    rw [sp64_absW, show (0x4330000000000000#64).toNat = 0x4330000000000000 from rfl]; omega), ite_eq_right (by
    rw [sp64_absW]; exact h)]
  decide +kernel

end Mathri.Special.Cotpi.F64
