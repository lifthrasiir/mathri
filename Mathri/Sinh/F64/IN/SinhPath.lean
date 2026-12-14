/-
The fast paths of the binary64 `sinh_in` on `a = |x|` return a non-finite value or a strict
truncation of `sinh |x|`: the polynomial path (`shInPoly_ok`), the middle path (`shInMid_ok`, with
`4^X = e^(2a) ≥ (1 + a)^2 ≥ 9/8`), and the big path of `cosh_in` with `σ = -1` (`shInBig_ok`), as
`Mathri.Sinh.shPolyCR_path`, `shMidCR_pathK` and `shBigCR_pathK`.
-/
module

public import Mathri.Sinh.F64.IN.FastShPoly
public import Mathri.Sinh.F64.IN.FastShMid
public import Mathri.Sinh.F64.IN.FastCosh
public import Mathri.Sinh.F64.Spec
import Mathri.Sinh.F64.CR.AccPath
import Mathri.Sinh.F64.SinhSpec
import Mathri.Sinh.F64.IN.SinhAccPath
import Mathri.Exp.F64.Spec
import Mathri.F64.Abs
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The polynomial path, `2^-26 ≤ |x| < 1/16`. -/
theorem shInPoly_ok {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000000000000) :
    ¬ Fin64 (shPolyIn (ExecFloat.Binary.abs x)) ∨
      TruncOK (shPolyIn (ExecFloat.Binary.abs x)) (Real.sinh |val x|) := by
  have ha1 := word_ge hx (c := 0x3e50000000000000) (by norm_num) hw1
  rw [wordAbs_tinyC] at ha1
  have ha2 := (word_cmp hx (c := 0x3fb0000000000000) (by norm_num)).1 hw2
  rw [wordAbs_polyIn] at ha2
  have fa := abs_fin hx
  have va := val_abs hx
  have := shPolyIn_spec fa (by rw [va]; norm_num; linarith only [ha1]) (by rw [va]; exact ha2.le)
  rwa [va] at this

set_option maxRecDepth 100000 in
/-- The middle path, `1/16 ≤ |x| < 26`. -/
theorem shInMid_ok {ker : Ker64} (hK : ChKerGood ker) {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000000000000)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000) :
    ¬ Fin64 (shMidInK ker (ExecFloat.Binary.abs x)) ∨
      TruncOK (shMidInK ker (ExecFloat.Binary.abs x)) (Real.sinh |val x|) := by
  have hL1 := chLog2_gt
  have hL0 : 0 < Real.log 2 := by linarith only [hL1]
  have ha1 := word_ge hx (c := 0x3fb0000000000000) (by norm_num) hw1
  rw [wordAbs_polyIn] at ha1
  have ha := (word_cmp hx (c := 0x403a000000000000) (by norm_num)).1 hw
  rw [wordAbs_mid] at ha
  have fa := abs_fin hx
  have va := val_abs hx
  have h0 := abs_nonneg (val x)
  have kp := hK _ fa (by rw [va]; nlinarith only [h0, hL0]) (by rw [va]; nlinarith only [ha, hL1])
  have kn := hK _ (neg_fin fa) (by rw [val_neg fa, va]; nlinarith only [ha, hL1])
    (by rw [val_neg fa, va]; nlinarith only [h0, hL0])
  rw [va] at kp
  rw [val_neg fa, va, neg_div] at kn
  have hX2 : 9 / 8 ≤ (2 : ℝ) ^ (|val x| / Real.log 2) * 2 ^ (|val x| / Real.log 2) := by
    rw [← Mathri.Real.exp_eq_two_rpow]
    have := Real.add_one_le_exp |val x|
    nlinarith only [this, ha1]
  rw [sinh_two]
  exact shMidInK_spec kp kn (div_nonneg h0 hL0.le) (by rw [div_le_iff₀ hL0]; linarith only [ha, hL1]) hX2

set_option maxRecDepth 100000 in
/-- The big path, `26 ≤ |x|` up to the overflow word. -/
theorem shInBig_ok {ker : Ker64} {sq : Binary64 → Binary64} (hK : ChKerGood ker)
    (hsq : SqGood sq) {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x408633ce8fb9f87d) :
    ¬ Fin64 (chBigInK ker sq (ExecFloat.Binary.abs x)) ∨
      TruncOK (chBigInK ker sq (ExecFloat.Binary.abs x)) (Real.sinh |val x|) := by
  have hL1 := chLog2_gt
  have hL2 := chLog2_lt
  have hL0 : 0 < Real.log 2 := by linarith only [hL1]
  have ha1 := word_ge hx (c := 0x403a000000000000) (by norm_num) hw1
  rw [wordAbs_mid] at ha1
  have ha2 := word_le hx (c := 0x408633ce8fb9f87d) (by norm_num) hw2
  rw [wordAbs_hiC'] at ha2
  have fa := abs_fin hx
  have va := val_abs hx
  obtain ⟨fh2, vh2⟩ := half64_spec
  have hb1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val (ExecFloat.Binary.abs x)| := by
    rw [va, abs_abs]; exact le_trans m1022_le (by linarith only [ha1])
  have hb2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val (ExecFloat.Binary.abs x) * 2 ^ (-1 : ℤ)| := by
    rw [va, abs_mul, abs_abs, abs_of_pos (two_zpow_pos _)]
    exact le_trans m1022_le (by norm_num; linarith only [ha1])
  have hmax : |val x| ≤ 711 := by linarith only [ha2]
  have fh : Fin64 (ExecFloat.Binary.abs x * d64 wHalf64) := mul_fin fa fh2 (by
    rw [vh2, va, abs_mul, abs_abs]
    refine le_trans ?_ (show (2 : ℝ) ^ 10 ≤ 2 ^ (1023 : ℤ) from le_of_eq_of_le (by norm_num)
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (10 : ℤ) ≤ 1023)))
    norm_num; linarith only [hmax])
  have vh : val (ExecFloat.Binary.abs x * d64 wHalf64) = |val x| / 2 := by
    rw [mul_val fh, vh2, show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num,
      roundAt_mul_two_zpow (-1) hb1 hb2, roundAt_of_onGrid (onGrid_val fa), va]
    norm_num; ring
  have h0 := abs_nonneg (val x)
  have kp := hK _ fh (by rw [vh]; nlinarith only [h0, hL0]) (by rw [vh]; nlinarith only [hmax, hL1])
  rw [vh, div_right_comm] at kp
  have := chBigInK_spec (σ := -1) hsq (by norm_num) kp
    (by rw [le_div_iff₀ hL0]; nlinarith only [ha1, hL2])
    (by rw [div_le_iff₀ hL0]; linarith only [ha2, hiC_le])
  rw [sinh_two, sub_eq_add_neg, ← neg_one_mul ((2 : ℝ) ^ (-(|val x| / Real.log 2)) / 2)]
  exact this

end Mathri.Sinh
