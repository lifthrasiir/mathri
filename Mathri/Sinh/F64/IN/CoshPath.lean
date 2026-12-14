/-
The paths of the binary64 `cosh_in` on `a = |x|`: the fast paths return a non-finite value or a
strict truncation of `cosh x` (`chInMid_ok`, `chInBig_ok`, as `Mathri.Sinh.chMidCR_pathK` and
`chBigCR_pathK`), and the accurate path a strict truncation, from the axiom
`Mathri.TMD.cosh_in_tmd` (`chAccPathIn_spec`, as `Mathri.Sinh.chAccPathF_spec`).
-/
module

public import Mathri.Sinh.F64.IN.FastCosh
public import Mathri.Sinh.F64.IN.CoshAcc
public import Mathri.Sinh.F64.IN.TMD
public import Mathri.Exp.F64.CR.AccRed
public import Mathri.Sinh.F64.Spec
import Mathri.Sinh.F64.CR.AccPath
import Mathri.Exp.F64.Spec
import Mathri.F64.Abs
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 100000 in
/-- The middle path, `2^-26 ≤ |x| < 26`. -/
theorem chInMid_ok {ker : Ker64} (hK : ChKerGood ker) {x : Binary64} (hx : Fin64 x)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000) :
    ¬ Fin64 (chMidInK ker (ExecFloat.Binary.abs x)) ∨
      TruncOK (chMidInK ker (ExecFloat.Binary.abs x)) (Real.cosh (val x)) := by
  have hL1 := chLog2_gt
  have hL0 : 0 < Real.log 2 := by linarith only [hL1]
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
  rw [cosh_two]
  exact chMidInK_spec kp kn (div_nonneg h0 hL0.le) (by rw [div_le_iff₀ hL0]; linarith only [ha, hL1])

set_option maxRecDepth 100000 in
/-- The big path, `26 ≤ |x|` up to the overflow word. -/
theorem chInBig_ok {ker : Ker64} {sq : Binary64 → Binary64} (hK : ChKerGood ker)
    (hsq : SqGood sq) {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x408633ce8fb9f87d) :
    ¬ Fin64 (chBigInK ker sq (ExecFloat.Binary.abs x)) ∨
      TruncOK (chBigInK ker sq (ExecFloat.Binary.abs x)) (Real.cosh (val x)) := by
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
  have := chBigInK_spec (σ := 1) hsq (by norm_num) kp
    (by rw [le_div_iff₀ hL0]; nlinarith only [ha1, hL2])
    (by rw [div_le_iff₀ hL0]; linarith only [ha2, hiC_le])
  rw [one_mul] at this
  rw [cosh_two]; exact this

theorem wordAbs_tinyIn : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num

set_option maxRecDepth 100000 in
/-- **The accurate path of `cosh_in`** on `2^-26 ≤ |x|` below the overflow word, other than the
exceptions: its word program runs (`ChAccOK`) and truncates `cosh x` strictly. -/
theorem chAccPathIn_spec {I : ℕ} (hI : AE64Inst I) {D : A64Data} (hD : A64DataOK D = true)
    {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x408633ce8fb9f87d)
    (hne : ∀ h ∈ Mathri.TMD.coshInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) :
    ChAccOK I D (ExecFloat.Binary.toNatBits x % 2 ^ 63) ∧
      TruncOK (ExecFloat.Binary.ofNatBits (chAccInW D (ae64Red I (ExecFloat.Binary.toNatBits x % 2 ^ 63))
        (ae64Red I (ExecFloat.Binary.toNatBits x % 2 ^ 63 + 2 ^ 63)) % 2 ^ 63) : Binary64)
        (Real.cosh (val x)) := by
  have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hL1 := chLog2_gt
  have ha1 := word_ge hx (c := 0x3e50000000000000) (by norm_num) hw1
  rw [wordAbs_tinyIn] at ha1
  have ha2 := word_le hx (c := 0x408633ce8fb9f87d) (by norm_num) hw2
  rw [wordAbs_hiC'] at ha2
  have fa := abs_fin hx
  have va := val_abs hx
  set W := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hWd
  have hWa : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = W := toNatBits_abs64 x
  have hW63 : W < 2 ^ 63 := Nat.mod_lt _ (by positivity)
  set X := |val x| / Real.log 2 with hXd
  have hX1 : X ≤ 1025 - 1 / 2 ^ 44 := by rw [hXd, div_le_iff₀ hL0]; linarith only [ha2, hiC_le]
  have hX0 : 1 / 2 ^ 26 ≤ X := by
    rw [hXd, le_div_iff₀ hL0]
    have : Real.log 2 < 1 := by linarith only [chLog2_lt]
    nlinarith only [ha1, this, hL0]
  obtain ⟨hE1, hE2, hY1, hY2⟩ := ae64Red_spec_abs hI fa
    (by rw [va, abs_abs]; nlinarith only [ha2, hL1]) (by rw [va, abs_abs]; linarith only [ha1])
  rw [hWa] at hE1 hE2 hY1 hY2
  rw [va] at hY1 hY2
  set Yp := ae64Red I W with hYpd
  have hYp2 : Yp + 2 ≤ 2 ^ 140 := by
    have : (Yp : ℝ) + 2 ≤ ((2 ^ 140 : ℕ) : ℝ) := by push_cast; linarith only [hY1, hX1]
    exact_mod_cast this
  have hneg := ae64Red_neg I hW63 hYp2
  set Yn := ae64Red I (W + 2 ^ 63) with hYnd
  have hYn : (Yn : ℝ) = 2 ^ 140 - 2 - Yp := by
    have : ((Yn + Yp + 2 : ℕ) : ℝ) = ((2 ^ 140 : ℕ) : ℝ) := by rw [hneg]
    push_cast at this; linarith only [this]
  have e140 : (2 : ℝ) ^ 140 = 4096 * 2 ^ 128 := by norm_num
  have hn1 : (Yn : ℝ) ≤ (-X + 2048) * 2 ^ 128 := by rw [hYn]; linarith only [hY2, e140]
  have hn2 : (-X + 2048) * 2 ^ 128 ≤ (Yn : ℝ) + 2 := by rw [hYn]; linarith only [hY1, e140]
  -- the axiom, on `|x|`
  have hch := cosh_two (val x)
  have hca : Real.cosh (val (ExecFloat.Binary.abs x)) = Real.cosh (val x) := by
    rw [va, Real.cosh_abs]
  have hfar := Mathri.TMD.cosh_in_tmd.1 (ExecFloat.Binary.abs x) fa
    (by rw [va]; linarith only [ha1]) (by show _ < _; rw [hWa]; omega) (fun h hh => by rw [hWa]; exact hne h hh)
  rw [hca, hch, abs_of_pos (by positivity)] at hfar
  obtain ⟨hYp, hYn', hp1, hT, hie1, hie2, htr⟩ :=
    chAccIn_spec hD (Yp := Yp) (Yn := Yn) (X := X) hY1 hY2 hn1 hn2 hX0 hX1 hfar
  refine ⟨⟨hW63, hE1, hE2, hYp, hYn', hp1, hT, hie1, hie2⟩, ?_⟩
  rw [hch]; exact htr

end Mathri.Sinh
