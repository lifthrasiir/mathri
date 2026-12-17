/-
**`mathri_exp2m1_p0` is faithful** (`p0DFn_spec`), around any kernel of `exp2` that meets
`E64KerOK` (`Mathri.Exp2.E64KerGood`): the shell's word tests pick the path, and each path is
faithful on its range (`Mathri.Exp2m1.F64.Tiny`, `Mathri.Exp2m1.F64.Main`).
-/
module

public import Mathri.Exp2m1.F64.Fn
public import Mathri.Exp2m1.Spec
public import Mathri.Exp2.F64.Spec
import Mathri.Exp2m1.F64.Tiny
import Mathri.Exp2m1.F64.Main
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem cT7 : wT7.toNat = 1016 * 2 ^ 52 := rfl
private theorem cT60 : wT60.toNat = 963 * 2 ^ 52 := rfl
private theorem c60 : w60.toNat = 0x404e000000000000 := rfl
private theorem c54 : w54.toNat = 0x404b000000000000 := rfl
private theorem aT7 : wordAbs (1016 * 2 ^ 52) = 1 / 128 := by unfold wordAbs; norm_num
private theorem aT60 : wordAbs (963 * 2 ^ 52) = 1 / 2 ^ 60 := by unfold wordAbs; norm_num
private theorem a60 : wordAbs 0x404e000000000000 = 60 := by unfold wordAbs; norm_num
private theorem a54 : wordAbs 0x404b000000000000 = 54 := by unfold wordAbs; norm_num

set_option maxRecDepth 8000 in
/-- Below `-54`, `-1` is faithful. -/
theorem m1_spec {X : ℝ} (h : X ≤ -54) :
    |val (f64w wM1) - ((2 : ℝ) ^ X - 1)| ≤ ulp ((2 : ℝ) ^ X - 1) := by
  rw [vM1.2]
  have hY0 := Mathri.Real.two_rpow_pos X
  have hY : (2 : ℝ) ^ X ≤ 1 / 2 ^ 54 := by
    have := Mathri.Real.two_rpow_le h
    rwa [show (2 : ℝ) ^ (-54 : ℝ) = 1 / 2 ^ 54 by
      rw [Real.rpow_neg (by norm_num)]; norm_num] at this
  have hu := ulp_ge ((2 : ℝ) ^ X - 1)
  rw [abs_of_neg (by linarith only [hY]), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rw [show (-1 : ℝ) - ((2 : ℝ) ^ X - 1) = -(2 : ℝ) ^ X by ring, abs_neg, abs_of_pos hY0]
  have : (1 : ℝ) / 2 ^ 54 ≤ 1 / 2 ^ 53 * -((2 : ℝ) ^ X - 1) := by
    have : (1 : ℝ) / 2 ^ 53 * (1 / 2) ≤ 1 / 2 ^ 53 * -((2 : ℝ) ^ X - 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hY]) (by norm_num)
    linarith only [this]
  linarith only [hY, hu, this]

set_option maxRecDepth 100000 in
/-- **The shell on finite inputs below `1024`.** -/
theorem shellD_fin {ker : Ker64} (hK : E64KerGood ker) {x : Binary64} (hx : Fin64 x)
    (hhi : val x < 1024) :
    Fin64 (shellD ker x) ∧
      |val (shellD ker x) - ((2 : ℝ) ^ val x - 1)| ≤ ulp ((2 : ℝ) ^ val x - 1) := by
  have hf := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  unfold shellD
  simp only [word64_toNat, word64_abs_toNat, c_inf, c_sign, cT7, cT60, c60, c54, c_hi]
  by_cases h7 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1016 * 2 ^ 52
  · have hlt := (word_cmp hx (c := 1016 * 2 ^ 52) (by norm_num)).1 h7
    rw [aT7] at hlt
    simp only [h7, ite_true]
    by_cases h60 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52
    · have := (word_cmp hx (c := 963 * 2 ^ 52) (by norm_num)).1 h60
      rw [aT60] at this
      simp only [h60, ite_true]
      exact superD_spec hx this.le
    · have := word_ge hx (c := 963 * 2 ^ 52) (by norm_num) h60
      rw [aT60] at this
      simp only [h60, ite_false]
      exact tinyD_spec hx this hlt.le
  · have hge := word_ge hx (c := 1016 * 2 ^ 52) (by norm_num) h7
    rw [aT7] at hge
    have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have htiny : 1 / 2 ^ 56 ≤ |val x| := le_trans (by norm_num) hge
    simp only [h7, hf, ite_true, ite_false]
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have xpos := (sign_word hx h0).1 hp
      have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
        Nat.mod_eq_of_lt hp
      have hhiw : ExecFloat.Binary.toNatBits x < 1033 * 2 ^ 52 := by
        by_contra hc
        have := word_ge hx (c := 1033 * 2 ^ 52) (by norm_num) (by omega)
        rw [wordAbs_hi, abs_of_pos xpos] at this
        linarith only [this, hhi]
      have hK' := hK x hx (by linarith only [xpos]) hhi htiny
      simp only [hp, decide_true, ite_true, hhiw]
      by_cases h60 : ExecFloat.Binary.toNatBits x < 0x404e000000000000
      · have := (word_cmp hx (c := 0x404e000000000000) (by norm_num)).1 (by omega)
        rw [a60, abs_of_pos xpos] at this
        simp only [h60, ite_true]
        exact mainD_spec hK' hge (by linarith only [xpos]) this (by simp only [xpos])
      · have := word_ge hx (c := 0x404e000000000000) (by norm_num) (by omega)
        rw [a60, abs_of_pos xpos] at this
        simp only [h60, ite_false]
        exact bigD_spec hK' this (f64_lt_1024 hx hhi)
    · have xneg := (sign_word hx h0).2 (by omega)
      have hn60 : ¬ ExecFloat.Binary.toNatBits x < 0x404e000000000000 := by omega
      simp only [hp, decide_false, Bool.false_eq_true, ite_false, hn60]
      by_cases h54 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x404b000000000000
      · have := (word_cmp hx (c := 0x404b000000000000) (by norm_num)).1 h54
        rw [a54, abs_of_neg xneg] at this
        have hK' := hK x hx (by linarith only [this]) hhi htiny
        simp only [h54, ite_true]
        exact mainD_spec hK' hge (by linarith only [this]) (by linarith only [xneg])
          (by simp only [Bool.false_eq_true, false_iff, not_lt]; exact xneg.le)
      · have := word_ge hx (c := 0x404b000000000000) (by norm_num) h54
        rw [a54, abs_of_neg xneg] at this
        simp only [h54, ite_false]
        exact ⟨vM1.1, m1_spec (by linarith only [this])⟩

set_option maxRecDepth 100000 in
/-- **The ends and the non-finite inputs.** -/
theorem shellD_ends (ker : Ker64) : Exp2m1SpecEnds64 (shellD ker) := by
  refine ⟨fun x hx h => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · have hf := sp64_fin_lt hx
    have hw := toNatBits_lt64 x
    have hpos : 0 < val x := by linarith only [h]
    have hge : (1 : ℝ) / 2 ^ 56 ≤ |val x| := by rw [abs_of_pos hpos]; linarith only [h]
    have h0 := word_normal hge
    have hp : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra hc
      have := (sign_word hx h0).2 (by omega); linarith only [this, hpos]
    have h7 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1016 * 2 ^ 52 := by
      intro hc
      have := (word_cmp hx (c := 1016 * 2 ^ 52) (by norm_num)).1 hc
      rw [aT7, abs_of_pos hpos] at this; linarith only [this, h]
    have hhiw : ¬ ExecFloat.Binary.toNatBits x < 1033 * 2 ^ 52 := by
      intro hc
      have := (word_cmp hx (c := 1033 * 2 ^ 52) (by norm_num)).1 (by omega)
      rw [wordAbs_hi, abs_of_pos hpos] at this; linarith only [this, h]
    unfold shellD
    simp only [word64_toNat, word64_abs_toNat, c_inf, c_sign, cT7, c_hi, h7, hf, hp, hhiw,
      decide_true, ite_true, ite_false]
    rfl
  · have hnf : ¬ Fin64 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hw := toNatBits_lt64 x
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      intro h
      exact hnf ((fin_iff_word64 x).2 (by omega))
    have h7 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1016 * 2 ^ 52 := by omega
    have hne : ∀ c : BitVec 64, (ExecFloat.Binary.ofNatBits c.toNat : Binary64).isNaN = false →
        ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, word64_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold shellD
    simp only [word64_abs_toNat, c_inf, cT7, h7, hlt, hne 0x7ff0000000000000#64 (by decide),
      hne 0xfff0000000000000#64 (by decide), ite_false]
    decide
  · unfold shellD inf64; simp +decide only [ite_true, ite_false]
  · unfold shellD ninf64 none64; simp +decide only [ite_true, ite_false]
  · have : shellD ker zero64 = superD zero64 := by
      unfold shellD zero64; simp +decide only [ite_true, ite_false]
    rw [this]; unfold superD zero64; rfl
  · have : shellD ker nzero64 = superD nzero64 := by
      unfold shellD nzero64; simp +decide only [ite_true, ite_false]
    rw [this]; unfold superD nzero64; decide +kernel

/-- **`p0` is faithful**, around any kernel that meets `E64KerOK`. -/
theorem shellD_spec {ker : Ker64} (hK : E64KerGood ker) : Exp2m1Spec64 (shellD ker) 0 := by
  refine ⟨fun x hx hhi => ?_, shellD_ends ker⟩
  rw [zpow_zero, one_mul]
  exact shellD_fin hK hx hhi

/-- **The program is faithful.** -/
theorem p0DFn_spec {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) (hK : E64KerGood ker)
    (name : String) : Exp2m1Spec64 (p0DFn kerIR name).run 0 := by
  have : (p0DFn kerIR name).run = shellD ker := funext (p0DFn_run hk name)
  rw [this]; exact shellD_spec hK

end Mathri.Exp2m1
