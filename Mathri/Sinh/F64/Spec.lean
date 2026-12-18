/-
The binary64 `cosh`'s `p0` (`Mathri.Sinh.coshF64`) is faithful (`coshF64_spec`, `coshFn64_spec`).

`cosh x = 2^X/2 + 2^-X/2` with `X = |x|/log 2` (`cosh_two`). The shell reads `|x|` off the word
`ax` of `x` (`coshG_fin`): below `26` the middle path, below the word `wHiCh64` the big path (there
`X ≤ 1025 - 2^-44`), from it up `+∞` (there `X ≥ 1025`, so `cosh x ≥ 2^1024`). Each end is a rational
comparison against the enclosure of `log 2`. The kernel of `exp` keeps its promise on `|x|`, `-|x|`
and `|x|/2` (`Mathri.Exp.efKer64F_spec`), and the paths are within an ulp
(`Mathri.Sinh.chMid_spec`, `Mathri.Sinh.chBig_spec`).
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.Kernel
public import Mathri.Sinh.Spec
import Mathri.Exp.F64.Spec
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Real facts -/

/-- `cosh y = 2^X/2 + 2^-X/2` with `X = |y|/log 2`. -/
theorem cosh_two (y : ℝ) :
    Real.cosh y = (2 : ℝ) ^ (|y| / Real.log 2) / 2 + (2 : ℝ) ^ (-(|y| / Real.log 2)) / 2 := by
  rw [← Real.cosh_abs, Real.cosh_eq, Mathri.Real.exp_eq_two_rpow, Mathri.Real.exp_eq_two_rpow,
    neg_div]
  ring

theorem wordAbs_mid : wordAbs 0x403a000000000000 = 26 := by unfold wordAbs; norm_num
theorem wordAbs_hiC : wordAbs 0x408633ce8fb9f87e = 3124705877621823 / 2 ^ 42 := by
  unfold wordAbs; norm_num
theorem wordAbs_hiC' : wordAbs 0x408633ce8fb9f87d = 6249411755243645 / 2 ^ 43 := by
  unfold wordAbs; norm_num

private theorem hiC_ge : 1025 * Real.log 2 ≤ (3124705877621823 : ℝ) / 2 ^ 42 := by
  have h : (1025 * Mathri.Real.ln2Hi : ℚ) ≤ 3124705877621823 / 2 ^ 42 := by
    unfold Mathri.Real.ln2Hi; norm_num
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; linarith only [this, ln2_hi_ge]

theorem hiC_le : (6249411755243645 : ℝ) / 2 ^ 43 ≤ (1025 - 1 / 2 ^ 44) * Real.log 2 := by
  have h : (6249411755243645 / 2 ^ 43 : ℚ) ≤ (1025 - 1 / 2 ^ 44) * Mathri.Real.ln2Lo := by
    unfold Mathri.Real.ln2Lo; norm_num
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; linarith only [this, ln2_lo_le]

theorem chLog2_gt : 6931 / 10000 < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith only [this]
theorem chLog2_lt : Real.log 2 < 6932 / 10000 := by
  have := Real.log_two_lt_d9; linarith only [this]

/-! ## The shell -/

theorem c_midC : wMidCh64.toNat = 0x403a000000000000 := rfl
theorem c_hiC : wHiCh64.toNat = 0x408633ce8fb9f87e := rfl
theorem c_inf1 : wInf1.toNat = 2047 * 2 ^ 52 + 1 := rfl

set_option maxRecDepth 100000 in
/-- **The shell on finite inputs**, in terms of `w`, the word of `|x|`. -/
theorem coshG_fin (mid big : Binary64 → Binary64) {x : Binary64} (hx : Fin64 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000 ∧
        coshG mid big x = mid (ExecFloat.Binary.abs x)) ∨
      (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x408633ce8fb9f87d ∧
        coshG mid big x = big (ExecFloat.Binary.abs x)) ∨
      (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e ∧ coshG mid big x = inf64) := by
  have hf := sp64_fin_lt hx
  unfold coshG
  simp only [word64_abs_toNat, ← abs_eq_word, c_midC, c_hiC, c_inf1]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000
  · left; exact ⟨h1, by simp only [h1, ite_true]⟩
  · by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e
    · right; left; exact ⟨h1, by omega, by simp only [h1, h2, ite_true, ite_false]⟩
    · right; right
      have h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 + 1 := by omega
      exact ⟨h2, by simp only [h1, h2, h3, ite_true, ite_false]; rfl⟩

set_option maxRecDepth 100000 in
/-- **The shell on the non-finite inputs.** -/
theorem coshG_special (mid big : Binary64 → Binary64) :
    (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (coshG mid big x) = true) ∧
    coshG mid big inf64 = inf64 ∧ coshG mid big ninf64 = inf64 := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hnf : ¬ Fin64 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hw := toNatBits_lt64 x
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      intro h
      exact hnf ((fin_iff_word64 x).2 (by omega))
    have hne : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 2047 * 2 ^ 52 := by
      intro h
      have h' : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨
          ExecFloat.Binary.toNatBits x = 0xfff0000000000000 := by omega
      have e := ExecFloat.Binary.ofNatBits_toNatBits x
      rcases h' with h' | h' <;> rw [h'] at e <;> rw [← e] at hx <;> revert hx <;> decide
    unfold coshG
    simp only [word64_abs_toNat, c_midC, c_hiC, c_inf1,
      show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000 by omega,
      show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e by omega,
      show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 + 1 by omega, ite_false]
    decide
  · unfold coshG inf64; simp +decide only [ite_true, ite_false]
  · unfold coshG ninf64 inf64; simp +decide only [ite_true, ite_false]

/-! ## `p0` -/

/-- What the paths need of the kernel. -/
def ChKerGood (ker : Binary64 → Binary64 × Binary64 × BitVec 64) : Prop :=
  ∀ x : Binary64, Fin64 x → -1075 * Real.log 2 < val x → val x < 1024 * Real.log 2 →
    E64KerOK (val x / Real.log 2) (ker x)

/-- The middle path on `|x| < 26`, around any kernel. -/
private theorem coshF64K_mid {ker : Ker64} (hK : ChKerGood ker) {x : Binary64} (hx : Fin64 x)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000) :
    Fin64 (chMidK ker (ExecFloat.Binary.abs x)) ∧
      |val (chMidK ker (ExecFloat.Binary.abs x)) - Real.cosh (val x)| ≤ ulp (Real.cosh (val x)) := by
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
  refine chMidK_spec kp kn (div_nonneg h0 hL0.le) ?_
  rw [div_le_iff₀ hL0]; linarith only [ha, hL1]

/-- The middle path on `|x| < 26`. -/
theorem coshF64_mid {E : E64eWords} (hK : ChKerGood (efKer64F E)) {x : Binary64} (hx : Fin64 x)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000) :
    Fin64 (chMidF E (ExecFloat.Binary.abs x)) ∧
      |val (chMidF E (ExecFloat.Binary.abs x)) - Real.cosh (val x)| ≤ ulp (Real.cosh (val x)) :=
  coshF64K_mid hK hx hw

set_option maxRecDepth 10000 in
/-- The big path on `26 ≤ |x|` up to the word below `wHiCh64`, around any kernel and `sq`. -/
private theorem coshF64K_big {ker : Ker64} {sq : Binary64 → Binary64} (hK : ChKerGood ker)
    (hsq : SqGood sq) {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x408633ce8fb9f87d) :
    Fin64 (chBigK ker sq (ExecFloat.Binary.abs x)) ∧
      |val (chBigK ker sq (ExecFloat.Binary.abs x)) - Real.cosh (val x)| ≤ ulp (Real.cosh (val x)) := by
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
  -- `h = |x|·0.5`, exactly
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
  rw [cosh_two]
  refine chBigK_spec hsq kp ?_ ?_
  · rw [le_div_iff₀ hL0]; nlinarith only [ha1, hL2]
  · rw [div_le_iff₀ hL0]; linarith only [ha2, hiC_le]

set_option maxRecDepth 10000 in
/-- The big path on `26 ≤ |x|` up to the word below `wHiCh64`. -/
theorem coshF64_big {E : E64eWords} (hK : ChKerGood (efKer64F E)) {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x408633ce8fb9f87d) :
    Fin64 (chBigF E (ExecFloat.Binary.abs x)) ∧
      |val (chBigF E (ExecFloat.Binary.abs x)) - Real.cosh (val x)| ≤ ulp (Real.cosh (val x)) :=
  coshF64K_big hK fmaSq_good hx hw1 hw2

/-- From the word `wHiCh64` up, `cosh x ≥ 2^1024`. -/
theorem cosh_ge_of_word {x : Binary64} (hx : Fin64 x)
    (hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e) :
    2 ^ 1024 ≤ Real.cosh (val x) := by
  have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have ha := word_ge hx (c := 0x408633ce8fb9f87e) (by norm_num) hw
  rw [wordAbs_hiC] at ha
  rw [cosh_two]
  have h1 : (2 : ℝ) ^ (1025 : ℤ) ≤ 2 ^ (|val x| / Real.log 2) :=
    zpow_two_rpow (by push_cast; rw [le_div_iff₀ hL0]; linarith only [ha, hiC_ge])
  have h2 := Mathri.Real.two_rpow_pos (-(|val x| / Real.log 2))
  have e : (2 : ℝ) ^ (1025 : ℤ) = 2 * 2 ^ 1024 := by norm_num
  rw [e] at h1
  linarith only [h1, h2]

set_option maxRecDepth 10000 in
/-- Below the word `wHiCh64`, `cosh x < 2^1024`. -/
theorem cosh_lt_of_word {x : Binary64} (hx : Fin64 x)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e) :
    Real.cosh (val x) < 2 ^ 1024 := by
  have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have ha := word_le hx (c := 0x408633ce8fb9f87d) (by norm_num) (by omega)
  rw [wordAbs_hiC'] at ha
  rw [cosh_two]
  have h1 := two_rpow_hi1025 (X := |val x| / Real.log 2) (by
    rw [div_le_iff₀ hL0]; linarith only [ha, hiC_le])
  have h2 : (2 : ℝ) ^ (-(|val x| / Real.log 2)) ≤ 2 ^ (0 : ℤ) :=
    two_rpow_zpow (by push_cast; have := div_nonneg (abs_nonneg (val x)) hL0.le; linarith only [this])
  rw [zpow_zero] at h2
  have e : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 := zpow_natCast 2 1024
  rw [e] at h1
  have : (2 : ℝ) ^ 60 ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  generalize (2 : ℝ) ^ 1024 = K at h1 this ⊢
  linarith only [h1, h2, this]

set_option maxRecDepth 100000 in
/-- **`p0` is faithful**, around a kernel that keeps `E64KerOK` and any exact square
error `sq`. -/
theorem coshK_spec {ker : Ker64} {sq : Binary64 → Binary64} (hK : ChKerGood ker) (hsq : SqGood sq) :
    CoshSpec64 (coshG (chMidK ker) (chBigK ker sq)) 0 := by
  obtain ⟨hn, hi, hni⟩ := coshG_special (chMidK ker) (chBigK ker sq)
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, hn, hi, hni⟩
  · rw [zpow_zero, one_mul]
    rcases coshG_fin (chMidK ker) (chBigK ker sq) hx with ⟨hw, he⟩ | ⟨hw1, hw2, he⟩ | ⟨hw, -⟩
    · rw [he]; exact coshF64K_mid hK hx hw
    · rw [he]; exact coshF64K_big hK hsq hx hw1 hw2
    · exact absurd hlt (not_lt.2 (cosh_ge_of_word hx hw))
  · rcases coshG_fin (chMidK ker) (chBigK ker sq) hx with ⟨hw, -⟩ | ⟨-, hw2, -⟩ | ⟨-, he⟩
    · exact absurd hge (not_le.2 (cosh_lt_of_word hx (by omega)))
    · exact absurd hge (not_le.2 (cosh_lt_of_word hx (by omega)))
    · exact he

/-- **`p0` is faithful**, around a kernel that keeps `E64KerOK`. -/
private theorem coshF64_spec' {E : E64eWords} (hK : ChKerGood (efKer64F E)) : CoshSpec64 (coshF64 E) 0 := by
  show CoshSpec64 (coshG (chMidF E) (chBigF E)) 0
  rw [chMidF_eq, chBigF_eq]
  exact coshK_spec hK fmaSq_good

/-- **`p0` is faithful.** -/
private theorem coshF64_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) : CoshSpec64 (coshF64 E) 0 :=
  coshF64_spec' fun _ hx hl hhi => efKer64F_spec hI hx hl hhi

/-- **`p0` as a program is faithful.** -/
theorem coshFn64_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) (name : String) : CoshSpec64 (coshFn64 E name).run 0 := by
  rw [show (coshFn64 E name).run = coshF64 E from funext (coshFn64_run E name)]
  exact coshF64_spec hI

end Mathri.Sinh
