/-
**`mathri_exp10m1_p0` is faithful** (`p0EFn_spec`), around any kernel of the binary64 `exp10` that
meets `E64KerOK` on `x·log2 10` (`Mathri.Exp10.E10KerGood`): the shell's word tests pick the path,
and each path is faithful on its range. The main and the large paths are those of the binary64
`exp2m1` (`Mathri.Exp2m1.mainD_spec`, `bigD_spec`), which take any real `X` with
`2^X = 10^x`; the tiny path is `Mathri.Exp10m1.F64.Tiny`.
-/
module

public import Mathri.Exp10m1.F64.Fn
public import Mathri.Exp10m1.F64.TinyErr
public import Mathri.Exp10m1.Spec
public import Mathri.Exp10.F64.Spec
import Mathri.Exp10m1.F64.Tiny
import Mathri.Exp10m1.Real
import Mathri.Exp10.Real
import Mathri.Exp2m1.F64.Main
import Mathri.Exp2m1.F64.Spec
import Mathri.Exp.F64.Spec
import Mathri.Exp2.F64.Spec
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (word_le)

set_option exponentiation.threshold 2000

/-! ## The thresholds against `log2 10` -/

theorem L_lo : (((Exp10.ln10Lo / Mathri.Real.ln2Hi : ℚ)) : ℝ) ≤ Real.log 10 / Real.log 2 :=
  Exp10.log2_10_lohi.1
theorem L_hi : Real.log 10 / Real.log 2 ≤ (((Exp10.ln10Hi / Mathri.Real.ln2Lo : ℚ)) : ℝ) :=
  Exp10.log2_10_lohi.2
theorem L_pos : 0 < Real.log 10 / Real.log 2 :=
  div_pos Exp10.log10_pos Mathri.Real.log2_pos

theorem mul_L_ge {c a : ℝ} (hc : 0 ≤ c)
    (h : a ≤ c * (((Exp10.ln10Lo / Mathri.Real.ln2Hi : ℚ)) : ℝ)) :
    a ≤ c * (Real.log 10 / Real.log 2) :=
  h.trans (mul_le_mul_of_nonneg_left L_lo hc)

theorem mul_L_le {c a : ℝ} (hc : 0 ≤ c)
    (h : c * (((Exp10.ln10Hi / Mathri.Real.ln2Lo : ℚ)) : ℝ) ≤ a) :
    c * (Real.log 10 / Real.log 2) ≤ a :=
  (mul_le_mul_of_nonneg_left L_hi hc).trans h

theorem ge_mul {x c : ℝ} (h : c ≤ x) : c * (Real.log 10 / Real.log 2) ≤
    x * (Real.log 10 / Real.log 2) := mul_le_mul_of_nonneg_right h L_pos.le

theorem cT8 : wT8.toNat = 1015 * 2 ^ 52 := rfl
theorem cT60 : wT60.toNat = 963 * 2 ^ 52 := rfl
theorem cP60 : wP60.toNat = 0x40320fd21b958260 := rfl
theorem cM54 : wM54.toNat = 0x403041704c068ef0 := rfl
theorem aT8 : wordAbs (1015 * 2 ^ 52) = 1 / 256 := by unfold wordAbs; norm_num
theorem aT60 : wordAbs (963 * 2 ^ 52) = 1 / 2 ^ 60 := by unfold wordAbs; norm_num
theorem aP60 : wordAbs 0x40320fd21b958260 = 158873270660115 / 2 ^ 43 := by
  unfold wordAbs; norm_num
theorem aP60' : wordAbs 0x40320fd21b95825f = 5083944661123679 / 2 ^ 48 := by
  unfold wordAbs; norm_num
theorem aM54 : wordAbs 0x403041704c068ef0 = 285971887188207 / 2 ^ 44 := by
  unfold wordAbs; norm_num
theorem aM54' : wordAbs 0x403041704c068eef = 4575550195011311 / 2 ^ 48 := by
  unfold wordAbs; norm_num

theorem P60_ge : 60 ≤ (158873270660115 : ℝ) / 2 ^ 43 * (Real.log 10 / Real.log 2) :=
  mul_L_ge (by norm_num) (by unfold Exp10.ln10Lo Mathri.Real.ln2Hi; push_cast; norm_num)
theorem P60_lt : (5083944661123679 : ℝ) / 2 ^ 48 * (Real.log 10 / Real.log 2) < 60 :=
  lt_of_le_of_lt (mul_L_le (a := 60 - 1 / 2 ^ 60) (by norm_num)
    (by unfold Exp10.ln10Hi Mathri.Real.ln2Lo; push_cast; norm_num)) (by norm_num)
theorem M54_gt : 54 < (285971887188207 : ℝ) / 2 ^ 44 * (Real.log 10 / Real.log 2) :=
  lt_of_lt_of_le (by norm_num : (54 : ℝ) < 54 + 1 / 2 ^ 60)
    (mul_L_ge (by norm_num) (by unfold Exp10.ln10Lo Mathri.Real.ln2Hi; push_cast; norm_num))
theorem M54_le : (4575550195011311 : ℝ) / 2 ^ 48 * (Real.log 10 / Real.log 2) ≤ 54 :=
  mul_L_le (by norm_num) (by unfold Exp10.ln10Hi Mathri.Real.ln2Lo; push_cast; norm_num)
theorem T8_ge : 1 / 128 ≤ (1 / 256 : ℝ) * (Real.log 10 / Real.log 2) :=
  mul_L_ge (by norm_num) (by unfold Exp10.ln10Lo Mathri.Real.ln2Hi; push_cast; norm_num)
theorem hiT_ge' : 1024 + 1 / 2 ^ 60 ≤
    (5422874305198591 : ℝ) / 2 ^ 44 * (Real.log 10 / Real.log 2) :=
  mul_L_ge (by norm_num) (by unfold Exp10.ln10Lo Mathri.Real.ln2Hi; push_cast; norm_num)

/-- `e10m1 = 2^(x·log2 10) - 1`. -/
theorem e10m1_eq (x : ℝ) :
    e10m1 x = (2 : ℝ) ^ (x * (Real.log 10 / Real.log 2)) - 1 := by
  unfold e10m1; rw [Exp10.exp10_eq_two_rpow]

/-- From `1024 + 2^-60` up, `2^X - 1 ≥ 2^1024`. -/
theorem big_ge {X : ℝ} (h : 1024 + 1 / 2 ^ 60 ≤ X) : (2 : ℝ) ^ (1024 : ℕ) ≤ (2 : ℝ) ^ X - 1 := by
  have h1 : (2 : ℝ) ^ X = 2 ^ (1024 : ℝ) * 2 ^ (X - 1024) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have h2 : (2 : ℝ) ^ (X - 1024) ≥ 1 + 1 / 2 ^ 61 := by
    rw [Mathri.Real.two_rpow_eq]
    have := Real.add_one_le_exp ((X - 1024) * Real.log 2)
    have hl : (1 : ℝ) / 2 < Real.log 2 := by
      have := Mathri.Real.ln2_mem.1
      have k : (1 : ℝ) / 2 < (Mathri.Real.ln2Lo : ℝ) := by unfold Mathri.Real.ln2Lo; norm_num
      linarith only [this, k]
    have k : (1 : ℝ) / 2 ^ 61 ≤ (X - 1024) * Real.log 2 := by
      have := mul_le_mul (show (1 : ℝ) / 2 ^ 60 ≤ X - 1024 by linarith only [h]) hl.le
        (by norm_num) (by linarith only [h])
      linarith only [this]
    linarith only [this, k]
  have h3 : (2 : ℝ) ^ (1024 : ℝ) = 2 ^ (1024 : ℕ) := by norm_cast
  rw [h1, h3]
  have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 ^ (1024 : ℕ) by positivity)
  have k : (1 : ℝ) ≤ 2 ^ (1024 : ℕ) / 2 ^ 61 := by norm_num
  nlinarith

/-- A finite word with a zero magnitude is a zero. -/
theorem val_zero_of_word {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0) :
    val x = 0 := by
  have hw := toNatBits_lt64 x
  have hx : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
    (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  rcases (show ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63 by omega)
    with h0 | h0
  · rw [hx, h0]; exact zero64_spec.2
  · rw [hx, h0]
    have := of_decodes (q := 0) (w := 2 ^ 63) (by decide +kernel)
    exact this.2.trans (by norm_num)

/-! ## The shell -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- **The shell on finite inputs below the overflow threshold.** -/
theorem shellE_fin {W : T64Words} {nC1H : ℕ} {cS : List ℚ} (hI : T64Inst W nC1H cS) {ker : Ker64}
    (hK : Exp10.E10KerGood ker) {x : Binary64} (hx : Fin64 x)
    (hhi : e10m1 (val x) < 2 ^ 1024) :
    Fin64 (shellE W ker x) ∧ |val (shellE W ker x) - e10m1 (val x)| ≤ ulp (e10m1 (val x)) := by
  have hf := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  set X := val x * (Real.log 10 / Real.log 2) with hXd
  unfold shellE
  simp only [word64_toNat, word64_abs_toNat, c_inf, c_sign, cT8, cT60, cP60, cM54, Exp10.c_hiT]
  by_cases h8 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1015 * 2 ^ 52
  · have hlt := (word_cmp hx (c := 1015 * 2 ^ 52) (by norm_num)).1 h8
    rw [aT8] at hlt
    simp only [h8, ite_true]
    by_cases h0 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 = 0#64
    · have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
        have := congrArg BitVec.toNat h0
        rwa [word64_abs_toNat] at this
      have hv := val_zero_of_word hz
      simp only [h0, ite_true]
      refine ⟨hx, ?_⟩
      rw [hv]; unfold e10m1; simp only [Real.rpow_zero, sub_self, abs_zero]
      exact (ulp64_ge_min _).trans' (two_zpow_pos _).le
    · have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := by
        intro hc; apply h0
        apply BitVec.eq_of_toNat_eq; rw [word64_abs_toNat, hc]; rfl
      simp only [h0, ite_false]
      refine tinyE_spec hI hx (val_ne_zero_of_word hx hz) hlt.le _ (fun hb => ?_) (fun hb => ?_)
      · have := (word_cmp hx (c := 963 * 2 ^ 52) (by norm_num)).1 (by simpa using hb)
        rw [aT60] at this; exact this.le
      · have := word_ge hx (c := 963 * 2 ^ 52) (by norm_num) (by simpa using hb)
        rwa [aT60] at this
  · have hge := word_ge hx (c := 1015 * 2 ^ 52) (by norm_num) h8
    rw [aT8] at hge
    have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    simp only [h8, hf, ite_true, ite_false]
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have xpos := (sign_word hx h0).1 hp
      have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
        Nat.mod_eq_of_lt hp
      -- below the overflow threshold
      have hhiw : ExecFloat.Binary.toNatBits x < 0x40734413509f79ff := by
        by_contra hc
        have hb := word_ge hx (c := 0x40734413509f79ff) (by norm_num) (by omega)
        rw [Exp10.wordAbs_hiT, abs_of_pos xpos] at hb
        have := big_ge ((hiT_ge'.trans (ge_mul hb)))
        rw [← e10m1_eq] at this
        linarith only [this, hhi]
      have hXhi : X ≤ 1024 - 1 / 2 ^ 45 := by
        have hb := word_le hx (c := 0x40734413509f79fe) (by norm_num) (by omega)
        rw [Exp10.wordAbs_hiT', abs_of_pos xpos] at hb
        exact (ge_mul hb).trans Exp10.hiT_le
      have hX0 : 0 < X := mul_pos xpos L_pos
      have hK' := hK x hx (by linarith only [hX0]) (by linarith only [hXhi])
      simp only [hp, decide_true, ite_true, hhiw]
      rw [e10m1_eq]
      by_cases h60 : ExecFloat.Binary.toNatBits x < 0x40320fd21b958260
      · have hb := word_le hx (c := 0x40320fd21b95825f) (by norm_num) (by omega)
        rw [aP60', abs_of_pos xpos] at hb
        have hX60 : X < 60 := lt_of_le_of_lt (ge_mul hb) P60_lt
        have hX8 : 1 / 128 ≤ |X| := by
          rw [abs_of_pos hX0]
          exact T8_ge.trans (ge_mul (by rw [abs_of_pos xpos] at hge; exact hge))
        simp only [h60, ite_true]
        exact Exp2m1.mainD_spec hK' hX8 (by linarith only [hX0]) hX60 (by simp only [true_iff]; exact hX0)
      · have hb := word_ge hx (c := 0x40320fd21b958260) (by norm_num) (by omega)
        rw [aP60, abs_of_pos xpos] at hb
        simp only [h60, ite_false]
        exact Exp2m1.bigD_spec hK' (P60_ge.trans (ge_mul hb)) hXhi
    · have xneg := (sign_word hx h0).2 (by omega)
      have hn60 : ¬ ExecFloat.Binary.toNatBits x < 0x40320fd21b958260 := by omega
      have hX0 : X < 0 := mul_neg_of_neg_of_pos xneg L_pos
      simp only [hp, decide_false, Bool.false_eq_true, ite_false, hn60]
      rw [e10m1_eq]
      by_cases h54 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403041704c068ef0
      · have hb := word_le hx (c := 0x403041704c068eef) (by norm_num) (by omega)
        rw [aM54', abs_of_neg xneg] at hb
        have hX54 : -54 ≤ X := by
          have := ge_mul hb; rw [neg_mul] at this; linarith only [this, M54_le]
        have hK' := hK x hx (by linarith only [hX54]) (by linarith only [hX0])
        have hX8 : 1 / 128 ≤ |X| := by
          rw [abs_of_neg hX0, ← neg_mul]
          exact T8_ge.trans (ge_mul (by rw [abs_of_neg xneg] at hge; exact hge))
        simp only [h54, ite_true]
        exact Exp2m1.mainD_spec hK' hX8 hX54 (by linarith only [hX0])
          (by simp only [Bool.false_eq_true, false_iff, not_lt]; exact hX0.le)
      · have hb := word_ge hx (c := 0x403041704c068ef0) (by norm_num) h54
        rw [aM54, abs_of_neg xneg] at hb
        have hX54 : X ≤ -54 := by
          have := ge_mul hb; rw [neg_mul] at this; linarith only [this, M54_gt]
        simp only [h54, ite_false]
        exact ⟨Exp2m1.vM1.1, Exp2m1.m1_spec hX54⟩

set_option maxRecDepth 100000 in
/-- **The ends and the non-finite inputs.** -/
theorem shellE_ends (W : T64Words) (ker : Ker64) : Exp10m1Ends64 (shellE W ker) := by
  refine ⟨fun x hx h => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have hf := sp64_fin_lt hx
    have hw := toNatBits_lt64 x
    have hpos : 0 < val x := by
      by_contra hc; push Not at hc
      have h1 : (10 : ℝ) ^ val x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hc
      unfold e10m1 at h; norm_num at h; linarith only [h, h1]
    -- 10^x - 1 ≥ 2^1024 puts x at or above the threshold
    have hX : 1024 - 1 / 2 ^ 45 < val x * (Real.log 10 / Real.log 2) := by
      by_contra hc; push Not at hc
      rw [e10m1_eq] at h
      have k : (2 : ℝ) ^ (val x * (Real.log 10 / Real.log 2)) ≤ 2 ^ ((1024 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hc])
      rw [Real.rpow_natCast] at k
      linarith only [h, k]
    have hge : (1 : ℝ) / 2 ^ 56 ≤ |val x| := by
      rw [abs_of_pos hpos]
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_right hc.le L_pos.le
      have k : (1 : ℝ) / 2 ^ 56 * (Real.log 10 / Real.log 2) ≤ 1 / 2 ^ 56 * 4 :=
        mul_le_mul_of_nonneg_left (by
          have := L_hi
          have k : (((Exp10.ln10Hi / Mathri.Real.ln2Lo : ℚ)) : ℝ) ≤ 4 := by
            unfold Exp10.ln10Hi Mathri.Real.ln2Lo; push_cast; norm_num
          linarith only [this, k]) (by norm_num)
      linarith only [this, k, hX]
    have h0 := word_normal hge
    have hp : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra hc
      have := (sign_word hx h0).2 (by omega); linarith only [this, hpos]
    have h8 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1015 * 2 ^ 52 := by
      intro hc
      have := (word_cmp hx (c := 1015 * 2 ^ 52) (by norm_num)).1 hc
      rw [aT8, abs_of_pos hpos] at this
      have k := mul_le_mul_of_nonneg_right this.le L_pos.le
      have k2 : (1 : ℝ) / 256 * (Real.log 10 / Real.log 2) ≤ 1 / 256 * 4 :=
        mul_le_mul_of_nonneg_left (by
          have := L_hi
          have k : (((Exp10.ln10Hi / Mathri.Real.ln2Lo : ℚ)) : ℝ) ≤ 4 := by
            unfold Exp10.ln10Hi Mathri.Real.ln2Lo; push_cast; norm_num
          linarith only [this, k]) (by norm_num)
      linarith only [k, k2, hX]
    have hhiw : ¬ ExecFloat.Binary.toNatBits x < 0x40734413509f79ff := by
      intro hc
      have hb := word_le hx (c := 0x40734413509f79fe) (by norm_num) (by omega)
      rw [Exp10.wordAbs_hiT', abs_of_pos hpos] at hb
      have := (ge_mul hb).trans Exp10.hiT_le
      linarith only [this, hX]
    unfold shellE
    simp only [word64_toNat, word64_abs_toNat, c_inf, c_sign, cT8, Exp10.c_hiT, h8, hf, hp, hhiw,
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
    have h8 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1015 * 2 ^ 52 := by omega
    have hne : ∀ c : BitVec 64, (ExecFloat.Binary.ofNatBits c.toNat : Binary64).isNaN = false →
        ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, word64_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold shellE
    simp only [word64_abs_toNat, c_inf, cT8, h8, hlt, hne 0x7ff0000000000000#64 (by decide),
      hne 0xfff0000000000000#64 (by decide), ite_false]
    decide
  · unfold shellE inf64; simp +decide only [ite_true, ite_false]
  · unfold shellE ninf64 mone64; simp +decide only [ite_true, ite_false]
  · have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      by_contra hc; exact val_ne_zero_of_word hx hc h0
    have hw := toNatBits_lt64 x
    have h8 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1015 * 2 ^ 52 := by omega
    have ha : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [word64_abs_toNat, hz]; rfl
    have h8' : (0#64).toNat < 1015 * 2 ^ 52 := by decide
    unfold shellE
    simp only [cT8, ha, h8', ite_true]

/-- **`p0` is faithful**, around any kernel that meets `E64KerOK` on `x·log2 10`. -/
theorem shellE_spec {W : T64Words} {nC1H : ℕ} {cS : List ℚ} (hI : T64Inst W nC1H cS)
    {ker : Ker64} (hK : Exp10.E10KerGood ker) : Exp10m1Spec64 (shellE W ker) 0 := by
  refine ⟨fun x hx hhi => ?_, shellE_ends W ker⟩
  rw [zpow_zero, one_mul]
  exact shellE_fin hI hK hx hhi

/-- **The program is faithful.** -/
theorem p0EFn_spec {W : T64Words} {nC1H : ℕ} {cS : List ℚ} (hI : T64Inst W nC1H cS)
    {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) (hK : Exp10.E10KerGood ker)
    (name : String) : Exp10m1Spec64 (p0EFn W kerIR name).run 0 := by
  have : (p0EFn W kerIR name).run = shellE W ker := funext (p0EFn_run W hk name)
  rw [this]; exact shellE_spec hI hK

end Mathri.Exp10m1
