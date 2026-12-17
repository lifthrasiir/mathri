/-
The shell of the correctly rounded binary64 `exp10m1` (`Mathri.Exp10m1.crG`): the special inputs
and the ends (`crG_ends`), and on a finite input with `10^x - 1 < 2^1024` which branch runs
(`crG_fin`), with `X = x·log2 10`:

* `|x| < 2^-480`: `x` on `±0`, else the accurate path;
* `2^-480 ≤ |x| < 2^-55`: the tiny path;
* `2^-55 ≤ |x| < 27/1024`: the polynomial path;
* `27/1024 ≤ |x|`, `-54 ≤ X ≤ 1024 - 2^-45`: the exp path;
* `X < -54`: `-1`, which is `RN(10^x - 1)` there (`roundAt_lo10`).

Every branch but the last lies where the accurate path is proved (`AccOK`).
-/
module

public import Mathri.Exp10m1.F64.CR.Fn
public import Mathri.F64.Scale
import Mathri.Exp10m1.F64.Spec
import Mathri.Exp10.F64.Spec
import Mathri.Exp10.Real
import Mathri.Exp.F64.Spec
import Mathri.Exp2.F64.Spec
import Mathri.Expm1.F64.Tiny
import Mathri.Sin.F64.CR.Tiny
import Mathri.Real.Exp2
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (inf64 ninf64)
open Mathri.Expm1 (wordOf mlo64)

set_option exponentiation.threshold 2000

/-- Where the accurate path is proved (`Mathri.Exp10m1.accPath`). -/
def AccOK (x : Binary64) : Prop :=
  ExecFloat.Binary.toNatBits x < 0x40734413509f79ff ∨
    (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403041704c068ef0)

theorem wordAbs_T0 : wordAbs 0x21f0000000000000 = 1 / 2 ^ 480 := by unfold wordAbs; norm_num
theorem wordAbs_T55 : wordAbs 0x3c80000000000000 = 1 / 2 ^ 55 := by unfold wordAbs; norm_num
theorem wordAbs_XT' : wordAbs 0x3f9b000000000000 = 27 / 1024 := by unfold wordAbs; norm_num

private theorem c_T0 : wT0.toNat = 0x21f0000000000000 := rfl
private theorem c_T55 : wT55.toNat = 0x3c80000000000000 := rfl
private theorem c_XT : wXT.toNat = 0x3f9b000000000000 := rfl
private theorem c_LoN : wLoN.toNat = 2 ^ 63 + 0x403041704c068ef0 := rfl
private theorem c_s : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
private theorem c_inf : (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 := rfl
private theorem c_ninf : (0xfff0000000000001#64).toNat = 2 ^ 63 + 0x7ff0000000000001 := rfl
private theorem c_ninf0 : (0xfff0000000000000#64).toNat = 2 ^ 63 + 0x7ff0000000000000 := rfl

/-- `RN(E - 1) = -1` for `0 < E < 2^-54`. -/
theorem roundAt_m1 {E : ℝ} (h0 : 0 < E) (he : E < 1 / 2 ^ 54) : Model.roundAt fmt (E - 1) = -1 := by
  have hg : OnGrid (-1 : ℝ) := onGrid_neg onGrid_one
  have hr := round_nearest hg (E - 1)
  have e1 : |(-1 : ℝ) - (E - 1)| = E := by
    rw [show (-1 : ℝ) - (E - 1) = -E by ring, abs_neg, abs_of_pos h0]
  rw [e1] at hr
  have hb := abs_le.1 hr
  refine Mathri.Sin.grid_eq_of_close64 (onGrid_roundAt _) hg (-1) ?_ (by norm_num) ?_
  · rw [abs_of_neg (by linarith only [hb.2, he])]; norm_num; linarith only [hb.2, he]
  · rw [abs_lt]; norm_num; constructor <;> linarith only [hb.1, hb.2, he]

/-- **`RN(10^x - 1) = -1`** for `x·log2 10 < -54`. -/
theorem roundAt_lo10 {v : ℝ} (h : v * (Real.log 10 / Real.log 2) < -54) :
    Model.roundAt fmt (e10m1 v) = -1 := by
  rw [e10m1_eq]
  refine roundAt_m1 (Real.rpow_pos_of_pos (by norm_num) _) ?_
  calc (2 : ℝ) ^ (v * (Real.log 10 / Real.log 2)) < 2 ^ (-54 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
    _ = 1 / 2 ^ 54 := by rw [Real.rpow_neg (by norm_num)]; norm_num

set_option maxRecDepth 100000 in
/-- **The shell on finite inputs with `10^x - 1 < 2^1024`.** -/
theorem crG_fin (tiny poly ex : Binary64 → Binary64) (acc : BitVec 64 → Binary64) {x : Binary64}
    (hx : Fin64 x) (hhi : e10m1 (val x) < 2 ^ 1024) :
    (AccOK x ∧ (val x = 0 ∧ crG tiny poly ex acc x = x ∨
        val x ≠ 0 ∧ crG tiny poly ex acc x = acc (wordOf x))) ∨
      (AccOK x ∧ 1 / 2 ^ 480 ≤ |val x| ∧ |val x| < 1 / 2 ^ 55 ∧ crG tiny poly ex acc x = tiny x) ∨
      (AccOK x ∧ 1 / 2 ^ 55 ≤ |val x| ∧ |val x| < 27 / 1024 ∧ crG tiny poly ex acc x = poly x) ∨
      (AccOK x ∧ 27 / 1024 ≤ |val x| ∧ -54 ≤ val x * (Real.log 10 / Real.log 2) ∧
        val x * (Real.log 10 / Real.log 2) ≤ 1024 - 1 / 2 ^ 45 ∧ crG tiny poly ex acc x = ex x) ∨
      (val x * (Real.log 10 / Real.log 2) < -54 ∧ crG tiny poly ex acc x = mlo64) := by
  have hf := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  unfold crG
  simp only [word64_toNat, word64_abs_toNat, c_T0, c_T55, c_XT, Exp10.c_hiT, c_LoN, c_s, c_inf,
    c_ninf0, c_ninf]
  set W := ExecFloat.Binary.toNatBits x with hWd
  by_cases h1 : W % 2 ^ 63 < 0x21f0000000000000
  · left
    have hok : AccOK x := by
      by_cases hs : W < 2 ^ 63
      · left; omega
      · right; omega
    simp only [h1, ite_true]
    refine ⟨hok, ?_⟩
    by_cases h0 : BitVec.ofNat 64 W &&& 0x7fffffffffffffff#64 = 0#64
    · have hz : W % 2 ^ 63 = 0 := by
        have := congrArg BitVec.toNat h0
        rwa [word64_abs_toNat] at this
      exact Or.inl ⟨val_zero_of_word hz, by simp only [h0, ite_true]⟩
    · have hz : W % 2 ^ 63 ≠ 0 := by
        intro hc; apply h0
        apply BitVec.eq_of_toNat_eq; rw [word64_abs_toNat, hc]; rfl
      exact Or.inr ⟨val_ne_zero_of_word hx hz, by simp only [h0, ite_false]; rfl⟩
  have ht := word_ge hx (c := 0x21f0000000000000) (by norm_num) h1
  rw [wordAbs_T0] at ht
  simp only [h1, ite_false]
  by_cases h2 : W % 2 ^ 63 < 0x3f9b000000000000
  · have hok : AccOK x := by
      by_cases hs : W < 2 ^ 63
      · left; omega
      · right; omega
    simp only [h2, ite_true]
    by_cases h3 : W % 2 ^ 63 < 0x3c80000000000000
    · right; left
      have := (word_cmp hx (c := 0x3c80000000000000) (by norm_num)).1 h3
      rw [wordAbs_T55] at this
      simp only [h3, ite_true]; exact ⟨hok, ht, this, trivial⟩
    · right; right; left
      have h55 := word_ge hx (c := 0x3c80000000000000) (by norm_num) h3
      rw [wordAbs_T55] at h55
      have := (word_cmp hx (c := 0x3f9b000000000000) (by norm_num)).1 h2
      rw [wordAbs_XT'] at this
      simp only [h3, ite_false]; exact ⟨hok, h55, this, trivial⟩
  have hp := word_ge hx (c := 0x3f9b000000000000) (by norm_num) h2
  rw [wordAbs_XT'] at hp
  simp only [h2, ite_false]
  have h0 : 2 ^ 52 ≤ W % 2 ^ 63 := by omega
  by_cases h3 : W < 0x40734413509f79ff
  · right; right; right; left
    simp only [h3, ite_true]
    have hpos := (sign_word hx h0).1 (by omega)
    have hb := Mathri.Exp.word_le hx (c := 0x40734413509f79fe) (by norm_num) (by omega)
    rw [Exp10.wordAbs_hiT', abs_of_pos hpos] at hb
    refine ⟨Or.inl h3, hp, by nlinarith only [hpos, L_pos], (ge_mul hb).trans Exp10.hiT_le, trivial⟩
  simp only [h3, ite_false]
  by_cases h4 : W < 2 ^ 63
  · exfalso
    have hpos := (sign_word hx h0).1 h4
    have hb := word_ge hx (c := 0x40734413509f79ff) (by norm_num) (by omega)
    rw [Exp10.wordAbs_hiT, abs_of_pos hpos] at hb
    have := big_ge ((hiT_ge'.trans (ge_mul hb)))
    rw [← e10m1_eq] at this
    norm_num at this hhi
    linarith only [this, hhi]
  simp only [h4, ite_false]
  have hneg := (sign_word hx h0).2 (by omega)
  have hX0 : val x * (Real.log 10 / Real.log 2) < 0 := mul_neg_of_neg_of_pos hneg L_pos
  by_cases h5 : W < 2 ^ 63 + 0x403041704c068ef0
  · right; right; right; left
    simp only [h5, ite_true]
    have hb := Mathri.Exp.word_le hx (c := 0x403041704c068eef) (by norm_num) (by omega)
    rw [aM54', abs_of_neg hneg] at hb
    have hX54 : -54 ≤ val x * (Real.log 10 / Real.log 2) := by
      have := ge_mul hb; rw [neg_mul] at this; linarith only [this, M54_le]
    exact ⟨Or.inr ⟨by omega, by omega⟩, hp, hX54, by linarith only [hX0], trivial⟩
  · right; right; right; right
    have h6 : W < 2 ^ 63 + 0x7ff0000000000000 := by omega
    simp only [h5, h6, ite_false, ite_true]
    have hb := word_ge hx (c := 0x403041704c068ef0) (by norm_num) (by omega)
    rw [aM54, abs_of_neg hneg] at hb
    have := ge_mul hb; rw [neg_mul] at this
    exact ⟨by linarith only [this, M54_gt], trivial⟩

set_option maxRecDepth 100000 in
/-- **The ends and the special inputs**, for any paths. -/
theorem crG_ends (tiny poly ex : Binary64 → Binary64) (acc : BitVec 64 → Binary64) :
    Exp10m1Ends64 (crG tiny poly ex acc) := by
  refine ⟨fun x hx h => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have hf := sp64_fin_lt hx
    have hw := toNatBits_lt64 x
    have hpos : 0 < val x := by
      by_contra hc; push Not at hc
      have h1 : (10 : ℝ) ^ val x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hc
      unfold e10m1 at h; norm_num at h; linarith only [h, h1]
    have hX : 1024 - 1 / 2 ^ 45 < val x * (Real.log 10 / Real.log 2) := by
      by_contra hc; push Not at hc
      rw [e10m1_eq] at h
      have k : (2 : ℝ) ^ (val x * (Real.log 10 / Real.log 2)) ≤ 2 ^ ((1024 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hc])
      rw [Real.rpow_natCast] at k
      linarith only [h, k]
    have h4 : val x * (Real.log 10 / Real.log 2) ≤ val x * 4 := by
      refine mul_le_mul_of_nonneg_left ?_ hpos.le
      have := L_hi
      have k : (((Exp10.ln10Hi / Mathri.Real.ln2Lo : ℚ)) : ℝ) ≤ 4 := by
        unfold Exp10.ln10Hi Mathri.Real.ln2Lo; push_cast; norm_num
      linarith only [this, k]
    have hge : (1 : ℝ) / 2 ^ 56 ≤ |val x| := by rw [abs_of_pos hpos]; linarith only [h4, hX]
    have h0 := word_normal hge
    have hp : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra hc
      have := (sign_word hx h0).2 (by omega); linarith only [this, hpos]
    have h8 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3f9b000000000000 := by
      intro hc
      have := (word_cmp hx (c := 0x3f9b000000000000) (by norm_num)).1 hc
      rw [wordAbs_XT', abs_of_pos hpos] at this
      linarith only [this, h4, hX]
    have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x21f0000000000000 := by omega
    have hhiw : ¬ ExecFloat.Binary.toNatBits x < 0x40734413509f79ff := by
      intro hc
      have hb := Mathri.Exp.word_le hx (c := 0x40734413509f79fe) (by norm_num) (by omega)
      rw [Exp10.wordAbs_hiT', abs_of_pos hpos] at hb
      have := (ge_mul hb).trans Exp10.hiT_le
      linarith only [this, hX]
    have e3 : ExecFloat.Binary.toNatBits x < 0x7ff0000000000001 := by omega
    unfold crG inf64
    simp only [word64_toNat, word64_abs_toNat, c_T0, c_T55, c_XT, Exp10.c_hiT, c_LoN, c_s, c_inf,
      c_ninf0, c_ninf, h1, h8, hhiw, hp, e3, ite_false, ite_true]
  · have hn := sp64_nan_word hx
    have hw := toNatBits_lt64 x
    unfold crG
    simp only [word64_toNat, word64_abs_toNat, c_T0, c_T55, c_XT, Exp10.c_hiT, c_LoN, c_s, c_inf,
      c_ninf0, c_ninf]
    have e1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x21f0000000000000 := by omega
    have e2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3f9b000000000000 := by omega
    have e3 : ¬ ExecFloat.Binary.toNatBits x < 0x40734413509f79ff := by omega
    simp only [e1, e2, e3, ite_false]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have e4 : ¬ ExecFloat.Binary.toNatBits x < 0x7ff0000000000001 := by omega
      simp only [hs, e4, ite_true, ite_false]; decide
    · have e4 : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 + 0x403041704c068ef0 := by omega
      have e5 : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 + 0x7ff0000000000001 := by omega
      have e6 : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 + 0x7ff0000000000000 := by omega
      simp only [hs, e4, e5, e6, ite_false]; decide
  · unfold crG inf64; simp +decide only [ite_true, ite_false]
  · unfold crG ninf64 mone64; simp +decide only [ite_true, ite_false]
  · have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      by_contra hc; exact val_ne_zero_of_word hx hc h0
    have ha : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [word64_abs_toNat, hz]; rfl
    have h8' : (0#64).toNat < wT0.toNat := by decide
    unfold crG
    simp only [ha, h8', ite_true]

end Mathri.Exp10m1
