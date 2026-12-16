/-
The binary32 `tanhf_p3` (`Mathri.Sinh.thFn`) within `8` ulp of `tanh x`, around a faithful program
`slow` that takes the inputs from `|x| ≥ 10` (`±∞`, NaN): `thFull_tanh`.
-/
module

public import Mathri.Sinh.F32.P3.Fn
public import Mathri.Sinh.Spec
import Mathri.Sinh.F32.P3.AbsSpec
import Mathri.Sinh.F32.P2.PolySpec
import Mathri.Real.Tanh
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.Promise

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 FloatLib.Floats

/-! ## The tests -/

/-- `axW` against a word `c ≥ 2^23`. -/
private theorem ax_cmp {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) (hc' : c < 2 ^ 31) :
    ((axW x).toNat < (BitVec.ofNat 32 c).toNat → |val x| < wordAbs32 c) ∧
      (¬ (axW x).toNat < (BitVec.ofNat 32 c).toNat → wordAbs32 c ≤ |val x|) := by
  have hw := bits32_lt x
  have e : (axW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := word_abs_toNat _ hw
  have ec : (BitVec.ofNat 32 c).toNat = c := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨h1, h2, h3⟩ := word_cmp32 hx hc
  rw [e, ec]
  refine ⟨h1, fun h => ?_⟩
  rcases Nat.lt_or_ge c (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · exact (h3 h').le
  · exact (h2 (by omega)).ge

/-- Below `10`'s word: finite, `|x| < 10`. -/
theorem below10 {x : Binary32} (h : (axW x).toNat < wThr10.toNat) : Fin32 x ∧ |val x| < 10 := by
  have hw := bits32_lt x
  have e : (axW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := word_abs_toNat _ hw
  have hW : wThr10.toNat = 0x41200000 := rfl
  have hx : Fin32 x := (fin_iff_word x).2 (by rw [e, hW] at h; omega)
  refine ⟨hx, ?_⟩
  have hc : wordAbs32 0x41200000 = 10 := by unfold wordAbs32; norm_num
  rw [← hc]; exact (ax_cmp hx (c := 0x41200000) (by norm_num) (by norm_num)).1 h

/-- `2^-12`'s word against `|x|`. -/
theorem wT_iff {x : Binary32} (hx : Fin32 x) :
    ((axW x).toNat < wThrT.toNat → |val x| < 1 / 2 ^ 12) ∧
      (¬ (axW x).toNat < wThrT.toNat → 1 / 2 ^ 12 ≤ |val x|) := by
  have hc : wordAbs32 0x39800000 = 1 / 2 ^ 12 := by unfold wordAbs32; norm_num
  rw [← hc]; exact ax_cmp hx (c := 0x39800000) (by norm_num) (by norm_num)

/-! ## The fast path -/

private theorem ulp_neg' (v : ℝ) : ulp (-v) = ulp v := by
  unfold ulp FloatLib.Floats.Formats.BinaryInterchange.Model.ulpAt
  rw [← FloatLib.Floats.Formats.Flocq.ulp_abs, abs_neg, FloatLib.Floats.Formats.Flocq.ulp_abs]

/-- `7·2^-24·|v| + 2^-149` is within `8` ulp of `v ≠ 0`. -/
private theorem to_ulp8 {e v : ℝ} (hv : v ≠ 0) (h : e ≤ 7 / 2 ^ 24 * |v| + 1 / 2 ^ 149) :
    e ≤ 2 ^ (3 : ℤ) * ulp v := by
  have h1 := ulp_ge v
  have h2 := ulp_ge_min' hv
  have e1 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  have e2 : (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 := by norm_num
  have e3 : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num
  rw [e1] at h1; rw [e2] at h2; rw [e3]
  have k := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 7)
  linarith only [h, k, h2]

/-- **The fast path**, on `|x| < 10`. -/
theorem thFast_spec {x : Binary32} (hx : Fin32 x) (h10 : |val x| < 10) :
    Fin32 (thFastF x) ∧ |val (thFastF x) - Real.tanh (val x)| ≤ 2 ^ (3 : ℤ) * ulp (Real.tanh (val x)) := by
  unfold thFastF
  by_cases hT : (axW x).toNat < wThrT.toNat
  · rw [ite_eq_left hT]
    refine ⟨hx, ?_⟩
    have hs := (wT_iff hx).1 hT
    by_cases h0 : val x = 0
    · rw [h0, Real.tanh_zero, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (le_trans (by positivity) (ulp_ge _))
    have hx8 : |val x| ≤ 1 / 8 := by linarith only [hs]
    have ht := tanh_tiny hx8
    have hx0 : 0 < |val x| := abs_pos.2 h0
    have hsq : |val x| ^ 2 ≤ 1 / 2 ^ 24 := by
      have := mul_lt_mul'' hs hs (abs_nonneg _) (abs_nonneg _)
      rw [sq]; norm_num at this ⊢; linarith only [this]
    have hc : |val x| ^ 3 / 2 ≤ 1 / 2 ^ 24 * |val x| / 2 := by
      rw [show |val x| ^ 3 = |val x| ^ 2 * |val x| by ring]
      have := mul_le_mul_of_nonneg_right hsq hx0.le
      linarith only [this]
    have hlow : |val x| / 2 ≤ |Real.tanh (val x)| := by
      have k := abs_sub_abs_le_abs_sub (val x) (Real.tanh (val x))
      rw [abs_sub_comm] at k
      have : |val x| ^ 3 / 2 ≤ |val x| / 2 := by
        have : 1 / 2 ^ 24 * |val x| / 2 ≤ |val x| / 2 := by
          have : (1 : ℝ) / 2 ^ 24 ≤ 1 := by norm_num
          nlinarith only [this, hx0]
        linarith only [hc, this]
      linarith only [k, ht, this]
    have hv : Real.tanh (val x) ≠ 0 := by
      intro h; rw [h, abs_zero] at hlow; linarith only [hlow, hx0]
    rw [abs_sub_comm]
    refine to_ulp8 hv (ht.trans ?_)
    have : 1 / 2 ^ 24 * |val x| / 2 ≤ 7 / 2 ^ 24 * |Real.tanh (val x)| := by
      have := mul_le_mul_of_nonneg_left hlow (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
      have h7 : (0 : ℝ) ≤ 6 / 2 ^ 24 * |Real.tanh (val x)| := by positivity
      linarith only [this, h7]
    have : (0 : ℝ) ≤ 1 / 2 ^ 149 := by positivity
    linarith only [hc, this, ‹1 / 2 ^ 24 * |val x| / 2 ≤ 7 / 2 ^ 24 * |Real.tanh (val x)|›]
  · rw [ite_eq_right hT]
    have h12 := (wT_iff hx).2 hT
    obtain ⟨fA, eA⟩ := thAbs_spec hx h12 h10
    have hpos : 0 < Real.tanh (|val x|) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (lt_of_lt_of_le (by norm_num) h12)) (Real.cosh_pos _)
    have hv := val_sign hx
    split_ifs with hs
    · -- `x ≥ 0`
      have hb : ¬ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
        rw [BitVec.toNat_ofNat] at hs
        have := bits32_lt x
        rw [Nat.mod_eq_of_lt this] at hs
        exact not_le.2 hs
      rw [ite_eq_right hb, one_mul] at hv
      have et : Real.tanh (val x) = Real.tanh (|val x|) := congrArg _ hv
      rw [et]
      refine ⟨fA, to_ulp8 hpos.ne' ?_⟩
      rw [abs_of_pos hpos]; exact eA
    · -- `x < 0`
      have hb : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
        rw [BitVec.toNat_ofNat] at hs
        have := bits32_lt x
        rw [Nat.mod_eq_of_lt this] at hs
        exact not_lt.1 hs
      rw [ite_eq_left hb] at hv
      rw [neg_one_mul] at hv
      have et : Real.tanh (val x) = -Real.tanh (|val x|) :=
        (congrArg Real.tanh hv).trans (Real.tanh_neg _)
      refine ⟨neg_fin fA, ?_⟩
      rw [val_neg fA, et, ulp_neg',
        show -val (thAbsF x) - -Real.tanh (|val x|) = -(val (thAbsF x) - Real.tanh (|val x|)) by ring,
        abs_neg]
      refine to_ulp8 hpos.ne' ?_
      rw [abs_of_pos hpos]; exact eA

/-! ## The promise -/

/-- **`tanhf_p3`** within `8` ulp, around a faithful `slow`. -/
theorem thFull_tanh {slow : Binary32 → Binary32} (hs : TanhSpec32 slow 0) :
    TanhSpec32 (thFullF slow) 3 := by
  obtain ⟨hs1, hi, hni, hnan, -⟩ := hs
  refine ⟨fun x hx => ?_, ?_, ?_, fun x h => ?_, fun x hx h0 => ?_⟩
  · unfold thFullF
    by_cases hc : (axW x).toNat < wThr10.toNat
    · rw [ite_eq_left hc]; exact thFast_spec hx (below10 hc).2
    · rw [ite_eq_right hc]; exact F32.close_mono (hs1 x hx) (by norm_num)
  · unfold thFullF; rw [ite_eq_right (by decide)]; exact hi
  · unfold thFullF; rw [ite_eq_right (by decide)]; exact hni
  · have hc : ¬ (axW x).toNat < wThr10.toNat := fun hc => nan_not_fin h (below10 hc).1
    unfold thFullF; rw [ite_eq_right hc]; exact hnan x h
  · have h10 : (axW x).toNat < wThr10.toNat := by
      by_contra hc
      have := (ax_cmp hx (c := 0x41200000) (by norm_num) (by norm_num)).2 hc
      have hc' : wordAbs32 0x41200000 = 10 := by unfold wordAbs32; norm_num
      rw [hc', h0, abs_zero] at this; norm_num at this
    have hT : (axW x).toNat < wThrT.toNat := by
      by_contra hc
      have := (wT_iff hx).2 hc
      rw [h0, abs_zero] at this; norm_num at this
    unfold thFullF thFastF; rw [ite_eq_left h10, ite_eq_left hT]

end Mathri.Sinh
