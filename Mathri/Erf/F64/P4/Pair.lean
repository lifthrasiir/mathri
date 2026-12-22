/-
The kernel of the binary64 `erf_p4` as a pair `(s, l)` for `erf x` (`Mathri.Erf.PairQ`): `s + l`
within `2^-49·|erf x|`, `|l| ≤ |s|/4`, `|s| ≤ 2`: what `erfc_p5` needs from it.
-/
module

public import Mathri.Erf.F64.P4.Spec
import Mathri.F64.Mode
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.Erf.F64.P4.Data (words)

set_option exponentiation.threshold 2000

/-- What the kernel of `erf_p4` promises for `erf v`. -/
def PairQ (v : ℝ) (p : Binary64 × Binary64) : Prop :=
  Fin64 p.1 ∧ Fin64 p.2 ∧ |val p.1 + val p.2 - erf v| ≤ e64QB * |erf v| ∧
    |val p.2| ≤ |val p.1| / 4 ∧ |val p.1| ≤ 2

private theorem wa_small'' : wordAbs wSmall64 = 1 / 16 := by unfold wordAbs wSmall64; norm_num
private theorem wa_tiny'' : wordAbs wTiny64 = 2 ^ (-30 : ℤ) := by unfold wordAbs wTiny64; norm_num

private theorem s_le_two {s l e B : ℝ} (hl : |l| ≤ |s| / 4) (h : |s + l - e| ≤ B * |e|)
    (he : |e| ≤ 1) (hB : B ≤ 1 / 2 ^ 40) : |s| ≤ 2 := by
  have h1 := abs_sub_abs_le_abs_sub (s + l) e
  have h2 := abs_add_le s (-l)
  have h3 : |s + l| ≤ |e| + B * |e| := by linarith only [h1, h]
  have h4 : |s| ≤ |s + l| + |l| := by
    have := abs_sub (s + l) l
    rw [add_sub_cancel_right] at this; exact this
  have h5 : B * |e| ≤ 1 / 2 ^ 40 := by
    have := mul_le_mul hB he (abs_nonneg e) (by positivity)
    linarith only [this]
  linarith only [h3, h4, hl, h5, he]

/-- **The kernel's pair** on `2^-30 ≤ |x| < 95/16`, in any mode. -/
theorem e64QKer_pair (nf : Bool) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    PairQ (val x) (e64QKerM nf m words x) := by
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hAd
  have hax : (bits64 x &&& 0x7fffffffffffffff#64) = BitVec.ofNat 64 A :=
    BitVec.eq_of_toNat_eq (by rw [word64_abs_toNat, BitVec.toNat_ofNat]; omega)
  have hx30 : (2 : ℝ) ^ (-30 : ℤ) ≤ |val x| :=
    wa_tiny'' ▸ word_ge hx (by unfold wTiny64; norm_num) h1
  have hAn : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
  have hker : e64QKerM nf m words x = if A < wSmall64 then e64SmallM m words x else
      (if ExecFloat.Binary.toNatBits x < 0x8000000000000000 then
        e64QCellM nf m words (BitVec.ofNat 64 A)
      else (-(e64QCellM nf m words (BitVec.ofNat 64 A)).1,
        -(e64QCellM nf m words (BitVec.ofNat 64 A)).2)) := by
    unfold e64QKerM e64KerG
    rw [hax]; dsimp only
    rw [hAn, sp64_bits]
  have hB : (e64QB : ℝ) = 1 / 2 ^ 49 := by unfold e64QB; push_cast; ring
  have hea : |erf (val x)| ≤ 1 := by
    have e1 := erf_lt_one (val x)
    have e2 := neg_one_lt_erf (val x)
    exact abs_le.2 ⟨by linarith only [e2], by linarith only [e1]⟩
  rw [hker]
  by_cases hs : A < wSmall64
  · rw [ite_eq_left hs]
    have hx16 : |val x| < 1 / 16 :=
      wa_small'' ▸ (word_cmp hx (by unfold wSmall64; norm_num)).1 hs
    obtain ⟨s1, s2, s3, s4, -, -, -⟩ : SmallConcl F64.Data.smallS F64.Data.smallN F64.Data.smallP
        F64.Data.smallM x (e64SmallM m words x) := small64_spec F64.Cert.small m hx hx30 hx16
    have hB' : (e64B : ℝ) = 1 / 2 ^ 54 - 1 / 2 ^ 60 := by unfold e64B; push_cast; ring
    have s3' : |val (e64SmallM m words x).1 + val (e64SmallM m words x).2 - erf (val x)| ≤
        e64QB * |erf (val x)| := by
      rw [hB]; rw [hB'] at s3
      have := mul_le_mul_of_nonneg_right (by norm_num : (1 / 2 ^ 54 - 1 / 2 ^ 60 : ℝ) ≤ 1 / 2 ^ 49)
        (abs_nonneg (erf (val x)))
      linarith only [s3, this]
    exact ⟨s1, s2, s3', s4, s_le_two s4 s3' hea (by rw [hB]; norm_num)⟩
  · rw [ite_eq_right hs]
    have hw := toNatBits_lt64 x
    have h16 : 0x3fb0000000000000 ≤ A := by unfold wSmall64 at hs; omega
    obtain ⟨c1, c2, c3, c4⟩ := e64QCell_spec nf m hx hAd.symm h16 h2
    have hpos := le_abs_of_word hx (T := 1019) (by norm_num) (by omega)
    generalize e64QCellM nf m words (BitVec.ofNat 64 A) = p at c1 c2 c3 c4
    have hy2 : |val p.1| ≤ 2 := by
      have he : erf (|val x|) ≤ 1 := (erf_lt_one (|val x|)).le
      have hz := erf_nonneg (abs_nonneg (val x))
      have hB1 : (e64QB : ℝ) ≤ 1 := by rw [hB]; norm_num
      have := abs_sub_abs_le_abs_sub (val p.1) (erf (|val x|))
      rw [abs_of_nonneg hz] at this
      nlinarith only [this, c4, he, hz, hB1]
    by_cases hsg : ExecFloat.Binary.toNatBits x < 0x8000000000000000
    · rw [ite_eq_left hsg]
      rw [abs_of_nonneg (hpos.2.1 hsg)] at c4
      refine ⟨c1, c2, ?_, by rw [c3, abs_zero]; exact div_nonneg (abs_nonneg _) (by norm_num), hy2⟩
      rw [c3, add_zero, abs_of_nonneg (erf_nonneg (hpos.2.1 hsg))]
      exact c4
    · rw [ite_eq_right hsg]
      have h0 : val x ≤ 0 := hpos.2.2 (by omega)
      rw [abs_of_nonpos h0] at c4
      have hneg : erf (-val x) = -erf (val x) := erf_neg _
      have hz : erf (val x) ≤ 0 := by
        have := erf_nonneg (x := -val x) (by linarith)
        rw [hneg] at this; linarith
      refine ⟨neg_fin c1, neg_fin c2, ?_, ?_, by rw [val_neg c1, abs_neg]; exact hy2⟩
      · rw [val_neg c1, val_neg c2, c3, neg_zero, add_zero, abs_of_nonpos hz]
        rw [hneg] at c4
        have e : -val p.1 - erf (val x) = -(val p.1 - -erf (val x)) := by ring
        rw [e, abs_neg]; exact c4
      · rw [val_neg c2, c3, neg_zero, abs_zero]; exact div_nonneg (abs_nonneg _) (by norm_num)

end Mathri.Erf
