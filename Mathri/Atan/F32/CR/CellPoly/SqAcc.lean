/-
The kernels of `mathri_asinf_cr` and `mathri_acosf_cr` on the square-root reduction
(`Mathri.Atan.asqAsinKerM`, `Mathri.Atan.asqAcosKerM`) in any mode `m`: on `2^-12 ≤ |x| < 1`
(`asinf`) and `0 < |x| < 1` (`acosf`), within `2^-49·|f(x)|` of `f(x)`, the margin of the axioms
`Mathri.TMD.asinf_cell` and `Mathri.TMD.acosf_cell`. Each of the four `(K, C)` of
`Mathri.Atan.asqKer_err` gives `f(x)` through `arcsin a = π/2 - 2·arcsin √((1 - a)/2)`
(`Mathri.Atan.sq_halve`) and `arccos a = π/2 - arcsin a`.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.SqFn
import Mathri.Atan.F32.CR.CellPoly.SqErr
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.Atan.F32.CR.CellPoly.Tiny
import Mathri.Atan.F64.P0.SqCore
import Mathri.F32.Cmp
import Mathri.F32.Grid
import Mathri.F32.Sign
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atan

variable (nf : Bool)

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  Mathri.Atan.F64.P0.SqData Mathri.Sinh _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `a ≤ arcsin a` on `[0, 1]`. -/
theorem asq_le_arcsin {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : a ≤ arcsin a := by
  have hs := sin_le (arcsin_nonneg.2 h0)
  rwa [sin_arcsin (by linarith only [h0]) h1] at hs

/-- `asqLo` on the magnitude word of `x`: `|x| < 1/2`. -/
theorem asq_lo_iff {x : Binary32} (hx : F32.Fin32 x) :
    asqLo (F32.wordOf x &&& 0x7fffffff#32) = true ↔ |F32.val x| < 1 / 2 := by
  have c := F32.word_cmp32 hx (c := 0x3f000000) (by norm_num)
  have w : F32.wordAbs32 0x3f000000 = 1 / 2 := by unfold F32.wordAbs32; norm_num
  rw [w] at c
  unfold asqLo
  rw [F32.ax_toNat, show (0x3f000000#32).toNat = 0x3f000000 from rfl, decide_eq_true_iff]
  refine ⟨c.1, fun h => ?_⟩
  by_contra hc
  rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f000000 ∨
    0x3f000000 < ExecFloat.Binary.toNatBits x % 2 ^ 31) with e | e
  · rw [c.2.1 e] at h; exact lt_irrefl _ h
  · have := c.2.2 e; linarith only [this, h]

/-- `asqPos` on the word of `x`: the sign bit is clear. -/
theorem asq_pos_iff (x : Binary32) :
    asqPos (F32.wordOf x) = true ↔ ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
  have hu32 := F32.bits32_lt x
  have hu' : (F32.wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
    show (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32]
  unfold asqPos
  rw [hu', show (0x80000000#32).toNat = 2 ^ 31 from rfl, decide_eq_true_iff]

private theorem asq_c_bounds :
    (884279719003555 / 562949953421312 : ℝ) ≤ 1571 / 1000 ∧
      (884279719003555 / 281474976710656 : ℝ) ≤ 3142 / 1000 ∧
      157 / 100 ≤ (884279719003555 / 562949953421312 : ℝ) ∧
      314 / 100 ≤ (884279719003555 / 281474976710656 : ℝ) := by norm_num

/-- **The kernel of `asinf`** on `2^-12 ≤ |x| < 1`: within `2^-49·|arcsin x|` of `arcsin x`. -/
theorem asqAsinKer_acc (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    Fin64 (asqAsinKerM nf m (F32.wordOf x)) ∧
      |val (asqAsinKerM nf m (F32.wordOf x)) - arcsin (F32.val x)| ≤
        1 / 2 ^ 49 * |arcsin (F32.val x)| := by
  obtain ⟨fX, vX⟩ := arcAbs hx
  obtain ⟨b1, b2, -, -⟩ := arc_abs_bounds hx
  have hA0 := b1 hw0
  have hA1 := b2 hw1
  have hlo := asq_lo_iff hx
  have hpos := asq_pos_iff x
  have hsg := F32.val_word_sign x hx
  have hg : F32.OnGrid |F32.val x| := vX ▸ F32.onGrid_val fX
  set a := |F32.val x| with ha
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) hA0
  have hSa := asq_le_arcsin ha0.le hA1.le
  have hS0 : 0 ≤ arcsin a := arcsin_nonneg.2 ha0.le
  obtain ⟨fp2, vp2⟩ := acpPi2_val
  obtain ⟨fmp2, vmp2⟩ := asq_mpi2
  have pe := asq_pi2_err
  have cb := asq_c_bounds
  unfold asqAsinKerM asqAsinK asqAsinC
  by_cases hl : a < 1 / 2
  · rw [ite_eq_left (hlo.2 hl), ite_eq_left (hlo.2 hl)]
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [ite_eq_left (hpos.2 hp)]
      have hv : F32.val x = a := (abs_of_nonneg (hsg.1 hp)).symm
      obtain ⟨fy, ey⟩ := asqKer_err nf m asq_one.1 (Or.inl asq_one.2) asq_zero.1
        (by rw [asq_zero.2]; norm_num) fX vX ha0 hA1 hlo (Or.inl ⟨hl, rfl⟩)
      refine ⟨fy, ?_⟩
      rw [asq_one.2, asq_zero.2, show (1 : ℝ) * arcsin a + 0 = arcsin a by ring,
        show |(1 : ℝ) * a + 0| = a by rw [one_mul, add_zero, abs_of_pos ha0], abs_one] at ey
      rw [hv, abs_of_nonneg hS0]
      linarith only [ey, hSa, hA0]
    · rw [ite_eq_right (fun h => hp (hpos.1 h))]
      have hv : F32.val x = -a := by
        have := hsg.2.1 (by omega); rw [ha, abs_of_nonpos this, neg_neg]
      obtain ⟨fy, ey⟩ := asqKer_err nf m asq_mone.1 (Or.inr (Or.inl asq_mone.2)) asq_zero.1
        (by rw [asq_zero.2]; norm_num) fX vX ha0 hA1 hlo (Or.inl ⟨hl, rfl⟩)
      refine ⟨fy, ?_⟩
      rw [asq_mone.2, asq_zero.2, show (-1 : ℝ) * arcsin a + 0 = -arcsin a by ring,
        show |(-1 : ℝ) * a + 0| = a by rw [neg_one_mul, add_zero, abs_neg, abs_of_pos ha0],
        abs_neg, abs_one] at ey
      rw [hv, arcsin_neg, abs_neg, abs_of_nonneg hS0]
      linarith only [ey, hSa, hA0]
  · have hh : 1 / 2 ≤ a := not_lt.1 hl
    have hnl : ¬ asqLo (F32.wordOf x &&& 0x7fffffff#32) = true := fun h => hl (hlo.1 h)
    rw [ite_eq_right hnl, ite_eq_right hnl]
    set Z := √((1 - a) / 2) with hZ
    have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
    have hZ2 : Z ^ 2 = (1 - a) / 2 := Real.sq_sqrt (by linarith only [hA1])
    have hZ1 : Z ≤ 1 / 2 := by nlinarith only [hZ0, hZ2, hh]
    have hZb := asq_arcsin_bounds hZ0 hZ1
    have hhalf : arcsin a = π / 2 - 2 * arcsin Z := sq_halve hh hA1.le
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [ite_eq_left (hpos.2 hp), ite_eq_left (hpos.2 hp)]
      have hv : F32.val x = a := (abs_of_nonneg (hsg.1 hp)).symm
      obtain ⟨fy, ey⟩ := asqKer_err nf m asq_mtwo.1 (Or.inr (Or.inr (Or.inr asq_mtwo.2))) fp2
        (by rw [vp2, abs_of_pos (by norm_num)]; norm_num) fX vX ha0 hA1 hlo
        (Or.inr ⟨hh, rfl⟩)
      refine ⟨fy, ?_⟩
      rw [asq_mtwo.2, vp2, show |(-2 : ℝ)| = 2 by norm_num] at ey
      rw [hv, abs_of_nonneg hS0]
      generalize (884279719003555 / 562949953421312 : ℝ) = c at *
      have hV : |-2 * Z + c| ≤ arcsin a + |c - π / 2| + 2 * (arcsin Z - Z) := by
        have e : -2 * Z + c = arcsin a + (c - π / 2) + 2 * (arcsin Z - Z) := by
          rw [hhalf]; ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by linarith only [hZb.1] : 0 ≤ 2 * (arcsin Z - Z))]
        have := abs_add_le (arcsin a) (c - π / 2)
        rw [abs_of_nonneg hS0] at this
        linarith only [this]
      refine le_trans (abs_sub_le _ (-2 * arcsin Z + c) _) ?_
      rw [show -2 * arcsin Z + c - arcsin a = c - π / 2 by rw [hhalf]; ring]
      linarith only [ey, hV, pe, hZb.2, hZ1, hZ0, hh, hSa]
    · rw [ite_eq_right (fun h => hp (hpos.1 h)), ite_eq_right (fun h => hp (hpos.1 h))]
      have hv : F32.val x = -a := by
        have := hsg.2.1 (by omega); rw [ha, abs_of_nonpos this, neg_neg]
      obtain ⟨fy, ey⟩ := asqKer_err nf m asq_two.1 (Or.inr (Or.inr (Or.inl asq_two.2))) fmp2
        (by rw [vmp2, abs_neg, abs_of_pos (by norm_num)]; norm_num) fX vX ha0 hA1 hlo
        (Or.inr ⟨hh, rfl⟩)
      refine ⟨fy, ?_⟩
      rw [asq_two.2, vmp2, show |(2 : ℝ)| = 2 by norm_num] at ey
      rw [hv, arcsin_neg, abs_neg, abs_of_nonneg hS0]
      generalize (884279719003555 / 562949953421312 : ℝ) = c at *
      have hV : |2 * Z + -c| ≤ arcsin a + |c - π / 2| + 2 * (arcsin Z - Z) := by
        have e : 2 * Z + -c = -(arcsin a + (c - π / 2) + 2 * (arcsin Z - Z)) := by
          rw [hhalf]; ring
        rw [e, abs_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by linarith only [hZb.1] : 0 ≤ 2 * (arcsin Z - Z))]
        have := abs_add_le (arcsin a) (c - π / 2)
        rw [abs_of_nonneg hS0] at this
        linarith only [this]
      refine le_trans (abs_sub_le _ (2 * arcsin Z + -c) _) ?_
      rw [show 2 * arcsin Z + -c - -arcsin a = -(c - π / 2) by rw [hhalf]; ring, abs_neg]
      linarith only [ey, hV, pe, hZb.2, hZ1, hZ0, hh, hSa]

/-- **The kernel of `acosf`** on `0 < |x| < 1`: within `2^-49·arccos x` of `arccos x`. -/
theorem asqAcosKer_acc (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    Fin64 (asqAcosKerM nf m (F32.wordOf x)) ∧
      |val (asqAcosKerM nf m (F32.wordOf x)) - arccos (F32.val x)| ≤
        1 / 2 ^ 49 * arccos (F32.val x) := by
  obtain ⟨fX, vX⟩ := arcAbs hx
  obtain ⟨-, b2, -, -⟩ := arc_abs_bounds hx
  have hA1 := b2 hw1
  have hlo := asq_lo_iff hx
  have hpos := asq_pos_iff x
  have hsg := F32.val_word_sign x hx
  have hg : F32.OnGrid |F32.val x| := vX ▸ F32.onGrid_val fX
  set a := |F32.val x| with ha
  have ha0 : 0 < a := abs_pos.2 hx0
  have hS0 : 0 ≤ arcsin a := arcsin_nonneg.2 ha0.le
  obtain ⟨fp2, vp2⟩ := acpPi2_val
  obtain ⟨fpi, vpi⟩ := arcPi_val
  have pe := asq_pi2_err
  have pe2 := asq_pi_err
  have cb := asq_c_bounds
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  unfold asqAcosKerM asqAcosK asqAcosC
  by_cases hl : a < 1 / 2
  · rw [ite_eq_left (hlo.2 hl), ite_eq_left (hlo.2 hl)]
    have hZb := asq_arcsin_bounds ha0.le hl.le
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [ite_eq_left (hpos.2 hp)]
      have hv : F32.val x = a := (abs_of_nonneg (hsg.1 hp)).symm
      obtain ⟨fy, ey⟩ := asqKer_err nf m asq_mone.1 (Or.inr (Or.inl asq_mone.2)) fp2
        (by rw [vp2, abs_of_pos (by norm_num)]; norm_num) fX vX ha0 hA1 hlo (Or.inl ⟨hl, rfl⟩)
      refine ⟨fy, ?_⟩
      rw [asq_mone.2, vp2, abs_neg, abs_one] at ey
      generalize (884279719003555 / 562949953421312 : ℝ) = c at *
      rw [hv, arccos_eq_pi_div_two_sub_arcsin]
      have hV : |-1 * a + c| ≤ c := by
        rw [abs_le]; constructor <;> linarith only [hl, ha0, cb.1, cb.2.2.1]
      refine le_trans (abs_sub_le _ (-1 * arcsin a + c) _) ?_
      rw [show -1 * arcsin a + c - (π / 2 - arcsin a) = c - π / 2 by ring]
      linarith only [ey, hV, pe, hZb.2, hl, ha0, p1, cb.1]
    · rw [ite_eq_right (fun h => hp (hpos.1 h))]
      have hv : F32.val x = -a := by
        have := hsg.2.1 (by omega); rw [ha, abs_of_nonpos this, neg_neg]
      obtain ⟨fy, ey⟩ := asqKer_err nf m asq_one.1 (Or.inl asq_one.2) fp2
        (by rw [vp2, abs_of_pos (by norm_num)]; norm_num) fX vX ha0 hA1 hlo (Or.inl ⟨hl, rfl⟩)
      refine ⟨fy, ?_⟩
      rw [asq_one.2, vp2, abs_one] at ey
      generalize (884279719003555 / 562949953421312 : ℝ) = c at *
      rw [hv, arccos_neg, arccos_eq_pi_div_two_sub_arcsin]
      have hV : |1 * a + c| ≤ 1 / 2 + c := by
        rw [abs_le]; constructor <;> linarith only [hl, ha0, cb.1, cb.2.2.1]
      refine le_trans (abs_sub_le _ (1 * arcsin a + c) _) ?_
      rw [show 1 * arcsin a + c - (π - (π / 2 - arcsin a)) = c - π / 2 by ring]
      linarith only [ey, hV, pe, hS0, hl, ha0, p1, cb.1]
  · have hh : 1 / 2 ≤ a := not_lt.1 hl
    have hnl : ¬ asqLo (F32.wordOf x &&& 0x7fffffff#32) = true := fun h => hl (hlo.1 h)
    rw [ite_eq_right hnl, ite_eq_right hnl]
    have hZ13 := asq_Z_lb hg hh hA1
    set Z := √((1 - a) / 2) with hZ
    have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
    have hZ2 : Z ^ 2 = (1 - a) / 2 := Real.sq_sqrt (by linarith only [hA1])
    have hZ1 : Z ≤ 1 / 2 := by nlinarith only [hZ0, hZ2, hh]
    have hZb := asq_arcsin_bounds hZ0 hZ1
    have hhalf : arcsin a = π / 2 - 2 * arcsin Z := sq_halve hh hA1.le
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [ite_eq_left (hpos.2 hp), ite_eq_left (hpos.2 hp)]
      have hv : F32.val x = a := (abs_of_nonneg (hsg.1 hp)).symm
      obtain ⟨fy, ey⟩ := asqKer_err nf m asq_two.1 (Or.inr (Or.inr (Or.inl asq_two.2))) asq_zero.1
        (by rw [asq_zero.2]; norm_num) fX vX ha0 hA1 hlo (Or.inr ⟨hh, rfl⟩)
      refine ⟨fy, ?_⟩
      rw [asq_two.2, asq_zero.2, show (2 : ℝ) * arcsin Z + 0 = 2 * arcsin Z by ring,
        show |(2 : ℝ) * Z + 0| = 2 * Z by rw [add_zero, abs_of_nonneg (by positivity)],
        show |(2 : ℝ)| = 2 by norm_num] at ey
      rw [hv, arccos_eq_pi_div_two_sub_arcsin, hhalf,
        show π / 2 - (π / 2 - 2 * arcsin Z) = 2 * arcsin Z by ring]
      linarith only [ey, hZb.1, hZ13]
    · rw [ite_eq_right (fun h => hp (hpos.1 h)), ite_eq_right (fun h => hp (hpos.1 h))]
      have hv : F32.val x = -a := by
        have := hsg.2.1 (by omega); rw [ha, abs_of_nonpos this, neg_neg]
      obtain ⟨fy, ey⟩ := asqKer_err nf m asq_mtwo.1 (Or.inr (Or.inr (Or.inr asq_mtwo.2))) fpi
        (by rw [vpi, abs_of_pos (by norm_num)]; norm_num) fX vX ha0 hA1 hlo
        (Or.inr ⟨hh, rfl⟩)
      refine ⟨fy, ?_⟩
      rw [asq_mtwo.2, vpi, show |(-2 : ℝ)| = 2 by norm_num] at ey
      rw [hv, arccos_neg, arccos_eq_pi_div_two_sub_arcsin, hhalf]
      generalize (884279719003555 / 281474976710656 : ℝ) = q at *
      have hV : |-2 * Z + q| ≤ q := by
        rw [abs_le]; constructor <;> linarith only [hZ1, hZ0, cb.2.1, cb.2.2.2]
      refine le_trans (abs_sub_le _ (-2 * arcsin Z + q) _) ?_
      rw [show -2 * arcsin Z + q - (π - (π / 2 - (π / 2 - 2 * arcsin Z))) = q - π by ring]
      linarith only [ey, hV, pe2, hZb.2, hZ1, hZ0, p1, cb.2]

end Mathri.Atan
