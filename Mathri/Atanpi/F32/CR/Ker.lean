/-
The accuracy of `mathri_atanpif_cr`'s kernel (`Mathri.Atanpi.atpAbsM`) against `atanpi a`, in any
rounding mode (`atpAbs_acc`): within `6·2^-52·atanpi a` for every binary32 `0 < a < 2^25`.

* `2^-12 ≤ a`: the kernel of `mathri_atanf_cr` is within `2^-50·arctan a` (`Mathri.Atan.acpKer_acc`);
* `0 < a < 2^-12`, subnormals included: the table's index is `0`, with the centre and the
  angle `0`, so the reduction is `h = a`, exact, and the kernel is `h + h·q` (`acpEval_spec` with
  `T = 0`, `acpPoly_acc`); every binary64 involved is at least `2^-449`, normal;
* the product by `RN(1/π)`, within `2^-55` of `1/π` (`invPi_word`), adds one rounding.
-/
module

public import Mathri.Atanpi.F32.CR.Fn
public import Mathri.Atanpi.Spec
public import Mathri.Atan.F32.CR.CellPoly.Acc
import Mathri.Atan.F32.CR.CellPoly.Eval
import Mathri.Atan.F32.CR.CellPoly.RedSpec
import Mathri.Atan.F32.AtanKer
import Mathri.F32.Ops
import Mathri.F32.InMin
import Mathri.F32.Cmp
import Mathri.F32.Interval
import Mathri.F32.Sign
import Mathri.F64.ModeDiv
import Mathri.Real.Atan
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan FloatLib.Floats _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `RN(1/π)` is within `2^-55` of `1/π`. -/
theorem invPi_word :
    Fin64 (f64w wAtpInvPi) ∧ |val (f64w wAtpInvPi) - 1 / π| ≤ 1 / 2 ^ 55 := by
  obtain ⟨f, v⟩ := of_decodes (w := wAtpInvPi) (q := 5734161139222659 / 2 ^ 54) (by decide +kernel)
  refine ⟨f, ?_⟩
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have a1 : 1 / π < 1 / 3.14159265358979323846 := one_div_lt_one_div_of_lt (by norm_num) h1
  have a2 : 1 / 3.14159265358979323847 < 1 / π := one_div_lt_one_div_of_lt (by positivity) h2
  have hv : val (f64w wAtpInvPi) = 5734161139222659 / 2 ^ 54 := by
    rw [show f64w wAtpInvPi = ExecFloat.Binary.ofNatBits wAtpInvPi from rfl, v]; push_cast; ring
  rw [hv, abs_le]
  constructor <;> norm_num at a1 a2 ⊢ <;> linarith

/-- The binary32 of the word of `|x|`: finite, of the value `|x|`. -/
theorem abs_word {x : Binary32} (hx : F32.Fin32 x) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)).toNat
      : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)).toNat : Binary32) = |F32.val x| := by
  have hw := F32.bits32_lt x
  have e : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)).toNat =
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) := by
    rw [F32.toNatBits_abs, F32.ax_toNat, BitVec.toNat_ofNat]; omega
  rw [e, ExecFloat.Binary.ofNatBits_toNatBits]
  exact ⟨F32.abs_fin hx, F32.val_abs hx⟩

/-- `x/(1 + x²) ≤ arctan x`, so `x ≤ (1 + 2^-24)·arctan x` below `2^-12`. -/
private theorem le_arctan_small {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1 / 2 ^ 12) :
    a ≤ (1 + 1 / 2 ^ 24) * arctan a := by
  have h := Mathri.Real.div_one_add_sq_le_arctan h0.le
  have hd : 0 < 1 + a ^ 2 := by positivity
  rw [div_le_iff₀ hd] at h
  have ha2 : a ^ 2 ≤ 1 / 2 ^ 24 := by
    have : a ^ 2 ≤ (1 / 2 ^ 12) ^ 2 := pow_le_pow_left₀ h0.le h1 2
    linarith only [this]
  have hA := arctan_pos.2 h0
  nlinarith only [h, ha2, hA]

/-- **The tiny words** `1 ≤ w < 0x39800000`: the kernel of `mathri_atanf_cr` on them is
`h + h·q` with `h = a`, within `2^-50·arctan a`. -/
theorem acpKer_tiny (m : Mode) {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} (hI : ACPInst W c2 c4 c6 d)
    (hP : ACPPolyOK c2 c4 c6) {w : ℕ} (hw0 : 1 ≤ w) (hw1 : w < 0x39800000) :
    Fin64 (acpKerM m W (BitVec.ofNat 32 w)) ∧
      0 < F32.val (ExecFloat.Binary.ofNatBits w : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits w : Binary32) ≤ 1 / 2 ^ 12 ∧
      |val (acpKerM m W (BitVec.ofNat 32 w)) - arctan (F32.val (ExecFloat.Binary.ofNatBits w : Binary32))|
        ≤ 1 / 2 ^ 50 * arctan (F32.val (ExecFloat.Binary.ofNatBits w : Binary32)) := by
  have hw32 : (BitVec.ofNat 32 w).toNat = w := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- the binary32 `a` of the word, positive and at most `2^-12`
  set a : Binary32 := ExecFloat.Binary.ofNatBits w with hadef
  have hb : ExecFloat.Binary.toNatBits a = w := F32.bits_lt32 w (by omega)
  have haf : F32.Fin32 a := F32.fin_of_word (by omega)
  have hsg := F32.val_word_sign a haf
  rw [hb] at hsg
  have ha0 : 0 < F32.val a := lt_of_le_of_ne (hsg.1 (by omega)) (hsg.2.2.1 (by omega)).symm
  have ha1 : F32.val a ≤ 1 / 2 ^ 12 := by
    have c := F32.word_cmp32 haf (c := 0x39800000) (by norm_num)
    have cv : F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 := by unfold F32.wordAbs32; norm_num
    rw [cv, hb, Nat.mod_eq_of_lt (by omega : w < 2 ^ 31)] at c
    have := c.1 hw1
    rw [abs_of_pos ha0] at this
    exact this.le
  -- the reduction: `h = a`
  obtain ⟨fa, va⟩ := extM_spec m haf
  have hC := hI.C
  simp only [acpCOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hC
  obtain ⟨hlen, hdec⟩ := hC
  have hix : acpIx w = 0 := by unfold acpIx; rw [ite_eq_left (by omega)]
  obtain ⟨fc, vc⟩ := of_decodes (hdec 0 (by omega))
  have hc0 : (acpCQ 0 : ℝ) = 0 := by simp [acpCQ]
  rw [hc0] at vc
  have hab : |val (extM m a)| ≤ 1 := by
    rw [va, abs_of_pos ha0]; linarith only [ha1]
  obtain ⟨fs, vs⟩ := subM_exact m fa fc (by rw [vc, sub_zero]; exact hab.trans (by norm_num))
    (by rw [vc, sub_zero]; exact onGrid_val fa)
  have g0 : OnGrid (0 : ℝ) := by
    have := onGrid_of_int 0 0 (by norm_num) (by norm_num)
    simpa using this
  obtain ⟨fp, vp⟩ := mulM_exact m fa fc (by rw [vc, mul_zero, abs_zero]; positivity)
    (by rw [vc, mul_zero]; exact g0)
  obtain ⟨f1, v1⟩ := of_decodes (w := wACPOne) (q := 1) (by decide +kernel)
  obtain ⟨fd, vd⟩ := addM_exact m f1 fp
    (by rw [vp, vc, mul_zero, add_zero, v1]; norm_num)
    (by rw [vp, vc, mul_zero, add_zero]; exact onGrid_val f1)
  obtain ⟨fh, vh⟩ := divM_spec m fs fd (by rw [vd, vp, vc, mul_zero, add_zero, v1]; norm_num)
    (by
      rw [vd, vp, vc, mul_zero, add_zero, v1, vs, vc, sub_zero, Rat.cast_one, div_one]
      exact hab.trans (by norm_num))
  have hred : Fin64 (acpRedM m W (BitVec.ofNat 32 w)) ∧
      val (acpRedM m W (BitVec.ofNat 32 w)) = F32.val a := by
    have hcond : (BitVec.ofNat 32 w).toNat < (0x42800000#32).toNat := by
      rw [hw32]; exact lt_trans hw1 (by norm_num)
    unfold acpRedM
    dsimp only
    rw [acpTab_eq W hlen (by omega), hix, ite_eq_left hcond, hw32]
    refine ⟨fh, ?_⟩
    rw [show div64M m _ _ = ExecFloat.Binary.div _ _ m from rfl, vh, vd, vp, vc, mul_zero, add_zero,
      v1, vs, vc, sub_zero, Rat.cast_one, div_one, roundAtM_of_onGrid m (onGrid_val fa), va]
  obtain ⟨hf, hv⟩ := hred
  -- the table entry: `0`
  obtain ⟨eT, fT, vT, -, hBz⟩ := acpT_word hI (w := w) (by omega)
  have hB0 : acpBase w = 0 := hBz.1 (by omega)
  rw [hB0, sub_zero, mul_zero] at vT
  have hT0 : val (ExecFloat.Binary.ofNatBits (W.T.getD (acpIx w) 0).toNat : Binary64) = 0 :=
    abs_nonpos_iff.1 vT
  -- the evaluation and the polynomial
  set h := acpRedM m W (BitVec.ofNat 32 w)
  have hh : |val h| ≤ 1 / 63 := by rw [hv, abs_of_pos ha0]; linarith only [ha1]
  have hh0 : 1 / 2 ^ 200 ≤ |val h| := by
    rw [hv, abs_of_pos ha0]
    have c := F32.abs_ge_word haf (k := 1) (by norm_num) (by rw [hb]; omega)
    rw [abs_of_pos ha0] at c
    exact le_trans (by norm_num) c
  obtain ⟨fy, ey⟩ := acpEval_spec m hI.dec hI.bnd hf hh hh0 fT (by rw [hT0]; norm_num)
  have hK : acpKerM m W (BitVec.ofNat 32 w) =
      add64M m (ExecFloat.Binary.ofNatBits (W.T.getD (acpIx w) 0).toNat)
        (add64M m h (mul64M m h (acpPolyM m W h))) := by
    unfold acpKerM; rw [eT]
  rw [hT0, zero_add, ite_eq_left rfl, add_zero] at ey
  rw [← hK] at fy ey
  have hpoly := acpPoly_acc hP hh
  rw [hv] at ey hpoly
  rw [abs_of_pos ha0] at hpoly
  refine ⟨fy, ha0, ha1, ?_⟩
  set A := arctan (F32.val a)
  have hA := arctan_pos.2 ha0
  have hle := le_arctan_small ha0 ha1
  set Q := F32.val a * (1 + acpPolyR (c2 : ℝ) c4 c6 (F32.val a))
  have hQ : |Q| ≤ A + 1 / 2 ^ 55 * F32.val a := by
    have := abs_sub_abs_le_abs_sub Q A
    rw [abs_of_pos hA] at this
    linarith only [this, hpoly]
  have h1 : (1 + 1 / 256) / 2 ^ 52 * |Q| ≤ (1 + 1 / 256) / 2 ^ 52 * (A + 1 / 2 ^ 55 * F32.val a) :=
    mul_le_mul_of_nonneg_left hQ (by norm_num)
  have htri := abs_sub_le (val (acpKerM m W (BitVec.ofNat 32 w))) Q A
  linarith only [htri, ey, h1, hpoly, hle, hA]

/-- `|x| = a`, the binary32 of the word, from `2^-12` up (`Mathri.Atan.acpAQ`). -/
private theorem abs_acpAQ {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    |F32.val x| = (acpAQ (ExecFloat.Binary.toNatBits x % 2 ^ 31) : ℝ) := by
  rw [abs_of_word hx (by omega), acpAQ]
  have e1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 % 2 ^ 23 = ExecFloat.Binary.toNatBits x % 2 ^ 23 := by
    omega
  have e2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 / 2 ^ 23 =
      ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 := by omega
  rw [e1, e2]; push_cast; ring

/-- The kernel of `mathri_atanf_cr` on the word of `|x|`, `0 < |x| < ∞`: within `2^-50·arctan|x|`. -/
theorem acpKer_abs (m : Mode) {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} (hI : ACPInst W c2 c4 c6 d)
    (hP : ACPPolyOK c2 c4 c6) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) :
    Fin64 (acpKerM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31))) ∧
      0 < |F32.val x| ∧
      |val (acpKerM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31))) -
        arctan (|F32.val x|)| ≤ 1 / 2 ^ 50 * arctan |F32.val x| := by
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
  · obtain ⟨f, h0, -, e⟩ := acpKer_tiny m hI hP hw0 ht
    obtain ⟨-, va⟩ := abs_word hx
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at va
    rw [va] at h0 e
    exact ⟨f, h0, e⟩
  · obtain ⟨f, hA, e⟩ := acpKer_acc m hI hP (not_lt.1 ht) hw1
    rw [← abs_acpAQ hx (not_lt.1 ht)] at hA e
    exact ⟨f, arctan_pos.1 hA, e⟩

/-- The product's range: positive, normal, at most `4`. -/
theorem mul_invPi_range {A y p ε : ℝ} (hA150 : 1 / 2 ^ 150 ≤ A) (hA2 : A < 4)
    (hε : ε ≤ 1 / 2 ^ 49) (ey : |y - A| ≤ ε * A) (ep : |p - 1 / π| ≤ 1 / 2 ^ 55) :
    0 < y * p ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ y * p ∧ y * p ≤ 4 := by
  have hpi := pi_gt_three
  have hpi4 := pi_lt_four
  have hip1 : 1 / π < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hpi
  have hip2 : 1 / 4 < 1 / π := one_div_lt_one_div_of_lt (by positivity) hpi4
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) hA150
  have ep' := abs_le.1 ep
  have ey' := abs_le.1 ey
  have hεA : ε * A ≤ 1 / 2 ^ 49 * A := mul_le_mul_of_nonneg_right hε hA.le
  have hy0 : A / 2 ≤ y := by linarith only [ey'.1, hA, hεA]
  have hy1 : y ≤ 2 * A := by linarith only [ey'.2, hA, hεA]
  have hp0 : 1 / 5 ≤ p := by linarith only [ep'.1, hip2]
  have hp1 : p ≤ 1 / 2 := by linarith only [ep'.2, hip1]
  have h1 : A / 10 ≤ y * p := by nlinarith only [hy0, hp0, hA]
  have h4 : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by norm_num
  have h2 : y * p ≤ 2 * A * (1 / 2) :=
    mul_le_mul hy1 hp1 (by linarith only [hp0]) (by linarith only [hA])
  refine ⟨by linarith only [h1, hA], ?_, by linarith only [h2, hA2]⟩
  rw [h4]
  have h5 : (1 : ℝ) / 2 ^ 1022 ≤ 1 / 2 ^ 150 / 10 := by norm_num
  linarith only [h1, hA150, h5]

/-- The product's error: `y` within `ε·A`, `ε ≤ 2^-49`, `p` within `2^-55` of `1/π`, `r` the
product rounded within `2^-52`: `r` within `(ε + 2^-51)·A/π` of `A/π`. -/
theorem mul_invPi_err {A y p r ε : ℝ} (hA : 0 < A) (hε : ε ≤ 1 / 2 ^ 49) (ey : |y - A| ≤ ε * A)
    (ep : |p - 1 / π| ≤ 1 / 2 ^ 55) (er : |r - y * p| ≤ 1 / 2 ^ 52 * (y * p)) :
    |r - A * (1 / π)| ≤ (ε + 2 / 2 ^ 52) * (A * (1 / π)) := by
  have hpi4 := pi_lt_four
  have hip : 0 < 1 / π := by positivity
  have ey' := abs_le.1 ey
  have ep' := abs_le.1 ep
  have hεA : ε * A ≤ 1 / 2 ^ 49 * A := mul_le_mul_of_nonneg_right hε hA.le
  have hy0 : 0 < y := by linarith only [ey'.1, hA, hεA]
  have hp0 : 0 ≤ p := by
    have : (1 : ℝ) / 2 ^ 55 < 1 / π := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith only [hpi4]
    linarith only [ep'.1, this]
  have hAB : A ≤ 4 * (A * (1 / π)) := by
    have : A * (1 / π) * π = A := by field_simp
    have hB : 0 < A * (1 / π) := by positivity
    nlinarith only [this, hB, hpi4]
  have e2 : y * p ≤ (1 + 1 / 2 ^ 49) * A * (1 / π + 1 / 2 ^ 55) :=
    mul_le_mul (by linarith only [ey'.2, hεA]) (by linarith only [ep'.2]) hp0 (by positivity)
  have e3 : |y * (p - 1 / π)| ≤ (1 + 1 / 2 ^ 49) * A * (1 / 2 ^ 55) := by
    rw [abs_mul, abs_of_pos hy0]
    exact mul_le_mul (by linarith only [ey'.2, hεA]) ep (abs_nonneg _) (by positivity)
  have e4 : |(y - A) * (1 / π)| ≤ ε * (A * (1 / π)) := by
    rw [abs_mul, abs_of_pos hip, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ey hip.le
  have e : r - A * (1 / π) = (r - y * p) + y * (p - 1 / π) + (y - A) * (1 / π) := by ring
  have t : |r - A * (1 / π)| ≤ |r - y * p| + |y * (p - 1 / π)| + |(y - A) * (1 / π)| := by
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _ |>.trans (le_of_eq (by ring)))
  have e5 : (1 + 1 / 2 ^ 49) * A * (1 / π + 1 / 2 ^ 55) ≤
      (1 + 1 / 2 ^ 49) * (1 + 1 / 2 ^ 53) * (A * (1 / π)) := by
    nlinarith only [hAB, hA]
  have e6 : (1 + 1 / 2 ^ 49) * A * (1 / 2 ^ 55) ≤ (1 + 1 / 2 ^ 49) * (1 / 2 ^ 53) * (A * (1 / π)) := by
    nlinarith only [hAB, hA]
  have e7 : 1 / 2 ^ 52 * (y * p) ≤ 1 / 2 ^ 52 * ((1 + 1 / 2 ^ 49) * (1 + 1 / 2 ^ 53) * (A * (1 / π))) :=
    mul_le_mul_of_nonneg_left (e2.trans e5) (by norm_num)
  have hB : 0 < A * (1 / π) := by positivity
  have e8 : (ε + 2 / 2 ^ 52) * (A * (1 / π)) = ε * (A * (1 / π)) + 2 / 2 ^ 52 * (A * (1 / π)) := by
    ring
  linarith only [t, er, e7, e3, e6, e4, hB, e8]

/-- **The kernel of `mathri_atanpif_cr`**: on the word of `|x|`, `0 < |x| < ∞`, within
`6·2^-52·atanpi|x|` of `atanpi|x|`. -/
theorem atpAbs_acc (m : Mode) {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} (hI : ACPInst W c2 c4 c6 d)
    (hP : ACPPolyOK c2 c4 c6) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) :
    Fin64 (atpAbsM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31))) ∧
      0 < atanpiR |F32.val x| ∧
      |val (atpAbsM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31))) -
        atanpiR (|F32.val x|)| ≤ 6 / 2 ^ 52 * atanpiR |F32.val x| := by
  obtain ⟨fy, hA0, ey⟩ := acpKer_abs m hI hP hx hw0 hw1
  obtain ⟨fp, ep⟩ := invPi_word
  have hA : 0 < arctan |F32.val x| := arctan_pos.2 hA0
  have hA2 : arctan |F32.val x| < 2 := by
    have := arctan_lt_pi_div_two |F32.val x|; have := pi_lt_four; linarith
  have hx149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val x| := by
    have := F32.abs_ge_word hx (k := 1) (by norm_num) hw0
    simpa using this
  have hA150 : 1 / 2 ^ 150 ≤ arctan |F32.val x| := by
    have h1 : arctan ((2 : ℝ) ^ (-149 : ℤ)) ≤ arctan |F32.val x| := arctan_strictMono.monotone hx149
    have h2 := Mathri.Real.div_one_add_sq_le_arctan (x := (2 : ℝ) ^ (-149 : ℤ)) (by positivity)
    have h3 : (1 : ℝ) / 2 ^ 150 ≤ (2 : ℝ) ^ (-149 : ℤ) / (1 + ((2 : ℝ) ^ (-149 : ℤ)) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      norm_num
    exact h3.trans (h2.trans h1)
  have hε : (1 : ℝ) / 2 ^ 50 ≤ 1 / 2 ^ 49 := by norm_num
  obtain ⟨hyp0, hlo, hhi⟩ := mul_invPi_range hA150 (by linarith only [hA2]) hε ey ep
  obtain ⟨fr, vr⟩ := mulM_spec m fy fp
    (by rw [abs_of_pos hyp0]; exact hhi.trans (by norm_num))
  have er := roundAtM_relErr m (by rw [abs_of_pos hyp0]; exact hlo)
  rw [← vr, abs_of_pos hyp0, show 2 * u = 1 / 2 ^ 52 by norm_num [u]] at er
  refine ⟨fr, div_pos hA (by positivity), ?_⟩
  have hB : atanpiR |F32.val x| = arctan |F32.val x| * (1 / π) := by unfold atanpiR; ring
  rw [hB]
  have := mul_invPi_err hA hε ey ep er
  rwa [show (1 : ℝ) / 2 ^ 50 + 2 / 2 ^ 52 = 6 / 2 ^ 52 by norm_num] at this

end Mathri.Atanpi
