/-
**The binary64 `atan2` of the directed modes on the rows**, `Mathri.Atan2.F64.AnyMode.arFn`: within an ulp on
finite nonzero operands, or NaN (`arFn_spec`).
-/
module

public import Mathri.Atan2.F64.AnyMode.RowFn
public import Mathri.Real.Atan2
public import Mathri.Atan2.Row.KerMPoly
import Mathri.Atan2.F64.AnyMode.FarSpec
import Mathri.Atan2.Row.Shell64M
import Mathri.Atan2.Row.KerMQuot
import Mathri.Atan2.Row.KerMFront
import Mathri.Atan2.Row.KerMEnd
import Mathri.Atan2.F64.P0.RowRed
import Mathri.Atan2.F64.P0.RowSpec
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.Atan.F64.SpecWord
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- **The kernel of `atan2`** is faithful in a directed mode, for a low part `C·kl` of the constant. -/
theorem kmF_close {F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg 1 F H A₀ C₀ a b c t C g) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hq : 1 / 2 ^ 58 ≤ val a / val b) (hb1 : 1 / 2 ≤ val b)
    (hb2 : val b ≤ 1) {W : KcW} (hW : KmPoly W) {kl : ℕ} (fkl : Fin64 (d64 kl)) (bkl : |val (d64 kl)| ≤ 1 / 2 ^ 53)
    (hC : |val C + val C * val (d64 kl) - C₀| ≤ |C₀| / 2 ^ 90) :
    Fin64 (kmF W kl m a b c t C g) ∧ |val (kmF W kl m a b c t C g) - F| ≤ ulp F := by
  have hF := A.F61 hq
  have hF0 : 0 < |F| := lt_of_lt_of_le (by positivity) hF
  have hF7 := A.F4
  obtain ⟨fz, fR, fr, k1, k2, k3, bR, br⟩ := km_quot A m hq hb1 hb2
  obtain ⟨ffh, fl, p1, p2, hf7, hfF, hS, hord⟩ := km_front A m hF
  have hHF := A.HF
  have hH0 := A.H0
  have q0 : 0 < val a / val b := lt_of_lt_of_le (by positivity) hq
  have hb : 0 < val b := by linarith only [hb1]
  have hq2 := A.q2 q0
  rw [one_mul] at hq2 hHF
  have a0 : 0 ≤ val a := A.a0
  have a1 : val a ≤ 1 := A.ab.trans hb2
  have aq : val a ≤ 2 * |F| := by
    refine le_trans ?_ hq2
    rw [le_div_iff₀ hb]
    have := mul_le_mul_of_nonneg_left hb2 a0; linarith only [this]
  have tη : 1 / 2 ^ 1000 ≤ |F| / 2 ^ 400 := by
    have := div_le_div_of_nonneg_right hF (show (0 : ℝ) ≤ 2 ^ 400 by positivity)
    exact le_trans (by norm_num) this
  have ta : |F| / 2 ^ 400 ≤ 0.001 / 2 ^ 104 * |F| := by
    have : (1 : ℝ) / 2 ^ 400 ≤ 0.001 / 2 ^ 104 := by norm_num
    have := mul_le_mul_of_nonneg_right this hF0.le; linarith only [this]
  have hCk : |val C * val (d64 kl)| ≤ |F| / 2 ^ 50 := by
    have h1 : |val C| ≤ 4.03 * |F| := by
      have := abs_le_of_sub A.eC; linarith only [this, hS, A.t0, abs_nonneg C₀, hF0]
    have := pm h1 bkl; linarith only [this, hF0]
  unfold kmF
  dsimp only
  generalize (kmQuot m a b c g).1 = z at *
  generalize (kmQuot m a b c g).2.1 = R at *
  generalize (kmQuot m a b c g).2.2 = r at *
  generalize (kmFront m t C g).1 = fh at *
  generalize (kmFront m t C g).2 = l at *
  have bl : |val l| ≤ 1 := by linarith only [p2, hF7]
  obtain ⟨f1, e1, b1⟩ := am_fmaM m A.fC fkl fl A.C4 (bkl.trans (by norm_num : _ ≤ (1 : ℝ))) bl (by norm_num)
  have h1 := abs_add_le (val C * val (d64 kl)) (val l)
  generalize ExecFloat.Binary.fma C (d64 kl) l m = l1 at *
  have bl1 : |val l1| ≤ |F| / 2 ^ 46 := by
    have := abs_le_of_sub e1; linarith only [this, h1, hCk, p2, tη, ta, hF0]
  obtain ⟨fx, e2, -⟩ := am_fmaM m fR fr f1 bR br b1 (by norm_num)
  have h2 := abs_add_le (val R * val r) (val l1)
  have hz8 : |val z - val g * H| ≤ 8 / 2 ^ 52 := by linarith only [k2, hH0, a1]
  refine km_end A hF hW hm ffh fz fz fx hf7 hfF hord hz8 (by rw [one_mul]; linarith only [k2, hHF, aq, hF0])
    (by rw [one_mul, sub_self, abs_zero]; positivity) ?_ ?_
  · rw [show val (ExecFloat.Binary.fma R r l1 m) - (C₀ + val g * (1 * A₀) - val fh + 1 * (val g * H) - val z) =
      (val (ExecFloat.Binary.fma R r l1 m) - (val R * val r + val l1)) +
      (val l1 - (val C * val (d64 kl) + val l)) + (val C + val C * val (d64 kl) - C₀) +
      (val fh + val l - (val g * val t + val C)) + (val g * (val t - 1 * A₀) +
        (val z + val R * val r - val g * H)) by ring]
    have s1 := abs_add4 (val (ExecFloat.Binary.fma R r l1 m) - (val R * val r + val l1))
      (val l1 - (val C * val (d64 kl) + val l)) (val C + val C * val (d64 kl) - C₀)
      (val fh + val l - (val g * val t + val C))
    have s2 := abs_add_le ((val (ExecFloat.Binary.fma R r l1 m) - (val R * val r + val l1)) +
      (val l1 - (val C * val (d64 kl) + val l)) + (val C + val C * val (d64 kl) - C₀) +
      (val fh + val l - (val g * val t + val C))) (val g * (val t - 1 * A₀) +
        (val z + val R * val r - val g * H))
    have s3 := abs_add_le (val g * (val t - 1 * A₀)) (val z + val R * val r - val g * H)
    have s4 : |val g * (val t - 1 * A₀)| ≤ val t / 2 ^ 60 := by
      rw [abs_mul, A.g1, one_mul]; exact A.et60
    linarith only [s1, s2, s3, s4, e1, e2, h1, h2, hCk, p1, p2, k1, k3, bl1, hC, hS, aq, A.t0, abs_nonneg C₀,
      tη, ta, hF0]
  · have := abs_le_of_sub e2
    linarith only [this, h2, k3, bl1, aq, tη, ta, hF0]

end Mathri.Atan2.Row

namespace Mathri.Atan2.F64.AnyMode

open Mathri.IR Mathri.Atan Mathri.Atan2 Mathri.Atan2.Row Mathri.F64 FloatLib.Floats
open Mathri.Real (atan2R)
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- **`atan2` in a directed mode**: NaN, or within an ulp on finite nonzero `y`, `x`. -/
theorem arFn_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (y x : Binary64) :
    ExecFloat.Binary.isNaN (arFn.runM m y x) = true ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 (arFn.runM m y x) ∧
        |val (arFn.runM m y x) - atan2R (val y) (val x)| ≤ ulp (atan2R (val y) (val x))) := by
  unfold arFn Fn2D.runM
  rcases rowNear_casesM Mathri.Atan2.F32.CR.Row.tab (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (kmIR kcW wRowKl) (farMIR wPI2h wPIh (.div64 (v# 1) (v# 0))) m (fun w => ExecFloat.Binary.ofNatBits w) y x with
    ⟨hn, e⟩ | ⟨fy, fx, y0, x0, H, A₀, C₀, i, j, a, b, ρ, hj, hq, hb1, hb2, A, e⟩
  · have e2 := e.trans (farMIR_evalM (by decide) (by decide) m (fun w => ExecFloat.Binary.ofNatBits w) (qF := fun a b => ExecFloat.Binary.div a b m) y x
      (fun _ _ => rfl))
    have f := farM_atan2 hm hn
    rw [← e2] at f
    exact f
  · refine .inr ⟨fy, fx, y0, x0, ?_⟩
    rw [kmIR_evalM] at e
    rw [one_mul] at A
    obtain ⟨fkl, vkl⟩ := of_decodes (w := wRowKl) (q := 6325145425006033 / 2 ^ 107) (by decide +kernel)
    push_cast at vkl
    have r := kmF_close A hm hq hb1 hb2 kcW_polyM fkl (by rw [vkl, abs_of_pos (by positivity)]; norm_num) (by
      obtain ⟨n, h0, h1⟩ := oct_const Mathri.Atan2.F32.CR.Row.octs Mathri.Atan2.F32.CR.Row.h_close hj A
      have h2 := Mathri.Atan.sp64_pi2.1
      rw [Mathri.Atan.sp64_PI2h.2, Mathri.Atan.sp64_PI2l.2] at h2
      rw [h1, h0, vkl]
      have hp := Real.pi_gt_three
      have e : (n : ℝ) * ((Mathri.Atan2.F32.CR.Row.h : ℚ) : ℝ) + n * ((Mathri.Atan2.F32.CR.Row.h : ℚ) : ℝ) *
          (6325145425006033 / 2 ^ 107) - n * (1 * (Real.pi / 2)) =
          n * (((Mathri.Atan2.F32.CR.Row.h : ℚ) : ℝ) * (1 + 6325145425006033 / 2 ^ 107) - Real.pi / 2) := by ring
      rw [e, abs_mul, abs_mul, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [one_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
      have h3 := abs_le.1 h2
      unfold Mathri.Atan2.F32.CR.Row.h
      push_cast
      rw [abs_le]
      constructor <;> linarith only [h3.1, h3.2, hp])
    rw [← e] at r
    exact r

end Mathri.Atan2.F64.AnyMode
