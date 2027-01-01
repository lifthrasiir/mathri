/-
The two exponentials of `Mathri.Sinh.hyK` in any rounding mode: `q` against `e^(±z) - 1` with the tail of
the table (`hyQp_spec`, `hyQm_spec`), and `t + t·q` against `e^(±a)/2` (`hyK_spec`), within `7.65·2^-62`
relatively.
-/
module

public import Mathri.Sinh.F64.AnyMode.HypRed
public import Mathri.Exp2.F64.CR.QuickTable
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem c_spec : (Fin64 (d64 wHC3) ∧ |val (d64 wHC3) - 1 / 6| ≤ 1 / 2 ^ 55) ∧
    (Fin64 (d64 wHC5) ∧ |val (d64 wHC5) - 1 / 120| ≤ 1 / 2 ^ 59) ∧
    (Fin64 (d64 wQC4) ∧ |val (d64 wQC4) - 1 / 24| ≤ 1 / 2 ^ 57) ∧ Fin64 (d64 wQC2) ∧ val (d64 wQC2) = 1 / 2 := by
  have h3 := of_decodes (w := wHC3) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
  have h5 := of_decodes (w := wHC5) (q := 4803839602528529 / 2 ^ 59) (by decide +kernel)
  have h4 := of_decodes (w := wQC4) (q := 6004799503160661 / 144115188075855872) (by decide +kernel)
  have h2 := of_decodes (w := wQC2) (q := 1 / 2) (by decide +kernel)
  push_cast at h2
  refine ⟨⟨h3.1, ?_⟩, ⟨h5.1, ?_⟩, ⟨h4.1, ?_⟩, h2⟩
  · rw [h3.2, abs_le]; constructor <;> norm_num
  · rw [h5.2, abs_le]; constructor <;> norm_num
  · rw [h4.2, abs_le]; constructor <;> norm_num

/-- The factor of `r²` against `1/2 + ρ/6 + ρ²/24 + ρ³/120`, `ρ = ±r`. -/
private theorem hyP_real {ρ r2 e f p C3 C4 C5 : ℝ} (hr : |ρ| ≤ 13542 / 10 ^ 7)
    (h3 : |C3 - 1 / 6| ≤ 1 / 2 ^ 55) (h5 : |C5 - 1 / 120| ≤ 1 / 2 ^ 59) (h4 : |C4 - 1 / 24| ≤ 1 / 2 ^ 57)
    (er : |r2 - ρ * ρ| ≤ 1 / 4503599627370496 * |ρ * ρ| + 1 / 2 ^ 199)
    (ee : |e - (r2 * C4 + 1 / 2)| ≤ 1 / 4503599627370496 * |r2 * C4 + 1 / 2| + 1 / 2 ^ 199)
    (ef : |f - (r2 * C5 + C3)| ≤ 1 / 4503599627370496 * |r2 * C5 + C3| + 1 / 2 ^ 199)
    (ep : |p - (ρ * f + e)| ≤ 1 / 4503599627370496 * |ρ * f + e| + 1 / 2 ^ 199) :
    |r2 - ρ * ρ| ≤ 1 / 2 ^ 70 ∧ |r2| ≤ 1835 / 10 ^ 9 ∧
      |p - (1 / 2 + ρ * (1 / 6) + ρ * ρ * (1 / 24) + ρ * ρ * ρ * (1 / 120))| ≤ 1 / 2 ^ 51 ∧ |p| ≤ 501 / 1000 := by
  have hrr := pm hr hr
  have er' : |r2 - ρ * ρ| ≤ 1 / 2 ^ 70 := by norm_num at er hrr ⊢; linarith only [er, hrr]
  have r2a : |r2| ≤ 1835 / 10 ^ 9 := by
    have := abs_le_of_sub er'; norm_num at this hrr ⊢; linarith only [this, hrr]
  have c3 : |C3| ≤ 1667 / 10000 := by
    have := abs_le_of_sub h3; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at this
    norm_num at this ⊢; linarith only [this]
  have c4 : |C4| ≤ 1 / 20 := by
    have := abs_le_of_sub h4; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24)] at this
    norm_num at this ⊢; linarith only [this]
  have c5 : |C5| ≤ 1 / 100 := by
    have := abs_le_of_sub h5; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 120)] at this
    norm_num at this ⊢; linarith only [this]
  have m1 := pm r2a c4
  have m2 := pm r2a c5
  have sE : |r2 * C4 + 1 / 2| ≤ 50001 / 100000 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num at m1 ⊢; linarith only [m1]
  have sF : |r2 * C5 + C3| ≤ 1668 / 10000 := by
    refine (abs_add_le _ _).trans ?_; norm_num at m2 c3 ⊢; linarith only [m2, c3]
  have fa : |f| ≤ 1669 / 10000 := by have := abs_le_of_sub ef; norm_num at this ⊢; linarith only [this, sF]
  have ea : |e| ≤ 50002 / 100000 := by have := abs_le_of_sub ee; norm_num at this ⊢; linarith only [this, sE]
  have m3 := pm hr fa
  have sP : |ρ * f + e| ≤ 50026 / 100000 := by
    refine (abs_add_le _ _).trans ?_; norm_num at m3 ea ⊢; linarith only [m3, ea]
  refine ⟨er', r2a, ?_, by have := abs_le_of_sub ep; norm_num at this ⊢; linarith only [this, sP]⟩
  have n1 := pm hr (show |f - (r2 * C5 + C3)| ≤ 1 / 2 ^ 54 by norm_num at ef ⊢; linarith only [ef, sF])
  have n2 := pm er' c4
  have n3 := pm hrr h4
  have n4 := pm hr (pm er' c5)
  have n5 := pm hr (pm hrr h5)
  have n6 := pm hr h3
  have id : p - (1 / 2 + ρ * (1 / 6) + ρ * ρ * (1 / 24) + ρ * ρ * ρ * (1 / 120)) =
      ((p - (ρ * f + e)) + (e - (r2 * C4 + 1 / 2)) + ρ * (f - (r2 * C5 + C3)) + (r2 - ρ * ρ) * C4) +
      (ρ * ρ * (C4 - 1 / 24) + ρ * ((r2 - ρ * ρ) * C5) + ρ * (ρ * ρ * (C5 - 1 / 120)) + ρ * (C3 - 1 / 6)) := by
    ring
  rw [id]
  have t0 := abs_add_le ((p - (ρ * f + e)) + (e - (r2 * C4 + 1 / 2)) + ρ * (f - (r2 * C5 + C3)) + (r2 - ρ * ρ) * C4)
    (ρ * ρ * (C4 - 1 / 24) + ρ * ((r2 - ρ * ρ) * C5) + ρ * (ρ * ρ * (C5 - 1 / 120)) + ρ * (C3 - 1 / 6))
  have t1 := abs_add4 (p - (ρ * f + e)) (e - (r2 * C4 + 1 / 2)) (ρ * (f - (r2 * C5 + C3))) ((r2 - ρ * ρ) * C4)
  have t2 := abs_add4 (ρ * ρ * (C4 - 1 / 24)) (ρ * ((r2 - ρ * ρ) * C5)) (ρ * (ρ * ρ * (C5 - 1 / 120))) (ρ * (C3 - 1 / 6))
  norm_num at t0 t1 t2 n1 n2 n3 n4 n5 n6 ep ee ⊢
  linarith only [t0, t1, t2, n1, n2, n3, n4, n5, n6, ep, ee, sP, sE]

/-- `q` against `E + lam·(1 + E)`, `E = e^w - 1`, for `ρ` near `w`. -/
private theorem hyQ_real {ρ w lam r2 p l s q : ℝ} (hw : |w| ≤ 13541 / 10 ^ 7) (hr : |ρ| ≤ 13542 / 10 ^ 7)
    (hrw : |ρ - w| ≤ 28 / 10 / 2 ^ 62) (hlam : |lam| ≤ 1 / 2 ^ 42)
    (er : |r2 - ρ * ρ| ≤ 1 / 2 ^ 70) (r2a : |r2| ≤ 1835 / 10 ^ 9)
    (ep : |p - (1 / 2 + ρ * (1 / 6) + ρ * ρ * (1 / 24) + ρ * ρ * ρ * (1 / 120))| ≤ 1 / 2 ^ 51) (pa : |p| ≤ 501 / 1000)
    (el : |l - (lam * ρ + lam)| ≤ 1 / 4503599627370496 * |lam * ρ + lam| + 1 / 2 ^ 199)
    (es : |s - (ρ + l)| ≤ 1 / 4503599627370496 * |ρ + l| + 1 / 2 ^ 199)
    (eq : |q - (r2 * p + s)| ≤ 1 / 4503599627370496 * |r2 * p + s| + 1 / 2 ^ 199) :
    |q - (Real.exp w - 1 + lam * (1 + (Real.exp w - 1)))| ≤ 76 / 10 / 2 ^ 62 := by
  have hT := Mathri.Real.exp_taylor5 (t := ρ) (hr.trans (by norm_num))
  have h6 : |ρ| ^ 6 ≤ (13542 / 10 ^ 7) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hr 6
  -- `e^ρ` against `e^w`
  have hd : |Real.exp ρ - Real.exp w| ≤ 2805 / 1000 / 2 ^ 62 := by
    have e : Real.exp ρ - Real.exp w = Real.exp w * (Real.exp (ρ - w) - 1) := by
      rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
    have a := Real.abs_exp_sub_one_sub_id_le (x := ρ - w) (hrw.trans (by norm_num))
    have b : (ρ - w) ^ 2 ≤ (28 / 10 / 2 ^ 62) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrw 2
    have c : |Real.exp (ρ - w) - 1| ≤ 2801 / 1000 / 2 ^ 62 := by
      rw [show Real.exp (ρ - w) - 1 = (Real.exp (ρ - w) - 1 - (ρ - w)) + (ρ - w) by ring]
      refine (abs_add_le _ _).trans ?_
      norm_num at a b hrw ⊢; linarith only [a, b, hrw]
    have d : |Real.exp w| ≤ 1001357 / 1000000 := by
      have a := Real.abs_exp_sub_one_sub_id_le (x := w) (hw.trans (by norm_num))
      have b : w ^ 2 ≤ (13541 / 10 ^ 7) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
      have a' := (abs_le.1 a).2
      have w' := (abs_le.1 hw).2
      rw [abs_of_pos (Real.exp_pos _)]; norm_num at b w' ⊢; linarith only [a', b, w']
    rw [e]; exact (pm d c).trans (by norm_num)
  have hE : |Real.exp w - 1| ≤ 1356 / 10 ^ 6 := by
    have a := Real.abs_exp_sub_one_sub_id_le (x := w) (hw.trans (by norm_num))
    have b : w ^ 2 ≤ (13541 / 10 ^ 7) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [show Real.exp w - 1 = (Real.exp w - 1 - w) + w by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num at a b hw ⊢; linarith only [a, b, hw]
  have hrr := pm hr hr
  have sL : |lam * ρ + lam| ≤ 1002 / 1000 / 2 ^ 42 := by
    refine (abs_add_le _ _).trans ?_
    have := pm hlam hr; norm_num at this hlam ⊢; linarith only [this, hlam]
  have la : |l| ≤ 1003 / 1000 / 2 ^ 42 := by have := abs_le_of_sub el; norm_num at this sL ⊢; linarith only [this, sL]
  have sS : |ρ + l| ≤ 13543 / 10 ^ 7 := (abs_add_le _ _).trans (by norm_num at hr la ⊢; linarith only [hr, la])
  have sa : |s| ≤ 13544 / 10 ^ 7 := by have := abs_le_of_sub es; norm_num at this ⊢; linarith only [this, sS]
  have m1 := pm r2a pa
  have sQ : |r2 * p + s| ≤ 13554 / 10 ^ 7 := (abs_add_le _ _).trans (by norm_num at m1 sa ⊢; linarith only [m1, sa])
  have m2 := pm er pa
  have m3 := pm hrr ep
  have hlE : |ρ - (Real.exp w - 1)| ≤ 1834 / 10 ^ 9 := by
    have a := Real.abs_exp_sub_one_sub_id_le (x := w) (hw.trans (by norm_num))
    have b : w ^ 2 ≤ (13541 / 10 ^ 7) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [show ρ - (Real.exp w - 1) = (ρ - w) - (Real.exp w - 1 - w) by ring]
    refine (abs_sub _ _).trans ?_
    norm_num at a b hrw ⊢; linarith only [a, b, hrw]
  have m4 := pm hlam hlE
  have id : q - (Real.exp w - 1 + lam * (1 + (Real.exp w - 1))) =
      ((q - (r2 * p + s)) + (s - (ρ + l)) + (l - (lam * ρ + lam)) + (r2 - ρ * ρ) * p) +
      (ρ * ρ * (p - (1 / 2 + ρ * (1 / 6) + ρ * ρ * (1 / 24) + ρ * ρ * ρ * (1 / 120))) +
        -(Real.exp ρ - (1 + ρ + ρ ^ 2 / 2 + ρ ^ 3 / 6 + ρ ^ 4 / 24 + ρ ^ 5 / 120)) +
        (Real.exp ρ - Real.exp w) + lam * (ρ - (Real.exp w - 1))) := by ring
  rw [id]
  have t0 := abs_add_le ((q - (r2 * p + s)) + (s - (ρ + l)) + (l - (lam * ρ + lam)) + (r2 - ρ * ρ) * p)
      (ρ * ρ * (p - (1 / 2 + ρ * (1 / 6) + ρ * ρ * (1 / 24) + ρ * ρ * ρ * (1 / 120))) +
        -(Real.exp ρ - (1 + ρ + ρ ^ 2 / 2 + ρ ^ 3 / 6 + ρ ^ 4 / 24 + ρ ^ 5 / 120)) +
        (Real.exp ρ - Real.exp w) + lam * (ρ - (Real.exp w - 1)))
  have t1 := abs_add4 (q - (r2 * p + s)) (s - (ρ + l)) (l - (lam * ρ + lam)) ((r2 - ρ * ρ) * p)
  have t2 := abs_add4 (ρ * ρ * (p - (1 / 2 + ρ * (1 / 6) + ρ * ρ * (1 / 24) + ρ * ρ * ρ * (1 / 120))))
    (-(Real.exp ρ - (1 + ρ + ρ ^ 2 / 2 + ρ ^ 3 / 6 + ρ ^ 4 / 24 + ρ ^ 5 / 120)))
    (Real.exp ρ - Real.exp w) (lam * (ρ - (Real.exp w - 1)))
  rw [abs_neg] at t2
  norm_num at t0 t1 t2 m2 m3 m4 hT h6 hd eq es el sL sS sQ ⊢
  linarith only [t0, t1, t2, m2, m3, m4, hT, h6, hd, eq, es, el, sL, sS, sQ]

private theorem big60 {a : ℝ} (h : |a| ≤ 1000) : |a| ≤ 2 ^ (1023 : ℤ) := h.trans (by norm_num)

private theorem rfma (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h : |val a * val b + val c| ≤ 1000) : Fin64 (ExecFloat.Binary.fma a b c m) ∧
      |val (ExecFloat.Binary.fma a b c m) - (val a * val b + val c)| ≤
        1 / 4503599627370496 * |val a * val b + val c| + 1 / 2 ^ 199 := by
  obtain ⟨f, v⟩ := fmaM_val m ha hb hc (big60 h)
  exact ⟨f, weakM (by rw [v]; exact roundAtM_err m _)⟩

private theorem hyP_spec (m : Mode) {r ρ : Binary64} (fr : Fin64 r) (fρ : Fin64 ρ)
    (hρ : val r * val r = val ρ * val ρ) (hr : |val ρ| ≤ 13542 / 10 ^ 7) :
    Fin64 (ExecFloat.Binary.mul r r m) ∧ Fin64 (hyP m r ρ) ∧
      |val (ExecFloat.Binary.mul r r m) - val ρ * val ρ| ≤ 1 / 2 ^ 70 ∧
      |val (ExecFloat.Binary.mul r r m)| ≤ 1835 / 10 ^ 9 ∧
      |val (hyP m r ρ) - (1 / 2 + val ρ * (1 / 6) + val ρ * val ρ * (1 / 24) + val ρ * val ρ * val ρ * (1 / 120))| ≤
        1 / 2 ^ 51 ∧ |val (hyP m r ρ)| ≤ 501 / 1000 := by
  obtain ⟨⟨f3, h3⟩, ⟨f5, h5⟩, ⟨f4, h4⟩, f2, v2⟩ := c_spec
  have hrr := pm hr hr
  obtain ⟨g2, e2⟩ := mulM_err m fr fr (big60 (by rw [hρ]; exact hrr.trans (by norm_num)))
  have e2 := weakM e2
  rw [hρ] at e2
  set r2 := ExecFloat.Binary.mul r r m
  have r2a : |val r2| ≤ 1 := by have := abs_le_of_sub e2; norm_num at this hrr ⊢; linarith only [this, hrr]
  have c3 : |val (d64 wHC3)| ≤ 1 := by
    have := abs_le_of_sub h3; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at this
    norm_num at this ⊢; linarith only [this]
  have c4 : |val (d64 wQC4)| ≤ 1 := by
    have := abs_le_of_sub h4; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24)] at this
    norm_num at this ⊢; linarith only [this]
  have c5 : |val (d64 wHC5)| ≤ 1 := by
    have := abs_le_of_sub h5; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 120)] at this
    norm_num at this ⊢; linarith only [this]
  have c2 : |val (d64 wQC2)| ≤ 1 := by rw [v2]; norm_num
  have b5 : |val r2 * val (d64 wHC5) + val (d64 wHC3)| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith only [pm r2a c5, c3])
  have b4 : |val r2 * val (d64 wQC4) + val (d64 wQC2)| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith only [pm r2a c4, c2])
  obtain ⟨gf, ef⟩ := rfma m g2 f5 f3 (b5.trans (by norm_num))
  obtain ⟨ge, ee⟩ := rfma m g2 f4 f2 (b4.trans (by norm_num))
  have fa : |val (ExecFloat.Binary.fma r2 (d64 wHC5) (d64 wHC3) m)| ≤ 3 := by
    have := abs_le_of_sub ef; norm_num at this ⊢; linarith only [this, b5]
  have ea : |val (ExecFloat.Binary.fma r2 (d64 wQC4) (d64 wQC2) m)| ≤ 3 := by
    have := abs_le_of_sub ee; norm_num at this ⊢; linarith only [this, b4]
  have bp : |val ρ * val (ExecFloat.Binary.fma r2 (d64 wHC5) (d64 wHC3) m) +
      val (ExecFloat.Binary.fma r2 (d64 wQC4) (d64 wQC2) m)| ≤ 6 :=
    (abs_add_le _ _).trans (by have := pm hr fa; norm_num at this ⊢; linarith only [this, ea])
  obtain ⟨gp, ep⟩ := rfma m fρ gf ge (bp.trans (by norm_num))
  rw [v2] at ee
  obtain ⟨a1, a2, a3, a4⟩ := hyP_real hr h3 h5 h4 e2 ee ef ep
  exact ⟨g2, gp, a1, a2, a3, a4⟩

theorem hyQp_spec (m : Mode) {r lam : Binary64} {z : ℝ} (fr : Fin64 r) (fl : Fin64 lam)
    (hz : |z| ≤ 13541 / 10 ^ 7) (hrz : |val r - z| ≤ 28 / 10 / 2 ^ 62) (hlam : |val lam| ≤ 1 / 2 ^ 42) :
    Fin64 (hyQp m r lam) ∧
      |val (hyQp m r lam) - (Real.exp z - 1 + val lam * (1 + (Real.exp z - 1)))| ≤ 76 / 10 / 2 ^ 62 := by
  have hr : |val r| ≤ 13542 / 10 ^ 7 := by
    have := abs_le_of_sub hrz; norm_num at this hz ⊢; linarith only [this, hz]
  obtain ⟨g2, gp, e2, r2a, ep, pa⟩ := hyP_spec m fr fr rfl hr
  have bl : |val lam * val r + val lam| ≤ 1 :=
    (abs_add_le _ _).trans (by have := pm hlam hr; norm_num at this hlam ⊢; linarith only [this, hlam])
  obtain ⟨gl, el⟩ := rfma m fl fr fl (bl.trans (by norm_num))
  have la : |val (ExecFloat.Binary.fma lam r lam m)| ≤ 2 := by
    have := abs_le_of_sub el; norm_num at this ⊢; linarith only [this, bl]
  have bs : |val r + val (ExecFloat.Binary.fma lam r lam m)| ≤ 3 :=
    (abs_add_le _ _).trans (by norm_num at hr ⊢; linarith only [hr, la])
  obtain ⟨gs, es⟩ := addM_err m fr gl (big60 (bs.trans (by norm_num)))
  have es := weakM es
  have sa : |val (ExecFloat.Binary.add r (ExecFloat.Binary.fma lam r lam m) m)| ≤ 4 := by
    have := abs_le_of_sub es; norm_num at this ⊢; linarith only [this, bs]
  obtain ⟨gq, eq⟩ := rfma m g2 gp gs ((abs_add_le _ _).trans (by
    have := pm r2a pa; norm_num at this ⊢; linarith only [this, sa]))
  exact ⟨gq, hyQ_real hz hr hrz hlam e2 r2a ep pa el es eq⟩

theorem hyQm_spec (m : Mode) {r lam : Binary64} {z : ℝ} (fr : Fin64 r) (fl : Fin64 lam)
    (hz : |z| ≤ 13541 / 10 ^ 7) (hrz : |val r - z| ≤ 28 / 10 / 2 ^ 62) (hlam : |val lam| ≤ 1 / 2 ^ 42) :
    Fin64 (hyQm m r lam) ∧
      |val (hyQm m r lam) - (Real.exp (-z) - 1 + val lam * (1 + (Real.exp (-z) - 1)))| ≤ 76 / 10 / 2 ^ 62 := by
  have hr : |val r| ≤ 13542 / 10 ^ 7 := by
    have := abs_le_of_sub hrz; norm_num at this hz ⊢; linarith only [this, hz]
  have vn : val (-r) = -val r := val_neg fr
  have hr' : |val (-r)| ≤ 13542 / 10 ^ 7 := by rw [vn, abs_neg]; exact hr
  obtain ⟨g2, gp, e2, r2a, ep, pa⟩ := hyP_spec m fr (neg_fin fr) (by rw [vn]; ring) hr'
  have vl : val (-lam) = -val lam := val_neg fl
  have bl : |val (-lam) * val r + val lam| ≤ 1 := by
    rw [vl, neg_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; have := pm hlam hr; norm_num at this hlam ⊢; linarith only [this, hlam]
  obtain ⟨gl, el⟩ := rfma m (neg_fin fl) fr fl (bl.trans (by norm_num))
  have la : |val (ExecFloat.Binary.fma (-lam) r lam m)| ≤ 2 := by
    have := abs_le_of_sub el; norm_num at this ⊢; linarith only [this, bl]
  have bs : |val (ExecFloat.Binary.fma (-lam) r lam m) - val r| ≤ 3 :=
    (abs_sub _ _).trans (by norm_num at hr ⊢; linarith only [hr, la])
  obtain ⟨gs, es⟩ := subM_err m gl fr (big60 (bs.trans (by norm_num)))
  have es := weakM es
  have sa : |val (ExecFloat.Binary.sub (ExecFloat.Binary.fma (-lam) r lam m) r m)| ≤ 4 := by
    have := abs_le_of_sub es; norm_num at this ⊢; linarith only [this, bs]
  obtain ⟨gq, eq⟩ := rfma m g2 gp gs ((abs_add_le _ _).trans (by
    have := pm r2a pa; norm_num at this ⊢; linarith only [this, sa]))
  rw [vl, show -val lam * val r + val lam = val lam * val (-r) + val lam by rw [vn]; ring] at el
  rw [show val (ExecFloat.Binary.fma (-lam) r lam m) - val r =
    val (-r) + val (ExecFloat.Binary.fma (-lam) r lam m) by rw [vn]; ring] at es
  exact ⟨gq, hyQ_real (by rw [abs_neg]; exact hz) hr'
    (by rw [vn, show -val r - -z = -(val r - z) by ring, abs_neg]; exact hrz) hlam e2 r2a ep pa el es eq⟩

/-- What the kernel gives for one of the exponentials, `X` with `e^X`. -/
def HyHalf (t q : Binary64) (X : ℝ) : Prop :=
  Fin64 t ∧ Fin64 q ∧ 0 < val t ∧ val t ≤ 2 ^ 900 ∧ |val q| ≤ 1357 / 10 ^ 6 ∧
    |val t * val q + val t - Real.exp X| ≤ 765 / 100 / 2 ^ 62 * val t

private theorem half_err {s h lam q z A : ℝ} (hs : 0 < s) (h1 : 1 ≤ h) (hlam : |lam| ≤ 1 / 2 ^ 42)
    (hT : |h * (1 + lam) - A| ≤ h * (1 + lam) / 2 ^ 74) (hz : |z| ≤ 13541 / 10 ^ 7)
    (hq : |q - (Real.exp z - 1 + lam * (1 + (Real.exp z - 1)))| ≤ 76 / 10 / 2 ^ 62) :
    |q| ≤ 1357 / 10 ^ 6 ∧ |s * h * q + s * h - s * A * Real.exp z| ≤ 765 / 100 / 2 ^ 62 * (s * h) := by
  have hh : 0 < h := by linarith only [h1]
  have hE : |Real.exp z - 1| ≤ 1356 / 10 ^ 6 := by
    have a := Real.abs_exp_sub_one_sub_id_le (x := z) (hz.trans (by norm_num))
    have b : z ^ 2 ≤ (13541 / 10 ^ 7) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [show Real.exp z - 1 = (Real.exp z - 1 - z) + z by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num at a b hz ⊢; linarith only [a, b, hz]
  set E := Real.exp z - 1 with hEd
  have hE1 : |1 + E| ≤ 1002 / 1000 :=
    (abs_add_le _ _).trans (by rw [abs_one]; norm_num at hE ⊢; linarith only [hE])
  have hEt : |E + lam * (1 + E)| ≤ 13561 / 10 ^ 7 :=
    (abs_add_le _ _).trans ((add_le_add hE (pm hlam hE1)).trans (by norm_num))
  refine ⟨by have := abs_le_of_sub hq; norm_num at this hEt ⊢; linarith only [this, hEt], ?_⟩
  have hT' : |h * (1 + lam) - A| ≤ 2 / 2 ^ 74 * h := by
    have := (abs_le.1 hlam).2
    nlinarith only [hT, this, hh]
  have m1 := pm hT' hE1
  have m2 := pm (abs_of_pos hh).le hq
  have e : s * h * q + s * h - s * A * Real.exp z =
      s * ((h * (1 + lam) - A) * (1 + E) + h * (q - (E + lam * (1 + E)))) := by rw [hEd]; ring
  rw [e, abs_mul, abs_of_pos hs]
  have a1 := abs_add_le ((h * (1 + lam) - A) * (1 + E)) (h * (q - (E + lam * (1 + E))))
  have hsum : |(h * (1 + lam) - A) * (1 + E) + h * (q - (E + lam * (1 + E)))| ≤ 765 / 100 / 2 ^ 62 * h := by
    norm_num at a1 m1 m2 ⊢; linarith only [a1, m1, m2, hh]
  have := mul_le_mul_of_nonneg_left hsum hs.le
  linarith only [this]

private theorem half_of {t q : Binary64} {X z h lam A : ℝ} {n k : ℤ} {j : ℕ} (ft : Fin64 t)
    (fq : Fin64 q) (vt : val t = h * 2 ^ k) (h1 : 1 ≤ h) (h2 : h ≤ 1998 / 1000)
    (hlam : |lam| ≤ 1 / 2 ^ 42) (hA : A = 2 ^ ((j : ℝ) / 512))
    (hT : |h * (1 + lam) - A| ≤ h * (1 + lam) / 2 ^ 74) (hz : |z| ≤ 13541 / 10 ^ 7)
    (hzX : z = X - n * (Real.log 2 / 512)) (hn : n = 512 * k + j) (hk2 : k ≤ 899)
    (hq : |val q - (Real.exp z - 1 + lam * (1 + (Real.exp z - 1)))| ≤ 76 / 10 / 2 ^ 62) :
    HyHalf t q X := by
  have hk := two_zpow_pos k
  obtain ⟨hqa, hV⟩ := half_err hk h1 hlam hT hz hq
  have vt' : val t = 2 ^ k * h := by rw [vt, mul_comm]
  refine ⟨ft, fq, ?_, ?_, hqa, ?_⟩
  · rw [vt']; exact mul_pos hk (by linarith only [h1])
  · rw [vt']
    have a1 : (2 : ℝ) ^ k ≤ 2 ^ (899 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
    have a2 := mul_le_mul a1 (h2.trans (by norm_num : (1998 / 1000 : ℝ) ≤ 2)) (by linarith only [h1])
      (two_zpow_pos 899).le
    refine a2.trans (le_of_eq ?_)
    rw [show (2 : ℝ) ^ (899 : ℤ) = 2 ^ 899 from by norm_cast, ← pow_succ]
  · rw [vt', quickExp hzX hn, ← hA]; exact hV

private theorem grid_of {t h : ℝ} {m k : ℤ} (vt : t = h * 2 ^ k) (hm : h = m / 2 ^ 41) (h2 : h ≤ 1998 / 1000)
    (k1 : -6 ≤ k) (k2 : k ≤ 3) : t ≤ 16 ∧ ∃ i : ℤ, t = i / 2 ^ 47 := by
  have hk := two_zpow_pos k
  constructor
  · have : (2 : ℝ) ^ k ≤ 2 ^ (3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) k2
    rw [vt]
    have := mul_le_mul h2 this hk.le (by norm_num)
    norm_num at this ⊢; linarith only [this]
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + 6 by omega)
    refine ⟨m * 2 ^ i, ?_⟩
    rw [vt, hm, show k = (i : ℤ) - 6 by omega, zpow_sub₀ (by norm_num), zpow_natCast]
    push_cast; norm_num; ring

/-- **The kernel in any mode**: `e^a/2` and `e^-a/2`; below `1`, on a common grid. -/
theorem hyK_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true) (hs : quickShortOK T = true)
    (m : Mode) {a : Binary64} (ha : Fin64 a) (h0 : 0 ≤ val a) (hxa : val a ≤ 620) :
    HyHalf (hyK m T a).1.1 (hyK m T a).1.2 (val a - Real.log 2) ∧
      HyHalf (hyK m T a).2.1 (hyK m T a).2.2 (-val a - Real.log 2) ∧
      (val a ≤ 1 → (val (hyK m T a).1.1 ≤ 16 ∧ ∃ i : ℤ, val (hyK m T a).1.1 = i / 2 ^ 47) ∧
        (val (hyK m T a).2.1 ≤ 16 ∧ ∃ i : ℤ, val (hyK m T a).2.1 = i / 2 ^ 47)) := by
  obtain ⟨n, n0, n1, n2, hmod, fr, hrz, hz⟩ := hyRed_spec m ha h0 hxa
  have hw := toNatBits_lt64 (hyS m a)
  unfold hyK hyV
  dsimp only
  set w := ExecFloat.Binary.toNatBits (hyS m a)
  have hu : 0xfffffffffffffc00#64 - BitVec.ofNat 64 w = BitVec.ofNat 64 (2 ^ 65 - 1024 - w) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  obtain ⟨k, j, h, lam, i, hj, hnk, hm, ft, ftr, vt, vtr, h1, h2, hlam, hTj⟩ :=
    quickTH_spec hT hs w (n - 512) (by omega) (by omega) (by omega)
  obtain ⟨k', j', h', lam', i', hj', hnk', hm', ft', ftr', vt', vtr', h1', h2', hlam', hTj'⟩ :=
    quickTH_spec hT hs (2 ^ 65 - 1024 - w) (-n - 512) (by omega) (by omega) (by omega)
  rw [hu]
  refine ⟨?_, ?_, fun h => ?_⟩
  · obtain ⟨fq, hq⟩ := hyQp_spec m fr ftr hz hrz (by rw [vtr]; exact hlam)
    rw [vtr] at hq
    exact half_of ft fq vt h1 h2 hlam rfl hTj hz (by push_cast; ring) hnk (by omega) hq
  · obtain ⟨fq, hq⟩ := hyQm_spec m fr ftr' hz hrz (by rw [vtr']; exact hlam')
    rw [vtr'] at hq
    exact half_of ft' fq vt' h1' h2' hlam' rfl hTj' (by rw [abs_neg]; exact hz)
      (by push_cast; ring) hnk' (by omega) hq
  · have hn := n2 h
    exact ⟨grid_of vt hm h2 (by omega) (by omega), grid_of vt' hm' h2' (by omega) (by omega)⟩

end Mathri.Sinh
