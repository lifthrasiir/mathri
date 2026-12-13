/-
`mathri_logf_p0` (`lfqFnW`) is faithful in every rounding mode (`lfqFnW_faithful`), with no axiom:
the kernel of `log2f_p0` in mode `m` is within `0.6·2^-26·|log2 x| + 16η` of `log2 x`
(`Mathri.Log2.l2qKerM_spec`), the product by `RN(log 2)`, rounded in `m`, within
`(0.6·2^-26 + 3.5·u)·|log x| + 16η` of `log x` (`lf_errM`), and the last rounding, on the words, is
at least as close as rounding to nearest (`Mathri.Log2.l2ShellW_faithful`).
-/
module

public import Mathri.Log.F32.AnyMode.Fn
public import Mathri.Log.F32.Spec
public import Mathri.Log2.F32.AnyMode.Spec

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Sin Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- **The product by `RN(log 2)` in any mode**, for a kernel within `e·|ℓ2| + 16E` of `ℓ2`,
`e ≤ 2^-20`: `y`, within `2u·|y2·L| + 2E` of `y2·L`, is within `(e + 7/2·u)·|ℓ2·Λ| + 16E` of
`ℓ2·Λ`. -/
private theorem lf_errM {y2 ℓ2 L Λ y e E : ℝ} (hΛ1 : 6931 / 10000 < Λ) (hΛ2 : Λ < 6932 / 10000)
    (hL : |L - Λ| ≤ 1 / 2 ^ 54) (he0 : 0 ≤ e) (he : e ≤ 1 / 2 ^ 20) (hE : 0 ≤ E)
    (hb : |y2 - ℓ2| ≤ e * |ℓ2| + 16 * E)
    (hy : |y - y2 * L| ≤ 1 / 2 ^ 52 * |y2 * L| + 2 * E) :
    |y - ℓ2 * Λ| ≤ (e + 7 / 2 * (1 / 2 ^ 53)) * |ℓ2 * Λ| + 16 * E := by
  set a := |ℓ2| with had
  have ha : 0 ≤ a := abs_nonneg _
  obtain ⟨l1, l2⟩ := abs_le.1 hL
  have hL0 : 0 < L := by linarith only [l1, hΛ1]
  have hL7 : L ≤ 7 / 10 := by linarith only [l2, hΛ2]
  have hΛ0 : 0 < Λ := by linarith only [hΛ1]
  have hy2 : |y2| ≤ a + (e * a + 16 * E) := by
    have := abs_sub_abs_le_abs_sub y2 ℓ2; linarith only [this, hb]
  have hℓΛ : |ℓ2 * Λ| = a * Λ := by rw [abs_mul, abs_of_pos hΛ0]
  rw [hℓΛ]
  have e1 : y - ℓ2 * Λ = (y - y2 * L) + (y2 - ℓ2) * L + ℓ2 * (L - Λ) := by ring
  rw [e1]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hL0, ← had]
  rw [abs_mul, abs_of_pos hL0] at hy
  have hea : e * a ≤ 1 / 2 ^ 20 * a := mul_le_mul_of_nonneg_right he ha
  have hy2L : |y2| * L ≤ (a + (e * a + 16 * E)) * L := mul_le_mul_of_nonneg_right hy2 hL0.le
  have hX : (a + (e * a + 16 * E)) * L ≤
      (a + e * a) * Λ + (a + e * a) * (1 / 2 ^ 54) + 16 * E * (7 / 10) := by
    have h1 : (a + e * a) * L ≤ (a + e * a) * (Λ + 1 / 2 ^ 54) :=
      mul_le_mul_of_nonneg_left (by linarith only [l2]) (by positivity)
    have h2 : 16 * E * L ≤ 16 * E * (7 / 10) := mul_le_mul_of_nonneg_left hL7 (by positivity)
    nlinarith only [h1, h2]
  have t2 : |y2 - ℓ2| * L ≤ (e * a + 16 * E) * L := mul_le_mul_of_nonneg_right hb hL0.le
  have t2' : (e * a + 16 * E) * L ≤ e * a * Λ + e * a * (1 / 2 ^ 54) + 16 * E * (7 / 10) := by
    have h1 : e * a * L ≤ e * a * (Λ + 1 / 2 ^ 54) :=
      mul_le_mul_of_nonneg_left (by linarith only [l2]) (by positivity)
    have h2 : 16 * E * L ≤ 16 * E * (7 / 10) := mul_le_mul_of_nonneg_left hL7 (by positivity)
    nlinarith only [h1, h2]
  have t3 : a * |L - Λ| ≤ a * (1 / 2 ^ 54) := mul_le_mul_of_nonneg_left hL ha
  have haΛ : 6931 / 10000 * a ≤ a * Λ := by nlinarith only [hΛ1, ha]
  have heaΛ : e * a * Λ ≤ 1 / 2 ^ 20 * (a * Λ) := by
    have := mul_le_mul_of_nonneg_right hea hΛ0.le; linarith only [this]
  have e2 : (e + 7 / 2 * (1 / 2 ^ 53)) * (a * Λ) = e * a * Λ + 7 / 2 * (1 / 2 ^ 53) * (a * Λ) := by
    ring
  rw [e2]
  have hea0 : 0 ≤ e * a := mul_nonneg he0 ha
  nlinarith only [hy, hy2L, hX, t2, t2', t3, haΛ, heaΛ, hea, hea0, ha, hE]

set_option maxRecDepth 8000 in
/-- **The kernel of `logf_p0` in any mode** against `log x`: within `2^-26·|log x| + 16η`. -/
private theorem lfqKerM_spec (m : Mode) {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true)
    {q1 q2 q3 : Nat} {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) {x : Binary32}
    (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    Fin64 (lfqKerM m W q1 q2 q3 x) ∧
      |val (lfqKerM m W q1 q2 q3 x) - Real.log (F32.val x)| ≤
        1 / 2 ^ 26 * |Real.log (F32.val x)| + 16 * η := by
  obtain ⟨hf, hb⟩ := l2qKerM_spec m htab hI hx hpos
  obtain ⟨fL, hL⟩ := ln2w_spec
  set ℓ2 := Real.logb 2 (F32.val x) with hℓd
  set y2 := val (l2KerGM m W (l2qTailM m q1 q2 q3) x) with hy2d
  set L := val (f64w wLn2) with hLd
  have hℓ150 : |ℓ2| ≤ 150 := abs_logb2_le hx hpos
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 1024 := η_le.trans (by norm_num)
  have hy2 : |y2| ≤ 152 := by
    have := abs_sub_abs_le_abs_sub y2 ℓ2
    have : 6 / 10 / 2 ^ 26 * |ℓ2| ≤ 1 / 2 ^ 26 * 150 :=
      mul_le_mul (by norm_num) hℓ150 (abs_nonneg _) (by norm_num)
    generalize η = E at hb hη1
    linarith
  have hL1 : |L| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub L (Real.log 2)
    rw [abs_of_pos Mathri.Real.log2_pos] at this
    linarith only [this, hL, Mathri.Real.log2_lt]
  obtain ⟨hfm, hym, -⟩ := rm_mul m hf fL hy2 hL1 (by norm_num)
  have hym' : |val (lfqKerM m W q1 q2 q3 x) - y2 * L| ≤ 1 / 2 ^ 52 * |y2 * L| + 2 * η := by
    have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
    rw [← h2u]; exact hym
  have hE := lf_errM Mathri.Real.log2_gt Mathri.Real.log2_lt hL (by norm_num) (by norm_num) hη0
    hb hym'
  rw [← Mathri.Real.log_eq_logb2] at hE
  refine ⟨hfm, hE.trans ?_⟩
  have hc : (6 / 10 / 2 ^ 26 + 7 / 2 * (1 / 2 ^ 53) : ℝ) ≤ 1 / 2 ^ 26 := by norm_num
  exact add_le_add_left (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) _

/-- **`mathri_logf_p0` is faithful in every rounding mode**, with no axiom. -/
theorem lfqFnW_faithful {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) (name : String) (m : Mode) :
    LogSpec32 ((lfqFnW W q1 q2 q3 name).runM m) 0 := by
  have hrun : (lfqFnW W q1 q2 q3 name).runM m = l2ShellW (lfqKerM m W q1 q2 q3) :=
    funext (lfqFnW_runM m W q1 q2 q3 name)
  rw [hrun]
  exact ⟨fun x hx hpos => l2ShellW_faithful (e := 1 / 2 ^ 26) le_rfl log_ok
    (fun x hx hpos => lfqKerM_spec m htab hI hx hpos) hx hpos, l2ShellW_ends _⟩

/-- The same in round-to-nearest, for `Mathri.Log.CertifiedLogf`. -/
theorem lfqFnW_faithful_rn {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) (name : String) :
    LogSpec32 (lfqFnW W q1 q2 q3 name).run 0 := by
  have h := lfqFnW_faithful htab hI name .nearest
  rwa [show (lfqFnW W q1 q2 q3 name).runM .nearest = (lfqFnW W q1 q2 q3 name).run from
    funext (Fn1.runM_nearest _)] at h

end Mathri.Log
