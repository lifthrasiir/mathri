/-
The binary32 `log` `p0` programs with the last rounding `Mathri.F32.rndBIR` (the conversion in
round-to-nearest, on the words in the other modes): the kernel of `log2f_p0` with FMA
(`lfqFnB`, `mathri_logf_p0`) or without (`lfnFnB`, its FMA-free variant), times `RN(log 2)`, inside
the shell `Mathri.Log2.l2ShellBIR`. `…_runM`: the program run in the mode `m` is the model;
`…_faithful`: both are faithful in every rounding mode, with no axiom. Any `log2` kernel within
`0.6·2^-26·|log2 x| + 16η` of `log2 x`, times `RN(log 2)` rounded in `m`, is within
`2^-26·|log x| + 16η` of `log x` (`lfKerB_spec`), and the shell is faithful around it
(`Mathri.Log2.l2ShellR_faithful`).
-/
module

public import Mathri.Log.F32.Spec
public import Mathri.Log2.F32.P0.Shell
public import Mathri.Log2.F32.P0.NoFma.Poly
import Mathri.Log2.F32.AnyMode.Poly
import Mathri.Log2.F32.Spec

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Sin Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- A `log2` kernel `K2` times `RN(log 2)`, in the mode `m`. -/
def lfKerB (m : Mode) (K2 : Binary32 → Binary64) (x : Binary32) : Binary64 :=
  mul64M m (K2 x) (f64w wLn2)

/-- The product by `RN(log 2)` in any mode, for a kernel within `e·|ℓ2| + 16E` of `ℓ2`,
`e ≤ 2^-20`: `y`, within `2u·|y2·L| + 2E` of `y2·L`, is within `(e + 7/2·u)·|ℓ2·Λ| + 16E` of
`ℓ2·Λ` (as the private `Mathri.Log.lf_errM`). -/
private theorem lf_errB {y2 ℓ2 L Λ y e E : ℝ} (hΛ1 : 6931 / 10000 < Λ) (hΛ2 : Λ < 6932 / 10000)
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
/-- **A `log2` kernel times `RN(log 2)` in any mode** against `log x`: within
`2^-26·|log x| + 16η`, for a kernel within `0.6·2^-26·|log2 x| + 16η` of `log2 x`. -/
private theorem lfKerB_spec (m : Mode) {K2 : Binary32 → Binary64}
    (hK : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → Fin64 (K2 x) ∧
      |val (K2 x) - Real.logb 2 (F32.val x)| ≤ 6 / 10 / 2 ^ 26 * |Real.logb 2 (F32.val x)| + 16 * η)
    {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    Fin64 (lfKerB m K2 x) ∧
      |val (lfKerB m K2 x) - Real.log (F32.val x)| ≤
        1 / 2 ^ 26 * |Real.log (F32.val x)| + 16 * η := by
  obtain ⟨hf, hb⟩ := hK x hx hpos
  obtain ⟨fL, hL⟩ := ln2w_spec
  set ℓ2 := Real.logb 2 (F32.val x) with hℓd
  set y2 := val (K2 x) with hy2d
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
  have hym' : |val (lfKerB m K2 x) - y2 * L| ≤ 1 / 2 ^ 52 * |y2 * L| + 2 * η := by
    have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
    rw [← h2u]; exact hym
  have hE := lf_errB Mathri.Real.log2_gt Mathri.Real.log2_lt hL (by norm_num) (by norm_num) hη0
    hb hym'
  rw [← Mathri.Real.log_eq_logb2] at hE
  refine ⟨hfm, hE.trans ?_⟩
  have hc : (6 / 10 / 2 ^ 26 + 7 / 2 * (1 / 2 ^ 53) : ℝ) ≤ 1 / 2 ^ 26 := by norm_num
  exact add_le_add_left (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) _

/-- The shell is faithful around `lfKerB m K2`, for a kernel as in `lfKerB_spec`. -/
private theorem lfB_faithful (m : Mode) {K2 : Binary32 → Binary64}
    (hK : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → Fin64 (K2 x) ∧
      |val (K2 x) - Real.logb 2 (F32.val x)| ≤ 6 / 10 / 2 ^ 26 * |Real.logb 2 (F32.val x)| + 16 * η) :
    LogSpec32 (l2ShellR (F32.rndBF m) (lfKerB m K2)) 0 :=
  ⟨fun _ hx hpos => l2ShellR_faithful (l2_rndBF_ok m) (e := 1 / 2 ^ 26) le_rfl log_ok
    (fun _ hx hpos => lfKerB_spec m hK hx hpos) hx hpos, l2ShellR_ends _ _⟩

/-- The program with FMA: `mathri_logf_p0`. -/
def lfqFnB (W : L2Words) (q1 q2 q3 : Nat) (name : String) : Fn1 :=
  ⟨name, l2ShellBIR (.mul64 (l2KerIRG W (l2qTailIR q1 q2 q3)) (.f64 wLn2))⟩

/-- The FMA-free program with the same last rounding: `mathri_logf_p0` without FMA. -/
def lfnFnB (W : L2Words) (q1 q2 q3 : Nat) (name : String) : Fn1 :=
  ⟨name, l2ShellBIR (.mul64 (l2KerIRG W (l2nTailIR q1 q2 q3)) (.f64 wLn2))⟩

/-- **The program with FMA in the mode `m` is the model.** -/
private theorem lfqFnB_runM (m : Mode) (W : L2Words) (q1 q2 q3 : Nat) (name : String) (x : Binary32) :
    (lfqFnB W q1 q2 q3 name).runM m x =
      l2ShellR (F32.rndBF m) (lfKerB m (l2KerGM m W (l2qTailM m q1 q2 q3))) x := by
  refine l2ShellBIR_evalM m (fun ux x => ?_) x
  simp only [Exp.evalM, l2qKerIR_evalM, lfKerB]

/-- **The FMA-free program in the mode `m` is the model.** -/
private theorem lfnFnB_runM (m : Mode) (W : L2Words) (q1 q2 q3 : Nat) (name : String) (x : Binary32) :
    (lfnFnB W q1 q2 q3 name).runM m x =
      l2ShellR (F32.rndBF m) (lfKerB m (l2KerGM m W (l2nTailM m q1 q2 q3))) x := by
  refine l2ShellBIR_evalM m (fun ux x => ?_) x
  simp only [Exp.evalM, l2nKerIR_evalM, lfKerB]

/-- **`mathri_logf_p0` is faithful in every rounding mode**, with no axiom. -/
theorem lfqFnB_faithful {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) (name : String) (m : Mode) :
    LogSpec32 ((lfqFnB W q1 q2 q3 name).runM m) 0 := by
  rw [show (lfqFnB W q1 q2 q3 name).runM m = _ from funext (lfqFnB_runM m W q1 q2 q3 name)]
  exact lfB_faithful m (fun x hx hpos => l2qKerM_spec m htab hI hx hpos)

/-- **Its FMA-free variant is faithful in every rounding mode**, with no axiom. -/
theorem lfnFnB_faithful {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) (name : String) (m : Mode) :
    LogSpec32 ((lfnFnB W q1 q2 q3 name).runM m) 0 := by
  rw [show (lfnFnB W q1 q2 q3 name).runM m = _ from funext (lfnFnB_runM m W q1 q2 q3 name)]
  exact lfB_faithful m (fun x hx hpos => l2nKerM_spec m htab hI hx hpos)

/-- A program faithful in every mode is in round-to-nearest, for `Mathri.Log.CertifiedLogf`. -/
theorem logSpec32_rn {f : Fn1} (h : LogSpec32 (f.runM .nearest) 0) : LogSpec32 f.run 0 := by
  rwa [show f.runM .nearest = f.run from funext (Fn1.runM_nearest _)] at h

end Mathri.Log
