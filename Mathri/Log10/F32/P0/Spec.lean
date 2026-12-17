/-
The binary32 `log10` `p0` programs, with the last rounding `Mathri.F32.rndBIR` (the conversion in
round-to-nearest, on the words in the other modes): the kernel of `log2f_p0` with FMA (`lgqFnB`,
`mathri_log10f_p0`) or without (`lgnFnB`, its FMA-free program), times `LG2 = RN(log10 2)`, inside
the shell `Mathri.Log2.l2ShellBIR`, as `logf_p0` (`Mathri.Log.F32.P0.Spec`) with `log 2`.

`…_runM`: the program run in the mode `m` is the model; `…_faithful`: both are faithful in every
rounding mode, with no axiom. A `log2` kernel within `0.6·2^-26·|log2 x| + 16η` of `log2 x`, times
`LG2` rounded in `m`, is within `2^-26·|log10 x| + 16η` of `log10 x` (`lgKerB_spec`), and the shell
is faithful around it (`Mathri.Log2.l2ShellR_faithful`). `x = 1` gives `+0` by a test of the word.
-/
module

public import Mathri.Log10.Spec
public import Mathri.Log10.Err
public import Mathri.Log2.F32.P0.Shell
public import Mathri.Log2.F32.P0.NoFma.Poly
import Mathri.Log2.F32.AnyMode.Poly
import Mathri.Log2.F32.Spec
import Mathri.Log10.F32.Spec

@[expose] public section

namespace Mathri.Log10

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- A `log2` kernel `K2` times `RN(log10 2)`, in the mode `m`. -/
def lgKerB (m : Mode) (K2 : Binary32 → Binary64) (x : Binary32) : Binary64 :=
  mul64M m (K2 x) (f64w wLg2)

set_option maxRecDepth 8000 in
/-- **A `log2` kernel times `RN(log10 2)` in any mode** against `log10 x`: within
`2^-26·|log10 x| + 16η`, for a kernel within `0.6·2^-26·|log2 x| + 16η`. -/
private theorem lgKerB_spec (m : Mode) {K2 : Binary32 → Binary64}
    (hK : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → Fin64 (K2 x) ∧
      |val (K2 x) - Real.logb 2 (F32.val x)| ≤ 6 / 10 / 2 ^ 26 * |Real.logb 2 (F32.val x)| + 16 * η)
    {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    Fin64 (lgKerB m K2 x) ∧
      |val (lgKerB m K2 x) - Real.logb 10 (F32.val x)| ≤
        1 / 2 ^ 26 * |Real.logb 10 (F32.val x)| + 16 * η := by
  obtain ⟨hf, hb⟩ := hK x hx hpos
  obtain ⟨fL, hL⟩ := lg2w_spec
  set ℓ2 := Real.logb 2 (F32.val x) with hℓd
  set y2 := val (K2 x) with hy2d
  set L := val (f64w wLg2) with hLd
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
    have := abs_sub_abs_le_abs_sub L (Real.logb 10 2)
    rw [abs_of_pos lg2_pos] at this
    linarith only [this, hL, lg2_lt]
  obtain ⟨hfm, hym, -⟩ := rm_mul m hf fL hy2 hL1 (by norm_num)
  have hym' : |val (lgKerB m K2 x) - y2 * L| ≤ 1 / 2 ^ 52 * |y2 * L| + 2 * η := by
    have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
    rw [← h2u]; exact hym
  have hE := lg_errB lg2_gt lg2_lt hL (by norm_num) (by norm_num) hη0 hb hym'
  rw [← logb10_eq] at hE
  refine ⟨hfm, hE.trans ?_⟩
  have hc : (6 / 10 / 2 ^ 26 + 3 * (1 / 2 ^ 53) : ℝ) ≤ 1 / 2 ^ 26 := by norm_num
  exact add_le_add_left (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) _

/-- The shell is faithful around `lgKerB m K2`, for a kernel as in `lgKerB_spec`. -/
private theorem lgB_faithful (m : Mode) {K2 : Binary32 → Binary64}
    (hK : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → Fin64 (K2 x) ∧
      |val (K2 x) - Real.logb 2 (F32.val x)| ≤ 6 / 10 / 2 ^ 26 * |Real.logb 2 (F32.val x)| + 16 * η) :
    Log10Spec32 (l2ShellR (F32.rndBF m) (lgKerB m K2)) 0 :=
  ⟨fun _ hx hpos => l2ShellR_faithful (l2_rndBF_ok m) (e := 1 / 2 ^ 26) le_rfl log10_ok
    (fun _ hx hpos => lgKerB_spec m hK hx hpos) hx hpos, l2ShellR_ends _ _⟩

/-- The program with FMA: `mathri_log10f_p0`. -/
def lgqFnB (W : L2Words) (q1 q2 q3 : Nat) (name : String) : Fn1 :=
  ⟨name, l2ShellBIR (.mul64 (l2KerIRG W (l2qTailIR q1 q2 q3)) (.f64 wLg2))⟩

/-- The FMA-free program with the same last rounding. -/
def lgnFnB (W : L2Words) (q1 q2 q3 : Nat) (name : String) : Fn1 :=
  ⟨name, l2ShellBIR (.mul64 (l2KerIRG W (l2nTailIR q1 q2 q3)) (.f64 wLg2))⟩

/-- **The program with FMA in the mode `m` is the model.** -/
private theorem lgqFnB_runM (m : Mode) (W : L2Words) (q1 q2 q3 : Nat) (name : String) (x : Binary32) :
    (lgqFnB W q1 q2 q3 name).runM m x =
      l2ShellR (F32.rndBF m) (lgKerB m (l2KerGM m W (l2qTailM m q1 q2 q3))) x := by
  refine l2ShellBIR_evalM m (fun ux x => ?_) x
  simp only [Exp.evalM, l2qKerIR_evalM, lgKerB]

/-- **The FMA-free program in the mode `m` is the model.** -/
private theorem lgnFnB_runM (m : Mode) (W : L2Words) (q1 q2 q3 : Nat) (name : String) (x : Binary32) :
    (lgnFnB W q1 q2 q3 name).runM m x =
      l2ShellR (F32.rndBF m) (lgKerB m (l2KerGM m W (l2nTailM m q1 q2 q3))) x := by
  refine l2ShellBIR_evalM m (fun ux x => ?_) x
  simp only [Exp.evalM, l2nKerIR_evalM, lgKerB]

/-- **`mathri_log10f_p0` is faithful in every rounding mode**, with no axiom. -/
theorem lgqFnB_faithful {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) (name : String) (m : Mode) :
    Log10Spec32 ((lgqFnB W q1 q2 q3 name).runM m) 0 := by
  rw [show (lgqFnB W q1 q2 q3 name).runM m = _ from funext (lgqFnB_runM m W q1 q2 q3 name)]
  exact lgB_faithful m (fun x hx hpos => l2qKerM_spec m htab hI hx hpos)

/-- **The FMA-free program is faithful in every rounding mode**, with no axiom. -/
theorem lgnFnB_faithful {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) (name : String) (m : Mode) :
    Log10Spec32 ((lgnFnB W q1 q2 q3 name).runM m) 0 := by
  rw [show (lgnFnB W q1 q2 q3 name).runM m = _ from funext (lgnFnB_runM m W q1 q2 q3 name)]
  exact lgB_faithful m (fun x hx hpos => l2nKerM_spec m htab hI hx hpos)

/-- A program faithful in every mode is in round-to-nearest, for `Mathri.Log10.CertifiedLog10f`. -/
theorem log10Spec32_rn {f : Fn1} (h : Log10Spec32 (f.runM .nearest) 0) : Log10Spec32 f.run 0 := by
  rwa [show f.runM .nearest = f.run from funext (Fn1.runM_nearest _)] at h

end Mathri.Log10
