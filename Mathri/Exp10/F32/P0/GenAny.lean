/-
`mathri_exp10f_p0_scalar` and `mathri_exp10f_p0_dir` with FMA: the table kernel of `mathri_exp10f_cr`
(`Mathri.Exp10.Tab`, docs/exptab.md) in the caller's rounding mode, in front of the FMA-free programs that hold
the family's ends (`Mathri.Exp10.F32.P0.GenDirScalar`, `GenDir`), printed in place. On the kernel's range the
result is `10^x` correctly rounded in the mode, under the axiom `Mathri.TMD.exp10f_cell`, so within one ulp.

The first is the scalar `p0`, in every mode; the second is what the other programs run outside
round-to-nearest (`Mathri.Registry.altModes32`).
-/
module

public import Mathri.Exp10.F32.P0.AnySpec
public import Mathri.Exp10.F32.P0.GenDir
public import Mathri.Exp10.F32.P0.GenDirScalar
public import Mathri.Exp10.F32.CR.GenTab
public import Mathri.Exp2.F32.AnyMode.TabAny
import Mathri.Exp2.F32.AnyMode.CREnds
import Mathri.Real.Exp2
import Mathri.Exp10.F32.Ends

@[expose] public section

namespace Mathri.Exp10.F32.P0.GenAny

open Mathri.IR Mathri.FastM Mathri.Exp10

private theorem range_ok : Tab.range.ok := by unfold Range.ok Tab.range; norm_num

/-- The kernel in front of a program `slow` that keeps the promise of `p0` in the mode `m`. -/
theorem fn_spec (m : Mode) {slow : Fn1} (hs : Exp10Spec32 (slow.runM m) 0) (sname name : String) :
    Exp10Spec32 ((tabAnyFn Tab.range Tab.kIR slow sname name).runM m) 0 := by
  refine exp10Spec32_of_cases hs fun x => ?_
  refine (tabAnyFn_cases m range_ok (fun ux x => Tab.kIR_evalM m ux x) slow sname name x).imp id ?_
  rintro ⟨hx, hr, hlo, hhi, e⟩
  have h := Tab.fast_spec m CR.GenTab.hardOK Mathri.TMD.exp10f_cell hx hr hlo hhi
  have hb : |F32.val x| < 379 / 10 := hhi.trans_le (by unfold Tab.range F32.wordAbs32; norm_num)
  have hM : (10 : ℝ) ^ F32.val x ≤ F32.maxR := by
    refine exp10_le_maxR hx ?_
    rw [wHiT_spec.2]
    have := (abs_lt.1 hb).2
    norm_num; linarith only [this]
  rw [e, zpow_zero, one_mul]
  exact ⟨hx, hb.trans (by norm_num), Mathri.Exp2.isRound_err_ulp h (exp10_pos _).le hM⟩

/-- The scalar `p0`. -/
def certified : CertifiedExp10f where
  fn := tabAnyFn Tab.range Tab.kIR GenDirScalar.dirFn "exp10f_rest_scalar" "mathri_exp10f_p0_scalar"
  p := 0
  theorem_ := "Mathri.Exp10.F32.P0.GenAny.certified"
  sound := exp10Spec32_rn (fn_spec .nearest (GenDirScalar.spec .nearest) _ _)

theorem any (m : Mode) : Exp10Spec32 (certified.fn.runM m) 0 := fn_spec m (GenDirScalar.spec m) _ _

/-- What the SPMD programs run outside round-to-nearest. -/
def dir : CertifiedExp10f where
  fn := tabAnyFn Tab.range Tab.kIR GenDir.noFma.fn "exp10f_rest" "mathri_exp10f_p0_dir"
  p := 0
  theorem_ := "Mathri.Exp10.F32.P0.GenAny.dir"
  sound := exp10Spec32_rn (fn_spec .nearest (GenDir.noFma_any .nearest) _ _)

theorem dir_any (m : Mode) : Exp10Spec32 (dir.fn.runM m) 0 := fn_spec m (GenDir.noFma_any m) _ _

end Mathri.Exp10.F32.P0.GenAny
