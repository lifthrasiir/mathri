/-
`mathri_exp10f_in` without FMA: in round-to-nearest the kernel of `mathri_exp10f_cr` without FMA (`efKerIR`)
and the neighbour test (`Mathri.FastM.fastInFn`) on `-44.8125 < x < 38.5`; elsewhere, and in the other
modes, `Mathri.Exp10.F32.IN.Gen.fnNoFma`, which alone needs the axiom `Mathri.TMD.exp10f_cell`.
-/
module

public import Mathri.Exp10.F32.CR.NoFma
public import Mathri.Exp10.F32.IN.Gen
public import Mathri.Exp2.F32.IN.FastM
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.Real.Exp2
import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Exp10.F32.IN.NoFma

open Mathri.Exp10 Mathri.FastM

/-- The fast path: `-44.8125 < x < 38.5`, with the tiny branch below `2^-30`. -/
def range : InRange := ⟨0xc04a0000, 0x4226a000, 0x30800000⟩

private theorem range_ok : range.OK (-(101 / 32)) (1333 / 32) (1 / 2 ^ 30) :=
  ⟨by decide +kernel, by decide +kernel, by unfold range F32.wordAbs32; push_cast; norm_num,
    by unfold range; norm_num, by unfold range; norm_num⟩

/-- `mathri_exp10f_in` without FMA. -/
def fn : Mathri.IR.Fn1I := fastInFn range (Mathri.Exp.efKerIR CR.Gen.E) Gen.fnNoFma
  "exp10f_in_nofma_full" "exp10f_in_nofma_rest" "mathri_exp10f_in"

/-- The promise in every rounding mode from that of the slow path (`MathriTMD` gives it without the
axiom). -/
theorem spec_of (hG : ∀ m, Exp10Spec32In (Gen.fnNoFma.runM m)) (m : Mathri.IR.Mode) : Exp10Spec32In (fn.runM m) := by
  obtain ⟨h1, h2⟩ := fastInFn_spec range_ok (fun ux x => Mathri.Exp.efKerIR_evalM_cp .nearest CR.Gen.E ux x)
    (Y := fun x => (10 : ℝ) ^ F32.val x) (fun m x hx => (hG m).1 x hx) (fun x hx ht => by
      have hL : Real.log 10 ≤ 2303 / 1000 := by
        refine ln10_mem.2.trans ?_
        unfold ln10Hi; push_cast; norm_num
      have h := fastIn_tiny hx log10_pos (by
        rw [abs_mul, abs_of_pos log10_pos]
        refine (mul_lt_mul ht hL log10_pos (by push_cast; positivity)).trans ?_
        push_cast; norm_num)
      have e : (10 : ℝ) ^ F32.val x = Real.exp (F32.val x * Real.log 10) := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      rw [e]; exact h) (fun x hx hlo hhi => by
      push_cast at hlo hhi
      obtain ⟨a, b⟩ := abs_lt.1 hhi
      obtain ⟨h1, h2⟩ := log2_10_mem
      have l1 : -149 + 1 / 50 ≤ F32.val x * (Real.log 10 / Real.log 2) := by nlinarith only [a, h1, h2]
      have l2 : F32.val x * (Real.log 10 / Real.log 2) ≤ 128 - 1 / 20 := by nlinarith only [b, h1, h2]
      obtain ⟨fy, hy⟩ := e10CPKer_exp .nearest CR.Gen.ok.inst CR.Gen.ok.red CR.Gen.ok.poly hx
        (by linarith only [l1]) (by linarith only [l2])
      exact fastIn_ker fy (hy.trans (mul_le_mul_of_nonneg_right (by norm_num)
        (exp10_pos _).le)) (exp10_eq_two_rpow _) l1 l2)
    "exp10f_in_nofma_full" "exp10f_in_nofma_rest" "mathri_exp10f_in" m
  obtain ⟨-, hnan, hinf, hninf⟩ := hG m
  refine ⟨h1, fun x hx => ?_, ?_, ?_⟩
  · unfold fn
    rw [h2 x (fun h => by
      have := FloatLib.Floats.Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN
        (x := FloatLib.Floats.ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans h))]
    exact hnan x hx
  · unfold fn; rw [h2 _ (by decide)]; exact hinf
  · unfold fn; rw [h2 _ (by decide)]; exact hninf

/-- **`mathri_exp10f_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Exp10Spec32In (fn.runM m) := spec_of Gen.specNoFma m

/-- The enclosure. -/
def certified : CertifiedExp10fIn where
  fn := fn
  theorem_ := "Mathri.Exp10.F32.IN.NoFma.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_exp10f_in` in every rounding mode. -/
def any : AnyModeIn where
  F := exp10fIn
  onRun f := Exp10Spec32In f
  promise_iff f := by
    show Exp10Spec32In f.run ↔ Exp10Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Exp10.F32.IN.NoFma.certified"
  anyMode := spec
  theorem_ := "Mathri.Exp10.F32.IN.NoFma.spec"

end Mathri.Exp10.F32.IN.NoFma
