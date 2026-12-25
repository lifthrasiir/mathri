/-
`mathri_exp10f_in` with FMA: in round-to-nearest the table kernel of `mathri_exp10f_cr`
(`Mathri.Exp10.Tab.kF`) and the neighbour test (`Mathri.FastM.fastInFn`) on `2^-24 ≤ |x| < 37.25`; elsewhere, and in
the other modes, `Mathri.Exp10.F32.IN.Gen`, which alone needs the axiom `Mathri.TMD.exp10f_cell`.
-/
module

public import Mathri.Exp10.F32.CR.TabSpec
public import Mathri.Exp10.F32.IN.Gen
public import Mathri.Exp2.F32.IN.FastM
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.Real.Exp2
import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Exp10.F32.IN.GenTab

open Mathri.Exp10 Mathri.FastM

/-- The fast path: `2^-24 ≤ |x| < 37.25`. -/
def range : Range := ⟨0x33800000, 0x42150000, 0⟩

/-- `mathri_exp10f_in` with FMA. -/
def fn : Mathri.IR.Fn1I := fastInFn range Mathri.Exp10.Tab.kIR Gen.fn "exp10f_in_full" "mathri_exp10f_in"

/-- The promise in every rounding mode from that of the slow path (`MathriTMD` gives it without the
axiom). -/
theorem spec_of (hG : ∀ m, Exp10Spec32In (Gen.fn.runM m)) (m : Mathri.IR.Mode) : Exp10Spec32In (fn.runM m) := by
  have hR : range.ok := by unfold Range.ok range; norm_num
  obtain ⟨h1, h2⟩ := fastInFn_spec hR (fun ux x => Mathri.Exp10.Tab.kIR_evalM .nearest ux x)
    (Y := fun x => (10 : ℝ) ^ F32.val x) (fun m x hx => (hG m).1 x hx) (fun x hx hlo hhi => by
      rw [show F32.wordAbs32 range.lo = 1 / 2 ^ 24 by unfold range F32.wordAbs32; norm_num] at hlo
      rw [show F32.wordAbs32 range.hi = 149 / 4 by unfold range F32.wordAbs32; norm_num] at hhi
      obtain ⟨fy, hy⟩ := Mathri.Exp10.Tab.kF_spec .nearest hx (hhi.trans (by norm_num))
      obtain ⟨a, b⟩ := abs_lt.1 hhi
      obtain ⟨h1, h2⟩ := log2_10_mem
      refine fastIn_ker fy (hy.trans (mul_le_mul_of_nonneg_right (by norm_num)
        (exp10_pos _).le)) ?_ ?_
      · rw [exp10_eq_two_rpow]; exact low125 (by nlinarith only [a, h1, h2])
      · rw [exp10_eq_two_rpow, ← Mathri.Real.two_rpow_int]
        exact Mathri.Real.two_rpow_le (by push_cast; nlinarith only [b, h1, h2])) "exp10f_in_full" "mathri_exp10f_in" m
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
theorem spec (m : Mathri.IR.Mode) : Exp10Spec32In (fn.runM m) := spec_of Gen.spec m

/-- The enclosure. -/
def certified : CertifiedExp10fIn where
  fn := fn
  theorem_ := "Mathri.Exp10.F32.IN.GenTab.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_exp10f_in` in every rounding mode. -/
def any : AnyModeIn where
  F := exp10fIn
  onRun f := Exp10Spec32In f
  promise_iff f := by
    show Exp10Spec32In f.run ↔ Exp10Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Exp10.F32.IN.GenTab.certified"
  anyMode := spec
  theorem_ := "Mathri.Exp10.F32.IN.GenTab.spec"

end Mathri.Exp10.F32.IN.GenTab
