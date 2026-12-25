/-
`mathri_exp2f_in` with FMA: in round-to-nearest the table kernel of `mathri_exp2f_cr`
(`Mathri.Exp2.Tab.kF`) and the neighbour test (`Mathri.FastM.fastInFn`) on `-148.9375 < x < 127.9375`;
elsewhere, and in the other modes,
`Mathri.Exp2.F32.IN.Gen`, which alone needs the axiom `Mathri.TMD.exp2f_cell`.
-/
module

public import Mathri.Exp2.F32.CR.TabSpec
public import Mathri.Exp2.F32.IN.Gen
public import Mathri.Exp2.F32.IN.FastM
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.Real.Log2
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.F32.IN.GenTab

open Mathri.Exp2 Mathri.FastM

/-- The fast path: `-148.9375 < x < 127.9375`, with the tiny branch below `2^-30`. -/
def range : InRange := ⟨0xc1280000, 0x430a7000, 0x30800000⟩

private theorem range_ok : range.OK (-(21 / 2)) (2215 / 16) (1 / 2 ^ 30) :=
  ⟨by decide +kernel, by decide +kernel, by unfold range F32.wordAbs32; push_cast; norm_num,
    by unfold range; norm_num, by unfold range; norm_num⟩

/-- `mathri_exp2f_in` with FMA. -/
def fn : Mathri.IR.Fn1I := fastInFn true range Mathri.Exp2.Tab.kIR Gen.fn
  "exp2f_in_full" "exp2f_in_rest" "mathri_exp2f_in"

/-- The promise in every rounding mode from that of the slow path (`MathriTMD` gives it without the
axiom). -/
theorem spec_of (hG : ∀ m, Exp2Spec32In (Gen.fn.runM m)) (m : Mathri.IR.Mode) : Exp2Spec32In (fn.runM m) := by
  obtain ⟨h1, h2⟩ := fastInFn_spec true range_ok (fun ux x => Mathri.Exp2.Tab.kIR_evalM .nearest ux x)
    (Y := fun x => (2 : ℝ) ^ F32.val x) (fun m x hx => (hG m).1 x hx) (fun x hx ht => by
      have hL := Real.log_two_lt_d9
      have h := fastIn_tiny hx Mathri.Real.log2_pos (by
        rw [abs_mul, abs_of_pos Mathri.Real.log2_pos]
        refine (mul_lt_mul ht hL.le Mathri.Real.log2_pos (by push_cast; positivity)).trans ?_
        push_cast; norm_num)
      rwa [← Mathri.Real.two_rpow_eq] at h) (fun x hx hlo hhi => by
      push_cast at hlo hhi
      obtain ⟨a, b⟩ := abs_lt.1 hhi
      obtain ⟨fy, hy⟩ := Mathri.Exp2.Tab.kF_near hx
        (abs_lt.2 ⟨by linarith only [a], by linarith only [b]⟩)
      exact fastIn_ker fy (hy.trans (mul_le_mul_of_nonneg_right (by norm_num)
        (Mathri.Real.two_rpow_pos _).le)) rfl (by linarith only [a]) (by linarith only [b]))
    "exp2f_in_full" "exp2f_in_rest" "mathri_exp2f_in" m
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

/-- **`mathri_exp2f_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Exp2Spec32In (fn.runM m) := spec_of Gen.spec m

/-- The enclosure. -/
def certified : CertifiedExp2fIn where
  fn := fn
  theorem_ := "Mathri.Exp2.F32.IN.GenTab.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_exp2f_in` in every rounding mode. -/
def any : AnyModeIn where
  F := exp2fIn
  onRun f := Exp2Spec32In f
  promise_iff f := by
    show Exp2Spec32In f.run ↔ Exp2Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Exp2.F32.IN.GenTab.certified"
  anyMode := spec
  theorem_ := "Mathri.Exp2.F32.IN.GenTab.spec"

end Mathri.Exp2.F32.IN.GenTab
