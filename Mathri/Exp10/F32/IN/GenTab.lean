/-
`mathri_exp10f_in` with FMA: in round-to-nearest the table kernel of `mathri_exp10f_cr`
(`Mathri.Exp10.Tab.kNF`) and the neighbour test (`Mathri.FastM.fastInFn`) on `-44.8125 < x < 38.5`;
elsewhere the ends of a tiny and a
huge `x` by selects (`Mathri.Exp2.expOuter32_or`) in front of `Mathri.Exp10.F32.IN.Gen`, which alone needs the
axiom `Mathri.TMD.exp10f_cell`. The other modes run `Gen`, which has those ends behind its own range.
-/
module

public import Mathri.Exp10.F32.IN.Gen
public import Mathri.Exp10.F32.NearTab
public import Mathri.Exp2.F32.IN.FastM
public import Mathri.Exp10.F32.IN.Outer
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.Real.Exp2
import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Exp10.F32.IN.GenTab

open Mathri.Exp10 Mathri.FastM

/-- The fast path: `-44.8125 < x < 38.5` and `|x|` at least `2^-30`. -/
def range : InRange := ⟨0x30800000, 0x421a0000, 0x42334000⟩

private theorem range_ok : range.OK (1 / 2 ^ 30) (77 / 2) (717 / 16) :=
  ⟨by unfold range F32.wordAbs32; push_cast; norm_num, by unfold range F32.wordAbs32; push_cast; norm_num,
    by unfold range F32.wordAbs32; push_cast; norm_num, by decide, by decide, by decide⟩

/-- What runs outside the range: the ends of a tiny and a huge `x` in front of the slow path. -/
def rest : Mathri.IR.Fn1I := exp10OuterFn false Gen.fn "exp10f_in_rest" "mathri_exp10f_in"

/-- `mathri_exp10f_in` with FMA. -/
def fn : Mathri.IR.Fn1I := fastInFn true range Mathri.Exp10.Tab.kNIR Gen.fn rest Gen.fn
  "exp10f_in_full" "exp10f_in_outer" "mathri_exp10f_in"

/-- The promise in every rounding mode from that of the slow path (`MathriTMD` gives it without the
axiom). -/
theorem spec_of (hG : ∀ m, Exp10Spec32In (Gen.fn.runM m)) (m : Mathri.IR.Mode) : Exp10Spec32In (fn.runM m) := by
  obtain ⟨h1, h2⟩ := fastInFn_spec true (rest := rest) (dir := Gen.fn) range_ok (fun ux x => Mathri.Exp10.Tab.kNIR_evalM ux x)
    (Y := fun x => (10 : ℝ) ^ F32.val x) (fun x hx => ((Mathri.IR.Fn1I.runM_nearest Gen.fn) ▸ (hG .nearest).1) x hx)
    (fun x hx => ((Mathri.IR.Fn1I.runM_nearest rest) ▸ (exp10OuterFn_spec false (hG .nearest) _ _).1) x hx)
    (fun m x hx => (hG m).1 x hx) (fun x hx hlo hhi => by
      push_cast at hlo hhi
      obtain ⟨a, b⟩ := hhi
      obtain ⟨h1, h2⟩ := log2_10_mem
      have l1 : -149 + 1 / 50 ≤ F32.val x * (Real.log 10 / Real.log 2) := by nlinarith only [a, h1, h2]
      have l2 : F32.val x * (Real.log 10 / Real.log 2) ≤ 128 - 1 / 20 := by nlinarith only [b, h1, h2]
      obtain ⟨fy, hy⟩ := Mathri.Exp10.Tab.kNF_err hx
        (abs_lt.2 ⟨by linarith only [a], by linarith only [b]⟩)
      exact fastIn_ker fy (hy.trans (mul_le_mul_of_nonneg_right (by norm_num)
        (exp10_pos _).le)) (exp10_eq_two_rpow _) l1 l2)
    "exp10f_in_full" "exp10f_in_outer" "mathri_exp10f_in" m
  have hout (x) (hx : ¬ F32.Fin32 x) : fn.runM m x = (if m = .nearest then rest.runM .nearest else Gen.fn.runM m) x := by
    unfold fn; rw [h2 x hx]; split_ifs
    · rw [Mathri.IR.Fn1I.runM_nearest]
    · rfl
  have hS : Exp10Spec32In (if m = .nearest then rest.runM .nearest else Gen.fn.runM m) := by
    split_ifs
    · exact exp10OuterFn_spec false (hG .nearest) _ _
    · exact hG m
  obtain ⟨-, hnan, hinf, hninf⟩ := hS
  refine ⟨h1, fun x hx => ?_, (hout _ (by decide)).trans hinf, (hout _ (by decide)).trans hninf⟩
  rw [hout x (F32.nan_not_fin hx)]
  exact hnan x hx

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
