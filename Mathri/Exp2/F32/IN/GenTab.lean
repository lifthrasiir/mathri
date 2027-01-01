/-
`mathri_exp2f_in` with FMA: in round-to-nearest the table kernel of `mathri_exp2f_cr`
(`Mathri.Exp2.Tab.kF`) and the neighbour test (`Mathri.FastM.fastInFn`) on `-148.9375 < x < 127.9375`;
in the other modes the same table in the caller's mode (`Mathri.Exp2.F32.IN.DirTab`), by the axiom `Mathri.TMD.exp2f_cell`;
elsewhere the ends of a
tiny and a huge `x` by selects (`Mathri.Exp2.expOuter32_or`) in front of
`Mathri.Exp2.F32.IN.Gen`, which needs the axiom `Mathri.TMD.exp2f_cell`.
-/
module

public import Mathri.Exp2.F32.CR.TabSpec
public import Mathri.Exp2.F32.IN.DirTab
public import Mathri.Exp2.F32.IN.Gen
public import Mathri.Exp2.F32.IN.FastM
public import Mathri.Exp2.F32.IN.Outer
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.Real.Log2
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.F32.IN.GenTab

open Mathri.Exp2 Mathri.FastM

/-- The fast path: `-148.9375 < x < 127.9375` and `|x|` at least `2^-30`. -/
def range : InRange := ⟨0x30800000, 0x42ffe000, 0x4314f000⟩

private theorem range_ok : range.OK (1 / 2 ^ 30) (2047 / 16) (2383 / 16) :=
  ⟨by unfold range F32.wordAbs32; push_cast; norm_num, by unfold range F32.wordAbs32; push_cast; norm_num,
    by unfold range F32.wordAbs32; push_cast; norm_num, by decide, by decide, by decide⟩

/-- What runs outside the range: the ends of a tiny and a huge `x` in front of the slow path. -/
def rest : Mathri.IR.Fn1I := exp2OuterFn false Gen.fn "exp2f_in_rest" "mathri_exp2f_in"

/-- What runs in the other modes on the inputs outside the table's range: the same behind the range between
them. -/
def dirRest : Mathri.IR.Fn1I := exp2OuterFn true Gen.fn "exp2f_in_rest" "mathri_exp2f_in"

/-- What runs in the other modes: the table kernel of `mathri_exp2f_cr` in the caller's mode. -/
def dir : Mathri.IR.Fn1I := DirTab.fn Gen.fn "exp2f_in_full" dirRest "mathri_exp2f_in"

private theorem dir_spec (hax : type_of% Mathri.TMD.exp2f_cell) {m : Mathri.IR.Mode} (hG : Exp2Spec32In (Gen.fn.runM m)) :
    Exp2Spec32In (dir.runM m) := DirTab.spec_of hax hG (exp2OuterFn_spec true hG _ _) _ _

/-- `mathri_exp2f_in` with FMA. -/
def fn : Mathri.IR.Fn1I := fastInFn true range Mathri.Exp2.Tab.kIR Gen.fn rest dir
  "exp2f_in_full" "exp2f_in_outer" "mathri_exp2f_in"

/-- The promise in every rounding mode from that of the slow path (`MathriTMD` gives it without the
axiom, `hax` being its statement). -/
theorem spec_of (hax : type_of% Mathri.TMD.exp2f_cell) (hG : ∀ m, Exp2Spec32In (Gen.fn.runM m)) (m : Mathri.IR.Mode) : Exp2Spec32In (fn.runM m) := by
  obtain ⟨h1, h2⟩ := fastInFn_spec true (rest := rest) (dir := dir) range_ok (fun ux x => Mathri.Exp2.Tab.kIR_evalM .nearest ux x)
    (Y := fun x => (2 : ℝ) ^ F32.val x) (fun x hx => ((Mathri.IR.Fn1I.runM_nearest Gen.fn) ▸ (hG .nearest).1) x hx)
    (fun x hx => ((Mathri.IR.Fn1I.runM_nearest rest) ▸ (exp2OuterFn_spec false (hG .nearest) _ _).1) x hx)
    (fun m x hx => (dir_spec hax (hG m)).1 x hx) (fun x hx hlo hhi => by
      push_cast at hlo hhi
      obtain ⟨a, b⟩ := hhi
      obtain ⟨fy, hy⟩ := Mathri.Exp2.Tab.kF_near hx
        (abs_lt.2 ⟨by linarith only [a], by linarith only [b]⟩)
      exact fastIn_ker fy (hy.trans (mul_le_mul_of_nonneg_right (by norm_num)
        (Mathri.Real.two_rpow_pos _).le)) rfl (by linarith only [a]) (by linarith only [b]))
    "exp2f_in_full" "exp2f_in_outer" "mathri_exp2f_in" m
  have hout (x) (hx : ¬ F32.Fin32 x) : fn.runM m x = (if m = .nearest then rest.runM .nearest else dir.runM m) x := by
    unfold fn; rw [h2 x hx]; split_ifs
    · rw [Mathri.IR.Fn1I.runM_nearest]
    · rfl
  have hS : Exp2Spec32In (if m = .nearest then rest.runM .nearest else dir.runM m) := by
    split_ifs
    · exact exp2OuterFn_spec false (hG .nearest) _ _
    · exact dir_spec hax (hG m)
  obtain ⟨-, hnan, hinf, hninf⟩ := hS
  refine ⟨h1, fun x hx => ?_, (hout _ (by decide)).trans hinf, (hout _ (by decide)).trans hninf⟩
  rw [hout x (F32.nan_not_fin hx)]
  exact hnan x hx

/-- **`mathri_exp2f_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Exp2Spec32In (fn.runM m) := spec_of Mathri.TMD.exp2f_cell Gen.spec m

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
