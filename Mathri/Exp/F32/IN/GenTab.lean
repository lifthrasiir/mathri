/-
`mathri_expf_in` with FMA: in round-to-nearest the table kernel of `mathri_expf_cr`
(`Mathri.Exp.Tab.kNF`) and the neighbour test (`Mathri.FastM.fastInFn`) on `-103.1875 < x < 88.6875`;
in the other modes the same table in the caller's mode (`Mathri.Exp.F32.IN.DirTab`), by the axiom `Mathri.TMD.expf_cell`;
elsewhere the ends of a
tiny and a huge `x` by selects (`Mathri.Exp2.expOuter32_or`) in front of
`Mathri.Exp.F32.IN.Gen`, which needs the axiom `Mathri.TMD.expf_cell`.
-/
module

public import Mathri.Exp.F32.IN.DirTab
public import Mathri.Exp.F32.IN.Gen
public import Mathri.Exp.F32.NearTab
public import Mathri.Exp2.F32.IN.FastM
public import Mathri.Exp.F32.IN.Outer
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp.F32.IN.GenTab

open Mathri.Exp Mathri.FastM

/-- The fast path: `-103.1875 < x < 88.6875` and `|x|` at least `2^-30`. -/
def range : InRange := ⟨0x30800000, 0x42b16000, 0x42ce6000⟩

private theorem range_ok : range.OK (1 / 2 ^ 30) (1419 / 16) (1651 / 16) :=
  ⟨by unfold range F32.wordAbs32; push_cast; norm_num, by unfold range F32.wordAbs32; push_cast; norm_num,
    by unfold range F32.wordAbs32; push_cast; norm_num, by decide, by decide, by decide⟩

/-- What runs outside the range: the ends of a tiny and a huge `x` in front of the slow path. -/
def rest : Mathri.IR.Fn1I := expOuterFn false Gen.fn "expf_in_rest" "mathri_expf_in"

/-- What runs in the other modes on the inputs outside the table's range: the same behind the range between
them. -/
def dirRest : Mathri.IR.Fn1I := expOuterFn true Gen.fn "expf_in_rest" "mathri_expf_in"

/-- What runs in the other modes: the table kernel of `mathri_expf_cr` in the caller's mode. -/
def dir : Mathri.IR.Fn1I := DirTab.fn Gen.fn "expf_in_full" dirRest "mathri_expf_in"

private theorem dir_spec (hax : type_of% Mathri.TMD.expf_cell) {m : Mathri.IR.Mode} (hG : ExpSpec32In (Gen.fn.runM m)) :
    ExpSpec32In (dir.runM m) := DirTab.spec_of hax hG (expOuterFn_spec true hG _ _) _ _

/-- `mathri_expf_in` with FMA. -/
def fn : Mathri.IR.Fn1I := fastInFn true range Mathri.Exp.Tab.kNIR Gen.fn rest dir
  "expf_in_full" "expf_in_outer" "mathri_expf_in"

/-- The promise in every rounding mode from that of the slow path (`MathriTMD` gives it without the
axiom, `hax` being its statement). -/
theorem spec_of (hax : type_of% Mathri.TMD.expf_cell) (hG : ∀ m, ExpSpec32In (Gen.fn.runM m)) (m : Mathri.IR.Mode) : ExpSpec32In (fn.runM m) := by
  obtain ⟨h1, h2⟩ := fastInFn_spec true (rest := rest) (dir := dir) range_ok (fun ux x => Mathri.Exp.Tab.kNIR_evalM ux x)
    (Y := fun x => Real.exp (F32.val x)) (fun x hx => ((Mathri.IR.Fn1I.runM_nearest Gen.fn) ▸ (hG .nearest).1) x hx)
    (fun x hx => ((Mathri.IR.Fn1I.runM_nearest rest) ▸ (expOuterFn_spec false (hG .nearest) _ _).1) x hx)
    (fun m x hx => (dir_spec hax (hG m)).1 x hx) (fun x hx hlo hhi => by
      push_cast at hlo hhi
      obtain ⟨a, b⟩ := hhi
      have hL := Real.log_two_gt_d9
      have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
      have l1 : -149 + 1 / 50 ≤ F32.val x / Real.log 2 := by
        rw [le_div_iff₀ hL0]; linarith only [a, hL]
      have l2 : F32.val x / Real.log 2 ≤ 128 - 1 / 20 := by
        rw [div_le_iff₀ hL0]; linarith only [b, hL]
      obtain ⟨fy, hy⟩ := Mathri.Exp.Tab.kNF_err hx
        (abs_lt.2 ⟨by linarith only [a], by linarith only [b]⟩)
      exact fastIn_ker fy (hy.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by
        have : |F32.val x| ≤ 104 := abs_le.2 ⟨by linarith only [a], by linarith only [b]⟩
        linarith only [this]) (by positivity))
        (Real.exp_pos _).le)) (Mathri.Real.exp_eq_two_rpow _) l1 l2)
    "expf_in_full" "expf_in_outer" "mathri_expf_in" m
  have hout (x) (hx : ¬ F32.Fin32 x) : fn.runM m x = (if m = .nearest then rest.runM .nearest else dir.runM m) x := by
    unfold fn; rw [h2 x hx]; split_ifs
    · rw [Mathri.IR.Fn1I.runM_nearest]
    · rfl
  have hS : ExpSpec32In (if m = .nearest then rest.runM .nearest else dir.runM m) := by
    split_ifs
    · exact expOuterFn_spec false (hG .nearest) _ _
    · exact dir_spec hax (hG m)
  obtain ⟨-, hnan, hinf, hninf⟩ := hS
  refine ⟨h1, fun x hx => ?_, (hout _ (by decide)).trans hinf, (hout _ (by decide)).trans hninf⟩
  rw [hout x (F32.nan_not_fin hx)]
  exact hnan x hx

/-- **`mathri_expf_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : ExpSpec32In (fn.runM m) := spec_of Mathri.TMD.expf_cell Gen.spec m

/-- The enclosure. -/
def certified : CertifiedExpfIn where
  fn := fn
  theorem_ := "Mathri.Exp.F32.IN.GenTab.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_expf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := expfIn
  onRun f := ExpSpec32In f
  promise_iff f := by
    show ExpSpec32In f.run ↔ ExpSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Exp.F32.IN.GenTab.certified"
  anyMode := spec
  theorem_ := "Mathri.Exp.F32.IN.GenTab.spec"

end Mathri.Exp.F32.IN.GenTab
