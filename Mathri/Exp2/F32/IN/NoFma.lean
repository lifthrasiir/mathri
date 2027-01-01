/-
`mathri_exp2f_in` without FMA: in round-to-nearest the kernel of `mathri_exp2f_cr` without FMA (`e2KerIR`)
and the neighbour test (`Mathri.FastM.fastInFn`) on `-148.9375 < x < 127.9375`; elsewhere, and in the other
modes, the ends of a tiny and a huge `x` by selects (`Mathri.Exp2.expOuter32_or`) in front of `Mathri.Exp2.F32.IN.Gen.fn`, which alone needs the axiom `Mathri.TMD.exp2f_cell`.
-/
module

public import Mathri.Exp2.F32.CR.NoFma
public import Mathri.Exp2.F32.IN.Gen
public import Mathri.Exp2.F32.IN.FastM
public import Mathri.Exp2.F32.IN.Outer
import Mathri.Exp2.F32.CR.CoreFma
import Mathri.Exp2.F32.CR.Err
import Mathri.Exp2.F32.CR.Poly
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.Real.Log2
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.F32.IN.NoFma

open Mathri.Exp2 Mathri.FastM

/-- The fast path: `-148.9375 < x < 127.9375` and `|x|` at least `2^-26`. -/
def range : InRange := ⟨0x32800000, 0x42ffe000, 0x4314f000⟩

private theorem range_ok : range.OK (1 / 2 ^ 26) (2047 / 16) (2383 / 16) :=
  ⟨by unfold range F32.wordAbs32; push_cast; norm_num, by unfold range F32.wordAbs32; push_cast; norm_num,
    by unfold range F32.wordAbs32; push_cast; norm_num, by decide, by decide, by decide⟩

private theorem ker_total {Q y X : ℝ} (hX : 0 < X) (hQ : |Q - X| ≤ 19 / 2 ^ 54 * X)
    (hy : |y - Q| ≤ 1 / 2 ^ 51 * Q) : |y - X| ≤ 7 / 2 ^ 52 * X := by
  have h1 := (abs_le.1 hQ).2
  have h2 := abs_add_le (y - Q) (Q - X)
  rw [sub_add_sub_cancel] at h2
  linarith only [hy, hQ, h1, h2, hX]

/-- The kernel is within `7·2^-52·2^x` of `2^x`. -/
private theorem ker_err {x : FloatLib.Floats.Binary32} (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 26 ≤ |F32.val x|)
    (a : -149 < F32.val x) (b : F32.val x < 128) :
    F64.Fin64 (e2KerM .nearest CR.Gen.W x) ∧
      |F64.val (e2KerM .nearest CR.Gen.W x) - (2 : ℝ) ^ F32.val x| ≤ 7 / 2 ^ 52 * (2 : ℝ) ^ F32.val x := by
  obtain ⟨k, -, -, -, hk, hf, hy, -⟩ := e2CPKer_spec .nearest CR.Gen.ok.inst hx (by linarith only [a])
    (by linarith only [b]) (le_trans (by norm_num) hlo)
  exact ⟨hf, ker_total (Mathri.Real.two_rpow_pos _)
    (e2CPQ_acc CR.Gen.ok.inst CR.Gen.ok.poly hk) hy⟩

/-- What runs outside the range: the ends of a tiny and a huge `x` in front of the slow path. -/
def rest : Mathri.IR.Fn1I := exp2OuterFn false Gen.fn "exp2f_in_nofma_rest" "mathri_exp2f_in"

/-- What runs in the other modes: the same behind the range between them. -/
def dir : Mathri.IR.Fn1I := exp2OuterFn true Gen.fn "exp2f_in_nofma_rest" "mathri_exp2f_in"

/-- `mathri_exp2f_in` without FMA. -/
def fn : Mathri.IR.Fn1I := fastInFn false range (e2KerIR CR.Gen.W) Gen.fn rest dir
  "exp2f_in_nofma_full" "exp2f_in_nofma_outer" "mathri_exp2f_in"

/-- The promise in every rounding mode from that of the slow path (`MathriTMD` gives it without the
axiom). -/
theorem spec_of (hG : ∀ m, Exp2Spec32In (Gen.fn.runM m)) (m : Mathri.IR.Mode) : Exp2Spec32In (fn.runM m) := by
  obtain ⟨h1, h2⟩ := fastInFn_spec false (rest := rest) (dir := dir) range_ok (fun ux x => e2KerIR_evalM_cp .nearest CR.Gen.W ux x)
    (Y := fun x => (2 : ℝ) ^ F32.val x) (fun x hx => ((Mathri.IR.Fn1I.runM_nearest Gen.fn) ▸ (hG .nearest).1) x hx)
    (fun x hx => ((Mathri.IR.Fn1I.runM_nearest rest) ▸ (exp2OuterFn_spec false (hG .nearest) _ _).1) x hx)
    (fun m x hx => (exp2OuterFn_spec true (hG m) _ _).1 x hx) (fun x hx hlo hhi => by
      push_cast at hlo hhi
      obtain ⟨a, b⟩ := hhi
      obtain ⟨fy, hy⟩ := ker_err hx hlo
        (by linarith only [a]) (by linarith only [b])
      exact fastIn_ker fy (hy.trans (mul_le_mul_of_nonneg_right (by norm_num)
        (Mathri.Real.two_rpow_pos _).le)) rfl (by linarith only [a]) (by linarith only [b]))
    "exp2f_in_nofma_full" "exp2f_in_nofma_outer" "mathri_exp2f_in" m
  have hout (x) (hx : ¬ F32.Fin32 x) : fn.runM m x = (if m = .nearest then rest.runM .nearest else dir.runM m) x := by
    unfold fn; rw [h2 x hx]; split_ifs
    · rw [Mathri.IR.Fn1I.runM_nearest]
    · rfl
  have hS : Exp2Spec32In (if m = .nearest then rest.runM .nearest else dir.runM m) := by
    split_ifs
    · exact exp2OuterFn_spec false (hG .nearest) _ _
    · exact exp2OuterFn_spec true (hG m) _ _
  obtain ⟨-, hnan, hinf, hninf⟩ := hS
  refine ⟨h1, fun x hx => ?_, (hout _ (by decide)).trans hinf, (hout _ (by decide)).trans hninf⟩
  rw [hout x (F32.nan_not_fin hx)]
  exact hnan x hx

/-- **`mathri_exp2f_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Exp2Spec32In (fn.runM m) := spec_of Gen.spec m

/-- The enclosure. -/
def certified : CertifiedExp2fIn where
  fn := fn
  theorem_ := "Mathri.Exp2.F32.IN.NoFma.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_exp2f_in` in every rounding mode. -/
def any : AnyModeIn where
  F := exp2fIn
  onRun f := Exp2Spec32In f
  promise_iff f := by
    show Exp2Spec32In f.run ↔ Exp2Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Exp2.F32.IN.NoFma.certified"
  anyMode := spec
  theorem_ := "Mathri.Exp2.F32.IN.NoFma.spec"

end Mathri.Exp2.F32.IN.NoFma
