/-
`mathri_exp2f_in` without FMA: in round-to-nearest the kernel of `mathri_exp2f_cr` without FMA (`e2KerIR`)
and the neighbour test (`Mathri.FastM.fastInFn`) on `2^-24 ≤ |x| < 124`; elsewhere, and in the other
modes, `Mathri.Exp2.F32.IN.Gen.fn`, which alone needs the axiom `Mathri.TMD.exp2f_cell`.
-/
module

public import Mathri.Exp2.F32.CR.NoFma
public import Mathri.Exp2.F32.IN.Gen
public import Mathri.Exp2.F32.IN.FastM
import Mathri.Exp2.F32.CR.CoreFma
import Mathri.Exp2.F32.CR.Err
import Mathri.Exp2.F32.CR.Poly
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.F32.IN.NoFma

open Mathri.Exp2 Mathri.FastM

/-- The fast path: `2^-24 ≤ |x| < 124`. -/
def range : Range := ⟨0x33800000, 0x42f80000, 0⟩

private theorem ker_total {Q y X : ℝ} (hX : 0 < X) (hQ : |Q - X| ≤ 19 / 2 ^ 54 * X)
    (hy : |y - Q| ≤ 1 / 2 ^ 51 * Q) : |y - X| ≤ 7 / 2 ^ 52 * X := by
  have h1 := (abs_le.1 hQ).2
  have h2 := abs_add_le (y - Q) (Q - X)
  rw [sub_add_sub_cancel] at h2
  linarith only [hy, hQ, h1, h2, hX]

/-- The kernel is within `7·2^-52·2^x` of `2^x`. -/
private theorem ker_err {x : FloatLib.Floats.Binary32} (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 24 ≤ |F32.val x|)
    (hhi : |F32.val x| < 124) :
    F64.Fin64 (e2KerM .nearest CR.Gen.W x) ∧
      |F64.val (e2KerM .nearest CR.Gen.W x) - (2 : ℝ) ^ F32.val x| ≤ 7 / 2 ^ 52 * (2 : ℝ) ^ F32.val x := by
  obtain ⟨a, b⟩ := abs_lt.1 hhi
  obtain ⟨k, -, -, -, hk, hf, hy, -⟩ := e2CPKer_spec .nearest CR.Gen.ok.inst hx (by linarith only [a])
    (by linarith only [b]) (le_trans (by norm_num) hlo)
  exact ⟨hf, ker_total (Mathri.Real.two_rpow_pos _)
    (e2CPQ_acc CR.Gen.ok.inst CR.Gen.ok.poly hk) hy⟩

/-- `mathri_exp2f_in` without FMA. -/
def fn : Mathri.IR.Fn1I := fastInFn range (e2KerIR CR.Gen.W) Gen.fn "exp2f_in_nofma_full" "mathri_exp2f_in"

/-- The promise in every rounding mode from that of the slow path (`MathriTMD` gives it without the
axiom). -/
theorem spec_of (hG : ∀ m, Exp2Spec32In (Gen.fn.runM m)) (m : Mathri.IR.Mode) : Exp2Spec32In (fn.runM m) := by
  have hR : range.ok := by unfold Range.ok range; norm_num
  obtain ⟨h1, h2⟩ := fastInFn_spec hR (fun ux x => e2KerIR_evalM_cp .nearest CR.Gen.W ux x)
    (Y := fun x => (2 : ℝ) ^ F32.val x) (fun m x hx => (hG m).1 x hx) (fun x hx hlo hhi => by
      rw [show F32.wordAbs32 range.lo = 1 / 2 ^ 24 by unfold range F32.wordAbs32; norm_num] at hlo
      rw [show F32.wordAbs32 range.hi = 124 by unfold range F32.wordAbs32; norm_num] at hhi
      obtain ⟨fy, hy⟩ := ker_err hx hlo hhi
      obtain ⟨a, b⟩ := abs_lt.1 hhi
      refine fastIn_ker fy (hy.trans (mul_le_mul_of_nonneg_right (by norm_num)
        (Mathri.Real.two_rpow_pos _).le)) (low125 (by linarith only [a])) ?_
      rw [← Mathri.Real.two_rpow_int]; exact Mathri.Real.two_rpow_le (by push_cast; linarith only [b])) "exp2f_in_nofma_full" "mathri_exp2f_in" m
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
