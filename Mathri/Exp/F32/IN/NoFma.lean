/-
`mathri_expf_in` without FMA: in round-to-nearest the kernel of `mathri_expf_cr` without FMA (`efKerIR`)
and the neighbour test (`Mathri.FastM.fastInFn`) on `-103.1875 < x < 88.6875`; elsewhere, and in the other
modes, `Mathri.Exp.F32.IN.Gen.fn`, which alone needs the axiom `Mathri.TMD.expf_cell`.
-/
module

public import Mathri.Exp.F32.CR.NoFma
public import Mathri.Exp.F32.IN.Gen
public import Mathri.Exp2.F32.IN.FastM
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp.F32.IN.NoFma

open Mathri.Exp Mathri.FastM

/-- The fast path: `-103.1875 < x < 88.6875`, with the tiny branch below `2^-30`. -/
def range : InRange := ⟨0xc0e80000, 0x42bfe000, 0x30800000⟩

private theorem range_ok : range.OK (-(29 / 4)) (1535 / 16) (1 / 2 ^ 30) :=
  ⟨by decide +kernel, by decide +kernel, by unfold range F32.wordAbs32; push_cast; norm_num,
    by unfold range; norm_num, by unfold range; norm_num⟩

/-- `mathri_expf_in` without FMA. -/
def fn : Mathri.IR.Fn1I := fastInFn false range (Mathri.Exp.efKerIR CR.Gen.E) Gen.fn
  "expf_in_nofma_full" "expf_in_nofma_rest" "mathri_expf_in"

/-- The promise in every rounding mode from that of the slow path (`MathriTMD` gives it without the
axiom). -/
theorem spec_of (hG : ∀ m, ExpSpec32In (Gen.fn.runM m)) (m : Mathri.IR.Mode) : ExpSpec32In (fn.runM m) := by
  obtain ⟨h1, h2⟩ := fastInFn_spec false range_ok (fun ux x => Mathri.Exp.efKerIR_evalM_cp .nearest CR.Gen.E ux x)
    (Y := fun x => Real.exp (F32.val x)) (fun m x hx => (hG m).1 x hx) (fun x hx ht => by
      have h := fastIn_tiny hx one_pos (by rw [mul_one]; push_cast at ht; exact ht.trans (by norm_num))
      rwa [mul_one] at h) (fun x hx hlo hhi => by
      push_cast at hlo hhi
      obtain ⟨a, b⟩ := abs_lt.1 hhi
      have hL := Real.log_two_gt_d9
      have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
      have l1 : -149 + 1 / 50 ≤ F32.val x / Real.log 2 := by
        rw [le_div_iff₀ hL0]; linarith only [a, hL]
      have l2 : F32.val x / Real.log 2 ≤ 128 - 1 / 20 := by
        rw [div_le_iff₀ hL0]; linarith only [b, hL]
      obtain ⟨fy, hy⟩ := efCPKer_exp .nearest CR.Gen.ok.inst CR.Gen.ok.red CR.Gen.ok.poly hx
        (by linarith only [l1]) (by linarith only [l2])
      exact fastIn_ker fy (hy.trans (mul_le_mul_of_nonneg_right (by norm_num)
        (Real.exp_pos _).le)) (Mathri.Real.exp_eq_two_rpow _) l1 l2)
    "expf_in_nofma_full" "expf_in_nofma_rest" "mathri_expf_in" m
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

/-- **`mathri_expf_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : ExpSpec32In (fn.runM m) := spec_of Gen.spec m

/-- The enclosure. -/
def certified : CertifiedExpfIn where
  fn := fn
  theorem_ := "Mathri.Exp.F32.IN.NoFma.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_expf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := expfIn
  onRun f := ExpSpec32In f
  promise_iff f := by
    show ExpSpec32In f.run ↔ ExpSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Exp.F32.IN.NoFma.certified"
  anyMode := spec
  theorem_ := "Mathri.Exp.F32.IN.NoFma.spec"

end Mathri.Exp.F32.IN.NoFma
