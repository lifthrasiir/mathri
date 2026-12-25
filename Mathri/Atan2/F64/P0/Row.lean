/-
`mathri_atan2_p0`, with FMA and without (docs/atan2.md): the compensated kernel
`Mathri.Atan2.F64.P0.RowFn` on the rows of `mathri_atan2f_cr`, and the program of
`Mathri.Atan2.F64.P0.XInst` or `Inst`, inlined, for the far quotients. Faithful with no axiom.
-/
module

public import Mathri.Atan2.F32.CR.Row.Rows
public import Mathri.Atan2.F64.P0.RowEnd
public import Mathri.Atan2.F64.P0.Inst
public import Mathri.Atan2.F64.P0.XInst
public import Mathri.Atan2.F64.Far
import Mathri.Atan.F64.SpecWord

@[expose] public section

namespace Mathri.Atan2.F64.P0.Row

open Mathri.IR Mathri.Atan2 Mathri.Atan2.Row Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The low part of `π/2` over the high one, rounded. -/
def kl : ℕ := 0x3c8678afae35cdd1

/-- The program with the far quotients `rest`. -/
def fn (fm : Bool) (rest : Exp Flat .f64) : Fn2D :=
  ⟨"mathri_atan2_p0", flatIR (rowNearIR Mathri.Atan2.F32.CR.Row.Data.K (kcIR kcW kl fm)) rest⟩

theorem fn_cases (fm : Bool) {rest : Exp Flat .f64} {f : Binary64 → Binary64 → Binary64}
    (hr : ∀ y x, rest.eval (flatEnv y x) = f y x) (y x : Binary64) :
    (fn fm rest).run y x = f y x ∨ (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧
      Fin64 ((fn fm rest).run y x) ∧ |val ((fn fm rest).run y x) - 1 * Mathri.Real.atan2R (val y) (val x)| ≤
        ulp (1 * Mathri.Real.atan2R (val y) (val x))) := by
  obtain ⟨fkl, vkl⟩ := of_decodes (w := kl) (q := 6325145425006033 / 2 ^ 107) (by decide +kernel)
  push_cast at vkl
  refine rowP0_cases Mathri.Atan2.F32.CR.Row.tab (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun a b c t C g ρ => kcIR_eval kcW kl fm a b c t C g ρ) (fun {F H A₀ C₀ a b c t j} hj hq A => ?_) hr _ y x
  refine kcF_close A hq (kcW_poly fm) fkl (by rw [vkl, abs_of_pos (by positivity)]; norm_num) ?_
  obtain ⟨n, h0, h1⟩ := oct_const Mathri.Atan2.F32.CR.Row.octs Mathri.Atan2.F32.CR.Row.h_close hj A
  have h2 := Mathri.Atan.sp64_pi2.1
  rw [Mathri.Atan.sp64_PI2h.2, Mathri.Atan.sp64_PI2l.2] at h2
  rw [h1, h0, vkl]
  have hp := Real.pi_gt_three
  have e : (n : ℝ) * ((Mathri.Atan2.F32.CR.Row.h : ℚ) : ℝ) + n * ((Mathri.Atan2.F32.CR.Row.h : ℚ) : ℝ) *
      (6325145425006033 / 2 ^ 107) - n * (1 * (Real.pi / 2)) =
      n * (((Mathri.Atan2.F32.CR.Row.h : ℚ) : ℝ) * (1 + 6325145425006033 / 2 ^ 107) - Real.pi / 2) := by ring
  rw [e, abs_mul, abs_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [one_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
  have h3 := abs_le.1 h2
  unfold Mathri.Atan2.F32.CR.Row.h
  push_cast
  rw [abs_le]
  constructor <;> linarith only [h3.1, h3.2, hp]

/-- **The promise**, from that of the program for the far quotients. -/
theorem sound (fm : Bool) {rest : Exp Flat .f64} {f : Binary64 → Binary64 → Binary64}
    (hr : ∀ y x, rest.eval (flatEnv y x) = f y x) (hf : Atan2Spec64 f 0) :
    Atan2Spec64 (fn fm rest).run 0 := by
  have h := fn_cases fm hr
  obtain ⟨s1, s2⟩ := hf
  refine ⟨fun y x hy hx hy0 hx0 => ?_, ends_of_slow64 (fun y x => (h y x).imp id
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) s2⟩
  rcases h y x with h | ⟨-, -, -, -, h1, h2⟩
  · rw [h]; exact s1 y x hy hx hy0 hx0
  · rw [one_mul] at h2; rw [zpow_zero, one_mul]; exact ⟨h1, h2⟩

/-- The far quotients: those of the former programs. -/
def rest : Exp Flat .f64 :=
  farIR Mathri.Atan.wPI2h Mathri.Atan.wPIh a2DivIR XInst.atan2_p0.fn.body "atan2_p0_rest"

def restNoFma : Exp Flat .f64 :=
  farIR Mathri.Atan.wPI2h Mathri.Atan.wPIh a2DivIR Inst.atan2_p0NoFma.fn.body "atan2_p0_rest_nf"

theorem rest_ok (y x : Binary64) : rest.eval (flatEnv y x) = XInst.atan2_p0.fn.run y x :=
  farIR_atan2 (a2DivIR_ok _) (a2TailX_ok _ _) _ _ y x

theorem restNoFma_ok (y x : Binary64) :
    restNoFma.eval (flatEnv y x) = Inst.atan2_p0NoFma.fn.run y x :=
  farIR_atan2 (a2DivIR_ok _) (a2TailP0_ok _ false _) _ _ y x

/-- `mathri_atan2_p0` with FMA. -/
def atan2_p0 : CertifiedAtan2 where
  fn := fn true rest
  p := 0
  theorem_ := "Mathri.Atan2.F64.P0.Row.atan2_p0"
  sound := sound true rest_ok XInst.atan2_p0.sound

/-- `mathri_atan2_p0` without FMA. -/
def atan2_p0NoFma : CertifiedAtan2 where
  fn := fn false restNoFma
  p := 0
  theorem_ := "Mathri.Atan2.F64.P0.Row.atan2_p0NoFma"
  sound := sound false restNoFma_ok Inst.atan2_p0NoFma.sound

end Mathri.Atan2.F64.P0.Row
