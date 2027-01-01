/-
`mathri_sinf_cr` with FMA, correctly rounded in every mode (`RowInst.sinf_spec`), as a `p0` program proved in every mode:
the scalar `mathri_sinf_p0`, `_p3` and `_p12` with FMA run it outside round-to-nearest (`Mathri.Registry.altModes32`), in
place of the slower `mathri_sinf_p0_any`.
-/
module

public import Mathri.Sin.Promise
public import Mathri.Sin.F32.CR.RowInst
public import Mathri.Sin.F32.P0.GenScalar
public import Mathri.Sin.F32.P3.GenScalar
public import Mathri.Sin.F32.P12.GenScalar
import Mathri.F32.RoundUlp

@[expose] public section

namespace Mathri.Sin.F32.CrAlt

open Mathri.Sin FloatLib.Floats

/-- A correctly rounded `sinf` in any mode is faithful. -/
theorem sinSpecFull_of_RM {m : IR.Mode} {f : Binary32 → Binary32} (h : SinSpec32RM m f) : SinSpecFull f 0 := by
  refine ⟨fun x hx => ?_, h.2.1, h.2.2⟩
  by_cases h0 : F32.val x = 0
  · rw [h.2.2 x hx h0, h0, Real.sin_zero, sub_zero, abs_zero]; exact ⟨hx, mul_nonneg (by norm_num) ((by positivity : (0 : ℝ) ≤ _).trans (F32.ulp_ge _))⟩
  · obtain ⟨a, b⟩ := (h.1 x hx h0).err_ulp ((Real.abs_sin_le_one _).trans (by norm_num))
    exact ⟨a, by rw [zpow_zero, one_mul]; exact b⟩

/-- `mathri_sinf_cr` with FMA as a `p0` program. Its `theorem_` is the `cr` program's, so that the printer finds it among
the correctly rounded ones. -/
def cr0 : CertifiedSinFull where
  fn := CR.RowInst.sinf_fn
  p := 0
  theorem_ := CR.RowInst.sinf_cr.theorem_
  sound := (funext CR.RowInst.sinf_fn.runM_nearest : CR.RowInst.sinf_fn.runM .nearest = CR.RowInst.sinf_fn.run) ▸
    sinSpecFull_of_RM (CR.RowInst.sinf_spec .nearest)

theorem cr0_any (m : IR.Mode) : SinSpecFull (cr0.fn.runM m) cr0.p := sinSpecFull_of_RM (CR.RowInst.sinf_spec m)

/-! The programs that run `cr` outside round-to-nearest keep their promise in every mode. -/

theorem p0_any (m : IR.Mode) : SinSpecFull (P0.GenScalar.certified.fn.runAlt cr0.fn m) 0 :=
  sinf_alt P0.GenScalar.certified cr0 cr0_any (by decide) m

theorem p3_any (m : IR.Mode) : SinSpecFull (P3.GenScalar.certified.fn.runAlt cr0.fn m) 3 :=
  sinf_alt P3.GenScalar.certified cr0 cr0_any (by decide) m

theorem p12_any (m : IR.Mode) : SinSpecFull (P12.GenScalar.certified.fn.runAlt cr0.fn m) 12 :=
  sinf_alt P12.GenScalar.certified cr0 cr0_any (by decide) m

end Mathri.Sin.F32.CrAlt
