/-
`mathri_cosf_cr` with FMA, correctly rounded in every mode (`RowInst.cosf_spec`), as a `p0` program proved in every mode:
the scalar `mathri_cosf_p0`, `_p3` and `_p12` with FMA run it outside round-to-nearest (`Mathri.Registry.altModes32`), in
place of the slower `mathri_cosf_p0_any`.
-/
module

public import Mathri.Cos.Promise
public import Mathri.Cos.F32.CR.RowInst
public import Mathri.Cos.F32.P0.GenScalar
public import Mathri.Cos.F32.P3.GenScalar
public import Mathri.Cos.F32.P12.GenScalar
import Mathri.F32.RoundUlp

@[expose] public section

namespace Mathri.Cos.F32.CrAlt

open Mathri.Sin FloatLib.Floats

/-- A correctly rounded `cosf` in any mode is faithful. -/
theorem cosSpecFull_of_RM {m : IR.Mode} {f : Binary32 → Binary32} (h : CosSpec32RM m f) : CosSpecFull f 0 := by
  refine ⟨fun x hx => ?_, h.2⟩
  obtain ⟨a, b⟩ := (h.1 x hx).err_ulp ((Real.abs_cos_le_one _).trans (by norm_num))
  exact ⟨a, by rw [zpow_zero, one_mul]; exact b⟩

/-- `mathri_cosf_cr` with FMA as a `p0` program. Its `theorem_` is the `cr` program's, so that the printer finds it among
the correctly rounded ones. -/
def cr0 : CertifiedCosFull where
  fn := CR.RowInst.cosf_fn
  p := 0
  theorem_ := CR.RowInst.cosf_cr.theorem_
  sound := (funext CR.RowInst.cosf_fn.runM_nearest : CR.RowInst.cosf_fn.runM .nearest = CR.RowInst.cosf_fn.run) ▸
    cosSpecFull_of_RM (CR.RowInst.cosf_spec .nearest)

theorem cr0_any (m : IR.Mode) : CosSpecFull (cr0.fn.runM m) cr0.p := cosSpecFull_of_RM (CR.RowInst.cosf_spec m)

/-! The programs that run `cr` outside round-to-nearest keep their promise in every mode. -/

theorem p0_any (m : IR.Mode) : CosSpecFull (P0.GenScalar.certified.fn.runAlt cr0.fn m) 0 :=
  cosf_alt P0.GenScalar.certified cr0 cr0_any (by decide) m

theorem p3_any (m : IR.Mode) : CosSpecFull (P3.GenScalar.certified.fn.runAlt cr0.fn m) 3 :=
  cosf_alt P3.GenScalar.certified cr0 cr0_any (by decide) m

theorem p12_any (m : IR.Mode) : CosSpecFull (P12.GenScalar.certified.fn.runAlt cr0.fn m) 12 :=
  cosf_alt P12.GenScalar.certified cr0 cr0_any (by decide) m

end Mathri.Cos.F32.CrAlt
