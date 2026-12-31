/-
`asinf` and `acosf` correctly rounded in every mode are faithful in every mode: the `cr` programs
(the arc rows with FMA and the FMA-free `SqAsinGen.NoFma`/`SqAcosGen.NoFma`) as
`p0` programs proved in every mode (`AsinSpec32` at `0`). They are what `mathri_asinf_p0`,
`mathri_asinf_p1`, `mathri_asinf_p6`, `mathri_acosf_p0`, `mathri_acosf_p1` and `mathri_acosf_p6`
(the last registered only without FMA) run outside round-to-nearest (`Mathri.Registry.altModes32`,
`altModes32NoFma`), in place of the slower
`asinf_p0w`/`acosf_p0w`.

`atanf` cannot do the same: its promise fixes the words of `±RN(π/2)` at `±∞`, while `atanf_cr` rounds
`±π/2` in the caller's mode there.
-/
module

public import Mathri.Atan.F32.CR.ArcRow.AsinGen
public import Mathri.Atan.F32.CR.ArcRow.AcosGen
public import Mathri.Atan.F32.CR.CellPoly.SqAsinGen
public import Mathri.Atan.F32.CR.CellPoly.SqAcosGen
public import Mathri.Atan.F32.P1.Alt
public import Mathri.Atan.F32.P1.Inst
public import Mathri.Atan.F32.P6.Inst
public import Mathri.Atan.F32.Inst
public import Mathri.Atan.F32.P0.NoFma
public import Mathri.Atan.F32.P1.NoFma.Inst
public import Mathri.Atan.F32.P6.NoFma.Inst
import Mathri.F32.RoundUlp

@[expose] public section

namespace Mathri.Atan

open Mathri.F32 FloatLib.Floats

/-- `asinf` correctly rounded in a mode is faithful. -/
theorem asinSpec32_of_RM {m : Mathri.IR.Mode} {f : Binary32 → Binary32} (h : AsinSpec32RM m f) :
    AsinSpec32 f 0 := by
  refine ⟨fun x hx h1 => ?_, h.2⟩
  have hb : |Real.arcsin (val x)| ≤ 4 := by
    rw [abs_le]; constructor
    · linarith only [Real.neg_pi_div_two_le_arcsin (val x), Real.pi_le_four]
    · linarith only [Real.arcsin_le_pi_div_two (val x), Real.pi_le_four]
  by_cases h0 : val x = 0
  · rw [h.2.2 x hx h0, h0, Real.arcsin_zero, sub_zero, abs_zero, zpow_zero, one_mul]
    exact ⟨hx, (ulp_spec 0).elim fun c hc => hc.2.1 ▸ (two_zpow_pos c).le⟩
  obtain ⟨hf, he⟩ := (h.1 x hx h1 h0).err_ulp hb
  exact ⟨hf, by rw [zpow_zero, one_mul]; exact he⟩

/-- `acosf` correctly rounded in a mode is faithful. -/
theorem acosSpec32_of_RM {m : Mathri.IR.Mode} {f : Binary32 → Binary32} (h : AcosSpec32RM m f) :
    AcosSpec32 f 0 := by
  refine ⟨fun x hx h1 => ?_, h.2⟩
  have hb : |Real.arccos (val x)| ≤ 4 := by
    rw [abs_of_nonneg (Real.arccos_nonneg _)]; exact (Real.arccos_le_pi _).trans Real.pi_le_four
  obtain ⟨hf, he⟩ := (h.1 x hx h1).err_ulp hb
  exact ⟨hf, by rw [zpow_zero, one_mul]; exact he⟩

/-- A program correctly rounded in every mode, as a `p0` program of `asinf` (`thm`: the theorem of
the `cr` program, so that the printer finds it among the correctly rounded ones). -/
def asinfCR0 (fn : Mathri.IR.Fn1) (h : ∀ m : Mathri.IR.Mode, AsinSpec32RM m (fn.runM m))
    (thm : String) : CertifiedAsinf where
  fn := fn
  p := 0
  theorem_ := thm
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ asinSpec32_of_RM (h .nearest)

/-- The same for `acosf`. -/
def acosfCR0 (fn : Mathri.IR.Fn1) (h : ∀ m : Mathri.IR.Mode, AcosSpec32RM m (fn.runM m))
    (thm : String) : CertifiedAcosf where
  fn := fn
  p := 0
  theorem_ := thm
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ acosSpec32_of_RM (h .nearest)

namespace F32.CrAlt

open Mathri.Atan.F32.CR.CellPoly

/-- `mathri_asinf_cr` with FMA (`Mathri.Atan.F32.CR.ArcRow`) as a `p0` program. -/
def asinfSq : CertifiedAsinf := asinfCR0 CR.ArcRow.AsinGen.fn CR.ArcRow.AsinGen.spec CR.ArcRow.AsinGen.cr.theorem_

theorem asinfSq_any (m : Mathri.IR.Mode) : AsinSpec32 (asinfSq.fn.runM m) asinfSq.p :=
  asinSpec32_of_RM (CR.ArcRow.AsinGen.spec m)

/-- The FMA-free `mathri_asinf_cr` as a `p0` program. -/
def asinfNf : CertifiedAsinf := asinfCR0 SqAsinGen.NoFma.fn SqAsinGen.NoFma.spec SqAsinGen.NoFma.cr.theorem_

theorem asinfNf_any (m : Mathri.IR.Mode) : AsinSpec32 (asinfNf.fn.runM m) asinfNf.p :=
  asinSpec32_of_RM (SqAsinGen.NoFma.spec m)

/-- `mathri_acosf_cr` with FMA (`Mathri.Atan.F32.CR.ArcRow`) as a `p0` program. -/
def acosfSq : CertifiedAcosf := acosfCR0 CR.ArcRow.AcosGen.fn CR.ArcRow.AcosGen.spec CR.ArcRow.AcosGen.cr.theorem_

theorem acosfSq_any (m : Mathri.IR.Mode) : AcosSpec32 (acosfSq.fn.runM m) acosfSq.p :=
  acosSpec32_of_RM (CR.ArcRow.AcosGen.spec m)

/-- The FMA-free `mathri_acosf_cr` as a `p0` program. -/
def acosfNf : CertifiedAcosf := acosfCR0 SqAcosGen.NoFma.fn SqAcosGen.NoFma.spec SqAcosGen.NoFma.cr.theorem_

theorem acosfNf_any (m : Mathri.IR.Mode) : AcosSpec32 (acosfNf.fn.runM m) acosfNf.p :=
  acosSpec32_of_RM (SqAcosGen.NoFma.spec m)

/-! The programs that run `cr` outside round-to-nearest keep their promise in every mode. -/

theorem asinf_p0_any (m : Mathri.IR.Mode) :
    AsinSpec32 (Atan.F32.Inst.asinf_p0.fn.runAlt asinfSq.fn m) 0 :=
  asinf_alt Atan.F32.Inst.asinf_p0 asinfSq asinfSq_any (by decide) m

theorem asinf_p1_any (m : Mathri.IR.Mode) :
    AsinSpec32 (Atan.F32.P1.Inst.asinf_p1.fn.runAlt asinfSq.fn m) 1 :=
  asinf_alt Atan.F32.P1.Inst.asinf_p1 asinfSq asinfSq_any (by decide) m

theorem asinf_p6_any (m : Mathri.IR.Mode) :
    AsinSpec32 (Atan.F32.P6.Inst.asinf_p6.fn.runAlt asinfSq.fn m) 6 :=
  asinf_alt Atan.F32.P6.Inst.asinf_p6 asinfSq asinfSq_any (by decide) m

theorem asinf_p0_nf_any (m : Mathri.IR.Mode) :
    AsinSpec32 (Atan.F32.P0.NoFma.asinf_p0.fn.runAlt asinfNf.fn m) 0 :=
  asinf_alt Atan.F32.P0.NoFma.asinf_p0 asinfNf asinfNf_any (by decide) m

theorem acosf_p0_any (m : Mathri.IR.Mode) :
    AcosSpec32 (Atan.F32.Inst.acosf_p0.fn.runAlt acosfSq.fn m) 0 :=
  acosf_alt Atan.F32.Inst.acosf_p0 acosfSq acosfSq_any (by decide) m

theorem acosf_p1_any (m : Mathri.IR.Mode) :
    AcosSpec32 (Atan.F32.P1.Inst.acosf_p1.fn.runAlt acosfSq.fn m) 1 :=
  acosf_alt Atan.F32.P1.Inst.acosf_p1 acosfSq acosfSq_any (by decide) m

theorem acosf_p0_nf_any (m : Mathri.IR.Mode) :
    AcosSpec32 (Atan.F32.P0.NoFma.acosf_p0.fn.runAlt acosfNf.fn m) 0 :=
  acosf_alt Atan.F32.P0.NoFma.acosf_p0 acosfNf acosfNf_any (by decide) m

theorem asinf_p1_nf_any (m : Mathri.IR.Mode) :
    AsinSpec32 (Atan.F32.P1.NoFma.Inst.asinf_p1.fn.runAlt asinfNf.fn m) 1 :=
  asinf_alt Atan.F32.P1.NoFma.Inst.asinf_p1 asinfNf asinfNf_any (by decide) m

theorem asinf_p6_nf_any (m : Mathri.IR.Mode) :
    AsinSpec32 (Atan.F32.P6.NoFma.Inst.asinf_p6.fn.runAlt asinfNf.fn m) 6 :=
  asinf_alt Atan.F32.P6.NoFma.Inst.asinf_p6 asinfNf asinfNf_any (by decide) m

theorem acosf_p1_nf_any (m : Mathri.IR.Mode) :
    AcosSpec32 (Atan.F32.P1.NoFma.Inst.acosf_p1.fn.runAlt acosfNf.fn m) 1 :=
  acosf_alt Atan.F32.P1.NoFma.Inst.acosf_p1 acosfNf acosfNf_any (by decide) m

theorem acosf_p6_nf_any (m : Mathri.IR.Mode) :
    AcosSpec32 (Atan.F32.P6.NoFma.Inst.acosf_p6.fn.runAlt acosfNf.fn m) 6 :=
  acosf_alt Atan.F32.P6.NoFma.Inst.acosf_p6 acosfNf acosfNf_any (by decide) m

end F32.CrAlt

end Mathri.Atan
