/-
`atanpif`, `asinpif` and `acospif` correctly rounded in every mode are faithful in every mode: the
`cr` programs (`Mathri.Atanpi.F32.CR.Gen`, `AsinGen`, `AcosGen`) as `p0` programs proved in every
mode (`AtanpiSpec32` at `0`). They are what the `_pN` tiers (`Mathri.Atanpi.F32.P3.Inst`, …) run
outside round-to-nearest (`MATHRI_RM_ALT`, `Mathri.Registry.altModes32`), as the tiers of
`asinf` and
`acosf` run their `cr` (`Mathri.Atan.F32.CrAlt`).
-/
module

public import Mathri.Atanpi.Promise
public import Mathri.Atanpi.F32.CR.Gen
public import Mathri.Atanpi.F32.CR.AsinGen
public import Mathri.Atanpi.F32.CR.AcosGen
public import Mathri.Atanpi.F32.CR.Row.Gen
public import Mathri.Atanpi.F32.CR.ArcRow.AsinGen
public import Mathri.Atanpi.F32.CR.ArcRow.AcosGen
import Mathri.F32.RoundUlp
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F32 FloatLib.Floats

/-- The promise of `mathri_atanpif_<acc>`, of the function a program computes. -/
def atanpifOn (g : Binary32 → Binary32) : Acc → Prop
  | .cr => AtanpiSpec32CR g
  | .p n => AtanpiSpec32 g n

/-- A faithful program of `atanpif` proved in every rounding mode. -/
def anyAtanpif (c : CertifiedAtanpif) (h : ∀ m : IR.Mode, AtanpiSpec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨atanpif, atanpifOn, fun _ a => by cases a <;> exact Iff.rfl, ofAtanpif c, h, thm⟩

/-- The promise of `mathri_asinpif_<acc>`, of the function a program computes. -/
def asinpifOn (g : Binary32 → Binary32) : Acc → Prop
  | .cr => AsinpiSpec32CR g
  | .p n => AsinpiSpec32 g n

def anyAsinpif (c : CertifiedAsinpif) (h : ∀ m : IR.Mode, AsinpiSpec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨asinpif, asinpifOn, fun _ a => by cases a <;> exact Iff.rfl, ofAsinpif c, h, thm⟩

/-- The promise of `mathri_acospif_<acc>`, of the function a program computes. -/
def acospifOn (g : Binary32 → Binary32) : Acc → Prop
  | .cr => AcospiSpec32CR g
  | .p n => AcospiSpec32 g n

def anyAcospif (c : CertifiedAcospif) (h : ∀ m : IR.Mode, AcospiSpec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨acospif, acospifOn, fun _ a => by cases a <;> exact Iff.rfl, ofAcospif c, h, thm⟩

/-- `c` in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode when `c0` keeps
its own, at least as strong, in every mode. -/
theorem atanpif_alt (c c0 : CertifiedAtanpif)
    (h0 : ∀ m : IR.Mode, AtanpiSpec32 (c0.fn.runM m) c0.p) (hp : c0.p ≤ c.p) (m : IR.Mode) :
    AtanpiSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx => F32.close_mono ((h0 m).1 x hx) hp, (h0 m).2⟩

theorem asinpif_alt (c c0 : CertifiedAsinpif)
    (h0 : ∀ m : IR.Mode, AsinpiSpec32 (c0.fn.runM m) c0.p) (hp : c0.p ≤ c.p) (m : IR.Mode) :
    AsinpiSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx h1 => F32.close_mono ((h0 m).1 x hx h1) hp, (h0 m).2⟩

theorem acospif_alt (c c0 : CertifiedAcospif)
    (h0 : ∀ m : IR.Mode, AcospiSpec32 (c0.fn.runM m) c0.p) (hp : c0.p ≤ c.p) (m : IR.Mode) :
    AcospiSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx h1 => F32.close_mono ((h0 m).1 x hx h1) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altAtanpif (c c0 : CertifiedAtanpif) (h0 : ∀ m : IR.Mode, AtanpiSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String) (h : ∀ m : IR.Mode, AtanpiSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) :
    AltMode32 :=
  ⟨atanpif, atanpifOn, fun _ a => by cases a <;> exact Iff.rfl, ofAtanpif c,
    anyAtanpif c0 h0 thm0, h, thm⟩

def altAsinpif (c c0 : CertifiedAsinpif) (h0 : ∀ m : IR.Mode, AsinpiSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String) (h : ∀ m : IR.Mode, AsinpiSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) :
    AltMode32 :=
  ⟨asinpif, asinpifOn, fun _ a => by cases a <;> exact Iff.rfl, ofAsinpif c,
    anyAsinpif c0 h0 thm0, h, thm⟩

def altAcospif (c c0 : CertifiedAcospif) (h0 : ∀ m : IR.Mode, AcospiSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String) (h : ∀ m : IR.Mode, AcospiSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) :
    AltMode32 :=
  ⟨acospif, acospifOn, fun _ a => by cases a <;> exact Iff.rfl, ofAcospif c,
    anyAcospif c0 h0 thm0, h, thm⟩

/-! ## Correctly rounded in a mode is faithful -/

private theorem ulp_zero_nonneg : 0 ≤ ulp (0 : ℝ) := by
  obtain ⟨c, -, hc, -⟩ := ulp_spec (0 : ℝ)
  rw [hc]; exact (two_zpow_pos c).le

theorem atanpiSpec32_of_RM {m : IR.Mode} {f : Binary32 → Binary32} (h : AtanpiSpec32RM m f) :
    AtanpiSpec32 f 0 := by
  refine ⟨fun x hx => ?_, h.2⟩
  by_cases h0 : val x = 0
  · rw [h.2.2.2.2 x hx h0, h0]
    refine ⟨hx, ?_⟩
    simp only [atanpiR, Real.arctan_zero, zero_div, sub_self, abs_zero, zpow_zero, one_mul]
    exact ulp_zero_nonneg
  obtain ⟨hf, he⟩ := (h.1 x hx h0).err_ulp ((atanpiR_le_half _).trans (by norm_num))
  exact ⟨hf, by rw [zpow_zero, one_mul]; exact he⟩

theorem asinpiSpec32_of_RM {m : IR.Mode} {f : Binary32 → Binary32} (h : AsinpiSpec32RM m f) :
    AsinpiSpec32 f 0 := by
  refine ⟨fun x hx h1 => ?_, h.2⟩
  by_cases h0 : val x = 0
  · rw [h.2.2.1 x hx h0, h0]
    refine ⟨hx, ?_⟩
    simp only [asinpiR, Real.arcsin_zero, zero_div, sub_self, abs_zero, zpow_zero, one_mul]
    exact ulp_zero_nonneg
  obtain ⟨hf, he⟩ := (h.1 x hx h1 h0).err_ulp ((asinpiR_le_half _).trans (by norm_num))
  exact ⟨hf, by rw [zpow_zero, one_mul]; exact he⟩

theorem acospiSpec32_of_RM {m : IR.Mode} {f : Binary32 → Binary32} (h : AcospiSpec32RM m f) :
    AcospiSpec32 f 0 := by
  refine ⟨fun x hx h1 => ?_, h.2⟩
  have hb : |acospiR (val x)| ≤ 4 := by
    unfold acospiR
    rw [abs_div, abs_of_nonneg (Real.arccos_nonneg _), abs_of_pos Real.pi_pos,
      div_le_iff₀ Real.pi_pos]
    nlinarith only [Real.arccos_le_pi (val x), Real.pi_pos]
  obtain ⟨hf, he⟩ := (h.1 x hx h1).err_ulp hb
  exact ⟨hf, by rw [zpow_zero, one_mul]; exact he⟩

/-- A program correctly rounded in every mode, as a `p0` program (`thm`: the theorem of the `cr`
program, so that the printer finds it among the correctly rounded ones). -/
def atanpifCR0 (fn : IR.Fn1) (h : ∀ m : IR.Mode, AtanpiSpec32RM m (fn.runM m)) (thm : String) :
    CertifiedAtanpif where
  fn := fn
  p := 0
  theorem_ := thm
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ atanpiSpec32_of_RM (h .nearest)

def asinpifCR0 (fn : IR.Fn1) (h : ∀ m : IR.Mode, AsinpiSpec32RM m (fn.runM m)) (thm : String) :
    CertifiedAsinpif where
  fn := fn
  p := 0
  theorem_ := thm
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ asinpiSpec32_of_RM (h .nearest)

def acospifCR0 (fn : IR.Fn1) (h : ∀ m : IR.Mode, AcospiSpec32RM m (fn.runM m)) (thm : String) :
    CertifiedAcospif where
  fn := fn
  p := 0
  theorem_ := thm
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ acospiSpec32_of_RM (h .nearest)

/-- `mathri_atanpif_cr` as a `p0` program. -/
def atanpifCr : CertifiedAtanpif :=
  atanpifCR0 F32.CR.Gen.fn F32.CR.Gen.spec F32.CR.Gen.cr.theorem_

theorem atanpifCr_any (m : IR.Mode) : AtanpiSpec32 (atanpifCr.fn.runM m) atanpifCr.p :=
  atanpiSpec32_of_RM (F32.CR.Gen.spec m)

def asinpifCr : CertifiedAsinpif :=
  asinpifCR0 F32.CR.AsinGen.fn F32.CR.AsinGen.spec F32.CR.AsinGen.cr.theorem_

theorem asinpifCr_any (m : IR.Mode) : AsinpiSpec32 (asinpifCr.fn.runM m) asinpifCr.p :=
  asinpiSpec32_of_RM (F32.CR.AsinGen.spec m)

def acospifCr : CertifiedAcospif :=
  acospifCR0 F32.CR.AcosGen.fn F32.CR.AcosGen.spec F32.CR.AcosGen.cr.theorem_

theorem acospifCr_any (m : IR.Mode) : AcospiSpec32 (acospifCr.fn.runM m) acospifCr.p :=
  acospiSpec32_of_RM (F32.CR.AcosGen.spec m)

/-! The programs with FMA, which the tiers with FMA run. -/

def atanpifCrFma : CertifiedAtanpif :=
  atanpifCR0 F32.CR.Row.Gen.fn F32.CR.Row.Gen.spec F32.CR.Row.Gen.cr.theorem_

theorem atanpifCrFma_any (m : IR.Mode) : AtanpiSpec32 (atanpifCrFma.fn.runM m) atanpifCrFma.p :=
  atanpiSpec32_of_RM (F32.CR.Row.Gen.spec m)

def asinpifCrFma : CertifiedAsinpif :=
  asinpifCR0 F32.CR.ArcRow.AsinGen.fn F32.CR.ArcRow.AsinGen.spec F32.CR.ArcRow.AsinGen.cr.theorem_

theorem asinpifCrFma_any (m : IR.Mode) : AsinpiSpec32 (asinpifCrFma.fn.runM m) asinpifCrFma.p :=
  asinpiSpec32_of_RM (F32.CR.ArcRow.AsinGen.spec m)

def acospifCrFma : CertifiedAcospif :=
  acospifCR0 F32.CR.ArcRow.AcosGen.fn F32.CR.ArcRow.AcosGen.spec F32.CR.ArcRow.AcosGen.cr.theorem_

theorem acospifCrFma_any (m : IR.Mode) : AcospiSpec32 (acospifCrFma.fn.runM m) acospifCrFma.p :=
  acospiSpec32_of_RM (F32.CR.ArcRow.AcosGen.spec m)

end Mathri.Atanpi
