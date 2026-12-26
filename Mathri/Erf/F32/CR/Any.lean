/-
`mathri_erff_cr`, with and without FMA, as a program within `2^0` ulp of `erf x` in every
rounding mode (`certified0`, `certified0Fma`, `any`, `anyFma`): the program the `_pN` tiers of
`erff` run outside round-to-nearest (`Mathri.Erf.altErff`), faster there than the `p0` program.
-/
module

public import Mathri.Erf.F32.CR.Estrin.Gen
public import Mathri.Erf.F32.CR.Estrin.NoFma
public import Mathri.Erf.Promise
import Mathri.F32.RoundUlp
import Mathri.F32.Grid
import Mathri.Erf.F32.CR.Spec

@[expose] public section

namespace Mathri.Erf.F32.CR.Any

open Mathri.F32 FloatLib.Floats FloatLib.Numerics

/-- A rounding of `erf x` in any mode is within an ulp of it; the zeros stay. -/
private theorem close_of_rm {m : Mathri.IR.Mode} {f : Binary32 → Binary32}
    (h : ErfSpec32RM m f) : ErfSpec32 f 0 := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => ?_, h2⟩
  by_cases h0 : val x = 0
  · have hf := h2.2.2.2 x hx h0
    rw [hf, h0, erf_zero, sub_zero, abs_zero]
    exact ⟨hx, mul_nonneg (by positivity) (le_trans (by positivity) (ulp_ge _))⟩
  · have hF1 : |erf (val x)| < 1 := by rw [← erf_abs]; exact erf_lt_one _
    obtain ⟨hf, hb⟩ := (h1 x hx h0).err_ulp (by linarith only [hF1])
    exact ⟨hf, by rw [zpow_zero, one_mul]; exact hb⟩

/-- `mathri_erff_cr` without FMA, with the promise `p0` that it keeps in every mode (`theorem_`:
the one of the `cr` program, so that the printer finds it among the correctly rounded ones). -/
def certified0 : CertifiedErff where
  fn := Estrin.NoFma.fn
  p := 0
  theorem_ := "Mathri.Erf.F32.CR.Estrin.NoFma.cr"
  sound := erffPromise_weaken (a := .cr) (b := .p 0) Estrin.NoFma.cr.sound (by decide)

/-- **`mathri_erff_cr` is within one ulp of `erf x` in every mode.** -/
theorem any (m : Mathri.IR.Mode) : ErfSpec32 (certified0.fn.runM m) 0 :=
  close_of_rm (Estrin.NoFma.spec m)

/-- `mathri_erff_cr` with FMA, with the promise `p0` that it keeps in every mode. -/
def certified0Fma : CertifiedErff where
  fn := Estrin.Gen.fn
  p := 0
  theorem_ := "Mathri.Erf.F32.CR.Estrin.Gen.cr"
  sound := erffPromise_weaken (a := .cr) (b := .p 0) Estrin.Gen.cr.sound (by decide)

/-- **`mathri_erff_cr` with FMA is within one ulp of `erf x` in every mode.** -/
theorem anyFma (m : Mathri.IR.Mode) : ErfSpec32 (certified0Fma.fn.runM m) 0 :=
  close_of_rm (Estrin.Gen.spec m)

end Mathri.Erf.F32.CR.Any
