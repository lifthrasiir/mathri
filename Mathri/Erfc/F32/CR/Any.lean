/-
`mathri_erfcf_cr`, with and without FMA, as a program within `2^0` ulp of `erfc x` in every
rounding mode (`certified0`, `certified0Fma`, `any`, `anyFma`): the program the `_pN` tiers of
`erfcf` run outside round-to-nearest (`Mathri.Erfc.altErfcf`).
-/
module

public import Mathri.Erfc.F32.CR.Estrin.Gen
public import Mathri.Erfc.F32.CR.Estrin.NoFma
public import Mathri.Erfc.Promise
import Mathri.F32.RoundUlp
import Mathri.F32.Decode
import Mathri.F32.Grid
import Mathri.Erfc.F32.CR.Spec

@[expose] public section

namespace Mathri.Erfc.F32.CR.Any

open Mathri.F32 FloatLib.Floats FloatLib.Numerics

/-- A rounding of `erfc x` in any mode is within an ulp of it; the zeros stay. -/
private theorem close_of_rm {m : Mathri.IR.Mode} {f : Binary32 → Binary32}
    (h : ErfcSpec32RM m f) : ErfcSpec32 f 0 := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => ?_, h2⟩
  by_cases h0 : val x = 0
  · have hf := h2.2.2.2 x hx h0
    obtain ⟨o1, ov⟩ := of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
    have e : erfc (val x) = 1 := by rw [h0]; unfold erfc; rw [erf_zero]; ring
    rw [hf, e]
    refine ⟨o1, ?_⟩
    unfold Mathri.Erfc.one32 at *
    rw [ov]; simp only [Rat.cast_one, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (le_trans (by positivity) (ulp_ge _))
  · have hp := erfc_pos (val x)
    have hl := erfc_lt_two (val x)
    obtain ⟨hf, hb⟩ := (h1 x hx h0).err_ulp (by rw [abs_of_pos hp]; linarith only [hl])
    exact ⟨hf, by rw [zpow_zero, one_mul]; exact hb⟩

/-- `mathri_erfcf_cr` without FMA, with the promise `p0` that it keeps in every mode (`theorem_`:
the one of the `cr` program, so that the printer finds it among the correctly rounded ones). -/
def certified0 : CertifiedErfcf where
  fn := Estrin.NoFma.fn
  p := 0
  theorem_ := "Mathri.Erfc.F32.CR.Estrin.NoFma.cr"
  sound := erfcfPromise_weaken (a := .cr) (b := .p 0) Estrin.NoFma.cr.sound (by decide)

/-- **`mathri_erfcf_cr` is within one ulp of `erfc x` in every mode.** -/
theorem any (m : Mathri.IR.Mode) : ErfcSpec32 (certified0.fn.runM m) 0 :=
  close_of_rm (Estrin.NoFma.spec m)

/-- `mathri_erfcf_cr` with FMA, with the promise `p0` that it keeps in every mode. -/
def certified0Fma : CertifiedErfcf where
  fn := Estrin.Gen.fn
  p := 0
  theorem_ := "Mathri.Erfc.F32.CR.Estrin.Gen.cr"
  sound := erfcfPromise_weaken (a := .cr) (b := .p 0) Estrin.Gen.cr.sound (by decide)

/-- **`mathri_erfcf_cr` with FMA is within one ulp of `erfc x` in every mode.** -/
theorem anyFma (m : Mathri.IR.Mode) : ErfcSpec32 (certified0Fma.fn.runM m) 0 :=
  close_of_rm (Estrin.Gen.spec m)

end Mathri.Erfc.F32.CR.Any
