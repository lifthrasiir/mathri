/-
The binary64 `erf_cr` with FMA as a MathriIR program (`ecrFIR`) and what it computes in the rounding
mode `m` (`ecrFFn_runM`): the program of `Mathri.Erf.ecrIR` with the kernel `e64KerIRF`
(`Mathri.Erf.e64KerMF`: the head `hddF` and the tails `fma(z, Q(z), c1l)`); the accurate path, the
tiny path and Ziv's test are those of `ecrIR`.
-/
module

public import Mathri.Erf.F64.CR.Fn
public import Mathri.Erf.F64.Fma.Fn
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats
open Mathri.Erf.F64.CR (FastData.zE FastData.Ks AccData.C AccData.D)

/-- The program. -/
def ecrFIR : Exp [.f64] .f64 := ecrG (e64KerIRF F64.Data.words) eaAccBody FastData.zE FastData.Ks

/-- `mathri_erf_cr` with FMA. -/
def ecrFFn : Fn1D := ⟨"mathri_erf_cr", ecrFIR⟩

/-- The program in the mode `m`. -/
noncomputable def ecrFM (m : Mode) : Binary64 → Binary64 :=
  ecrMG (e64KerMF m F64.Data.words) (eaAccR m) FastData.zE FastData.Ks m

section
variable (m : Mode) (pool : Nat → Binary32)

theorem ecrFFn_runM (x : Binary64) : ecrFFn.runM m x = ecrFM m x :=
  ecrG_runM m (fun m pool x => e64KerIRF_evalM m pool F64.Data.words x) _ x

end

/-- **No run fails** of a program whose accurate path fails only on the cell word `0`. -/
theorem ecrFFn_fails (x : Binary64) (h : ecrFFn.fails x = true) :
    (bits64 x &&& 0x7fffffffffffffff#64).toNat < wBig64 ∧
    bits64 x &&& 0x7fffffffffffffff#64 ≠ 0#64
      ∧
      ow (eaN AccData.D (bits64 x).toNat) = 0#64 := by
  obtain ⟨h1, h2, h3⟩ := ecrG_fails _ _ _ (by rfl) _ _ x h
  refine ⟨h1, h2, ?_⟩
  rw [eaAccBody_fails _ x (by rw [← word64_abs_toNat]; exact h1)] at h3
  exact of_decide_eq_true h3

end Mathri.Erf
