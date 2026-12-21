/-
`mathri_erff_cr` with FMA (`Mathri.Erf.erfCRFFn`, the program of `Mathri.Erf.erfCRFn` with Horner's
scheme one FMA per step) in every rounding mode, from the axiom `Mathri.TMD.erff_cell` and the
checks of an instance (`ErfCROKG`): the proof of `Mathri.Erf.F32.CR.Spec` for any Horner scheme with
the bound of `Mathri.Exp10m1.hornerM_err`, which `Mathri.Exp10m1.hornerFM` has
(`Mathri.Erf.hornerFM_HornerErr`).
-/
module

public import Mathri.Erf.F32.CR.Spec
public import Mathri.Erf.F32.FmaFn

@[expose] public section

namespace Mathri.Erf

open Mathri.IR (Mode ExHash)
open Mathri.CellPoly (cpHashOK)
open Mathri.Erf.F32.Data (words)

/-- **`mathri_erff_cr` with FMA in every mode**, from the checks and the axiom's statement. -/
theorem erfCRFFn_spec {X near : List (ℕ × ℕ)} (h : ErfCROKG Mathri.Exp10m1.hornerFM X near)
    (hax : Mathri.TMD.ErffCell near) {H : ExHash} (hH : cpHashOK H X = true) (name : String)
    (m : Mode) : ErfSpec32RM m ((erfCRFFn words X H name).runM m) := by
  rw [show (erfCRFFn words X H name).runM m = erfCRFF m words X from
    funext (erfCRFFn_runM m words hH name)]
  exact erfCRG_spec hornerFM_HornerErr h hax m

end Mathri.Erf
