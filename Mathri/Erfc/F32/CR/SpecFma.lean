/-
`mathri_erfcf_cr` with FMA (`Mathri.Erfc.erfcCRFFn`, the program of `Mathri.Erfc.erfcCRFn` with one
FMA per step in Horner's scheme and in the last step of `e^X`) in every rounding mode, from the
axiom `Mathri.TMD.erfcf_cell` and the checks of an instance (`ErfcCROKG`): the proof of
`Mathri.Erfc.F32.CR.Spec` for any Horner scheme and `e^X` with the bounds of the FMA-free ones,
which `Mathri.Exp10m1.hornerFM` (`Mathri.Erf.hornerFM_HornerErr`) and `Mathri.Erfc.expEF`
(`expEF_spec`) have.
-/
module

public import Mathri.Erfc.F32.CR.Spec
public import Mathri.Erfc.F32.FmaFn
import Mathri.Erf.F32.HornerFma

@[expose] public section

namespace Mathri.Erfc

open FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode ExHash)
open Mathri.CellPoly (cpHashOK)
open Mathri.Erfc.F32.Data (words)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

/-- **`mathri_erfcf_cr` with FMA in every mode**, from the checks and the axiom's statement. -/
theorem erfcCRFFn_spec {X near : List (ℕ × ℕ)}
    (h : ErfcCROKG Mathri.Exp10m1.hornerFM expEF X near) (hax : Mathri.TMD.ErfcfCell near)
    {H : ExHash} (hH : cpHashOK H X = true) (name : String) (m : Mode) :
    ErfcSpec32RM m ((erfcCRFFn Erf.F32.Data.words T512 words X H name).runM m) := by
  rw [show (erfcCRFFn Erf.F32.Data.words T512 words X H name).runM m =
      erfcCRFF m Erf.F32.Data.words T512 words X from
    funext (erfcCRFFn_runM m Erf.F32.Data.words T512 words hH name)]
  exact erfcCRG_spec Erf.hornerFM_HornerErr (fun m _ hx hxa => expEF_spec tab512OK m hx hxa)
    h hax m

/-- **The directed modes** with FMA, as `Mathri.CRMode32` states them: every finite input, `±0`
included. -/
theorem erfcCRFFn_isRound {X near : List (ℕ × ℕ)}
    (h : ErfcCROKG Mathri.Exp10m1.hornerFM expEF X near) (hax : Mathri.TMD.ErfcfCell near)
    {H : ExHash} (hH : cpHashOK H X = true) (name : String) (m : Mode) (x : Binary32)
    (hx : F32.Fin32 x) :
    F32.IsRound m (erfc (F32.val x))
      ((erfcCRFFn Erf.F32.Data.words T512 words X H name).runM m x) :=
  isRound_of_spec (erfcCRFFn_spec h hax hH name m) x hx

end Mathri.Erfc
