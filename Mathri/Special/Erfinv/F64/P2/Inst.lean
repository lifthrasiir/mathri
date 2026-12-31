/-
`mathri_erfinv_p2` and `mathri_erfcinv_p2`: the binary64 `erf⁻¹` and `erfc⁻¹` within 4 ulp in every
rounding mode, with no axiom and no FMA (the same programs in both ladders), by the programs of
`Mathri.Special.Erfinv.F64.AnyMode.Prog` in the caller's mode.

`anyModes64` runs one copy in every mode.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Spec
public import Mathri.Promise.AnyMode64

@[expose] public section

namespace Mathri.Special.Erfinv.F64.P2.Inst

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv Mathri.Special.Erfinv.F64.AnyMode FloatLib.Floats
open Mathri.Special.Erfcinv (ErfcinvSpec64 ErfcinvSpec64CR CertifiedErfcinv)

set_option exponentiation.threshold 2000

/-- `mathri_erfinv_p2`. -/
def erfinv : CertifiedErfinv where
  fn := ⟨"mathri_erfinv_p2", anyInv.body⟩
  p := 2
  theorem_ := "Mathri.Special.Erfinv.F64.P2.Inst.erfinv"
  sound := by
    have h := inv_spec .nearest
    have e : (⟨"mathri_erfinv_p2", anyInv.body⟩ : Fn1D).run = anyInv.runM .nearest :=
      funext fun x => (Fn1D.runM_nearest _ x).symm
    rwa [e]

/-- `mathri_erfcinv_p2`. -/
def erfcinv : CertifiedErfcinv where
  fn := ⟨"mathri_erfcinv_p2", anyCinv.body⟩
  p := 2
  theorem_ := "Mathri.Special.Erfinv.F64.P2.Inst.erfcinv"
  sound := by
    have h := cinv_spec .nearest
    have e : (⟨"mathri_erfcinv_p2", anyCinv.body⟩ : Fn1D).run = anyCinv.runM .nearest :=
      funext fun x => (Fn1D.runM_nearest _ x).symm
    rwa [e]

/-- The entry for `anyModes64`. -/
def erfinvAny : AnyMode64 where
  F := Erfinv.erfinv64
  onRun g := fun | .cr => ErfinvSpec64CR g | .p n => ErfinvSpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Erfinv.ofErfinv erfinv
  anyMode := inv_spec
  theorem_ := "Mathri.Special.Erfinv.F64.AnyMode.inv_spec"

/-- The entry for `anyModes64`. -/
def erfcinvAny : AnyMode64 where
  F := Erfcinv.erfcinv64
  onRun g := fun | .cr => ErfcinvSpec64CR g | .p n => ErfcinvSpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Erfcinv.ofErfcinv erfcinv
  anyMode := cinv_spec
  theorem_ := "Mathri.Special.Erfinv.F64.AnyMode.cinv_spec"

end Mathri.Special.Erfinv.F64.P2.Inst
