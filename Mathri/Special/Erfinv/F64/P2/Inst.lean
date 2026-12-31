/-
`mathri_erfinv_p2` and `mathri_erfcinv_p2`: the binary64 `erf⁻¹` and `erfc⁻¹` within 4 ulp, with no axiom, with FMA
or without (`nf`), on the table of `Mathri.Special.Erfinv.F64.Row.Fn`.

`Mathri.Registry.altModes64` runs the programs of every rounding mode (`Mathri.Special.Erfinv.F64.AnyMode.Prog`)
outside round-to-nearest on every input, so that no rounding mode is set.
-/
module

public import Mathri.Special.Erfinv.F64.Row.Prog
public import Mathri.Special.Erfinv.F64.AnyMode.Spec
public import Mathri.Special.Erfinv.Promise
public import Mathri.Special.Erfcinv.Promise
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Special.Erfinv.F64.P2.Inst

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv Mathri.Special.Erfinv.F64.AnyMode FloatLib.Floats
open Mathri.Special.Erfcinv (ErfcinvSpec64 ErfcinvSpec64CR CertifiedErfcinv)

/-- `mathri_erfinv_p2`. -/
def erfinv (nf : Bool) : CertifiedErfinv where
  fn := ⟨"mathri_erfinv_p2", Row.erfP nf⟩
  p := 2
  theorem_ := s!"Mathri.Special.Erfinv.F64.P2.Inst.erfinv {nf}"
  sound := Row.erfP_spec nf _

/-- `mathri_erfcinv_p2`. -/
def erfcinv (nf : Bool) : CertifiedErfcinv where
  fn := ⟨"mathri_erfcinv_p2", Row.erfcP nf⟩
  p := 2
  theorem_ := s!"Mathri.Special.Erfinv.F64.P2.Inst.erfcinv {nf}"
  sound := Row.erfcP_spec nf _

/-- The entries for `Mathri.Registry.altModes64` and `altModes64NoFma`. -/
def erfinvAlt (nf : Bool) : AltMode64 where
  F := Erfinv.erfinv64
  onRun g := fun | .cr => ErfinvSpec64CR g | .p n => ErfinvSpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Erfinv.ofErfinv (erfinv nf)
  alt := anyInv
  bound := wEvery64
  anyMode m _ := by
    change ErfinvSpec64 ((erfinv nf).fn.runAlt64 anyInv wEvery64 m) 2
    by_cases hm : m = .nearest
    · rw [hm, runAlt64_wEvery64_nearest]; exact (erfinv nf).sound
    · rw [runAlt64_wEvery64 _ _ _ hm]; exact inv_spec m
  theorem_ := "Mathri.Special.Erfinv.F64.AnyMode.inv_spec"

def erfcinvAlt (nf : Bool) : AltMode64 where
  F := Erfcinv.erfcinv64
  onRun g := fun | .cr => ErfcinvSpec64CR g | .p n => ErfcinvSpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Erfcinv.ofErfcinv (erfcinv nf)
  alt := anyCinv
  bound := wEvery64
  anyMode m _ := by
    change ErfcinvSpec64 ((erfcinv nf).fn.runAlt64 anyCinv wEvery64 m) 2
    by_cases hm : m = .nearest
    · rw [hm, runAlt64_wEvery64_nearest]; exact (erfcinv nf).sound
    · rw [runAlt64_wEvery64 _ _ _ hm]; exact cinv_spec m
  theorem_ := "Mathri.Special.Erfinv.F64.AnyMode.cinv_spec"

end Mathri.Special.Erfinv.F64.P2.Inst
