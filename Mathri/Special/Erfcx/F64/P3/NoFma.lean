/-
The FMA-free binary64 `erfcx_p3`: within `8` ulp in every rounding mode
(`Mathri.Special.Erfcx.F64.P3.NoFma.spec`), with no axiom. It is the program of the FMA-free ladder,
and what the FMA ladder's `mathri_erfcx_p3` runs outside round-to-nearest: neither changes the
rounding mode.
-/
module

public import Mathri.Special.Erfcx.F64.P3.Gen
public import Mathri.Special.Erfcx.F64.P3.NoFma.Spec
public import Mathri.Special.Erfcx.Promise
public import Mathri.Promise.Alt64
public import Mathri.Promise.AnyMode64
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Erfcx.F64.P3.NoFma

open Mathri.IR Mathri.F64 Mathri.Special.Erfcx FloatLib.Floats

/-- `mathri_erfcx_p3` without FMA. -/
def p3 : CertifiedErfcx where
  fn := fn
  p := 3
  theorem_ := "Mathri.Special.Erfcx.F64.P3.NoFma.p3"
  sound := by
    have h := spec "mathri_erfcx_p3" .nearest
    have e : (⟨"mathri_erfcx_p3", ncIR⟩ : Fn1D).runM .nearest = fn.run :=
      funext fun x => Fn1D.runM_nearest _ x
    rwa [e] at h

private theorem every (x : Binary64) : alt64Cond wEvery64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wEvery64.toNat = 2 ^ 64 - 1 by rfl]
  omega

/-- A program that in round-to-nearest runs `f`, which keeps the promise, and otherwise `anyFn`. -/
theorem alt_spec {f : Fn1D} (hf : ErfcxSpec64 f.run 3) (m : Mode) :
    ErfcxSpec64 (f.runAlt64 anyFn wEvery64 m) 3 := by
  by_cases hm : m = .nearest
  · have e : f.runAlt64 anyFn wEvery64 m = f.run := funext fun x => by
      unfold Fn1D.runAlt64; exact ite_eq_right (fun h => h.1 hm)
    rwa [e]
  · have e : f.runAlt64 anyFn wEvery64 m = anyFn.runM m := funext fun x => by
      unfold Fn1D.runAlt64; exact ite_eq_left ⟨hm, every x⟩
    rw [e]; exact spec _ m

/-- The entry for `anyModes64NoFma`. -/
def any : AnyMode64 where
  F := Erfcx.erfcx64
  onRun g := fun | .cr => False | .p n => ErfcxSpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Erfcx.ofErfcx p3
  anyMode m := spec "mathri_erfcx_p3" m
  theorem_ := "Mathri.Special.Erfcx.F64.P3.NoFma.spec"

/-- The entry for `Mathri.Registry.altModes64`: the program with FMA outside round-to-nearest. -/
def altFma : AltMode64 where
  F := Erfcx.erfcx64
  onRun g := fun | .cr => False | .p n => ErfcxSpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Erfcx.ofErfcx Erfcx.F64.P3.Gen.p3
  alt := anyFn
  bound := wEvery64
  anyMode m _ := alt_spec Erfcx.F64.P3.Gen.p3.sound m
  theorem_ := "Mathri.Special.Erfcx.F64.P3.NoFma.spec"

end Mathri.Special.Erfcx.F64.P3.NoFma
