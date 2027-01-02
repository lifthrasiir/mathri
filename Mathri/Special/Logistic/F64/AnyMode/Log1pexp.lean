/-
`mathri_log1pexp_p2` outside round-to-nearest (`Mathri.AltMode64`): the program of
`Mathri.Special.Logistic.sp64` on the `e^x` and `log(1 + x)` of the caller's mode (without FMA,
faithful on every input), in the caller's mode on every input, within 4 ulp and without an axiom.
-/
module

public import Mathri.Special.Logistic.F64.P2.Inst
public import Mathri.Special.Logistic.Promise
public import Mathri.Promise.Alt64
public import Mathri.Exp.F64.AnyMode.NoFma.Inst
public import Mathri.Log1p.F64.AnyMode.NoFma.Inst
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Logistic.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.Logistic FloatLib.Floats

set_option maxRecDepth 20000

/-- `e^x` of the caller's mode. -/
def spExp : Fn1D := Mathri.Exp.F64.AnyMode.NoFma.Inst.wide "exp_any_nf_wide"

/-- `log(1 + x)` of the caller's mode. -/
def spLog1p : Fn1D := Mathri.Log1p.F64.AnyMode.NoFma.Inst.any "log1p_any_nf"

/-- `sp64` on `E` and `L`, in the context `[x]`. -/
def spAnyIR (E L : Fn1D) : Exp [.f64] .f64 :=
  .note (.rem "log(1 + e^x): e^x below -40, x from 40 up.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.ite (.expect (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
      true)
    (.ite (.lt64 (v# 1) (.f64 w40))
      (.ite (.lt64 (v# 1) (.f64 wM40)) (callF "log1pexp_exp_any" E (v# 1))
        (callF "log1pexp_log1p_any" L (callF "log1pexp_exp_any" E (v# 1))))
      (v# 1))
  (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64)) (v# 1)
  (.ite (.eq (v# 0) (.word 0xfff0000000000000#64)) (.f64 0)
    (.ofBits64 (.word 0x7ff8000000000000#64)))))

/-- The program of `mathri_log1pexp_p2` outside round-to-nearest. -/
def spAnyFn : Fn1D := ⟨"mathri_log1pexp_p2_any", spAnyIR spExp spLog1p⟩

theorem spAnyIR_runM (E L : Fn1D) (name : String) (m : Mode) :
    (Fn1D.mk name (spAnyIR E L)).runM m = sp64 (E.runM m) (L.runM m) := by
  funext x
  simp only [spAnyIR, Fn1D.runM, callF, Exp.evalM, Env.get]
  rfl

private theorem spEvery (x : Binary64) : alt64Cond wEvery64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wEvery64.toNat = 2 ^ 64 - 1 by rfl]
  omega

/-- A program right in round-to-nearest is right in every mode with `spAnyFn` outside it. -/
theorem spAlt_spec {fn : Fn1D} (hf : Spec64 DomAll Mathri.Special.Logistic.log1pexp Log1pexpEnds64 fn.run 2)
    (m : Mode) (hm : m.InC) : Spec64 DomAll Mathri.Special.Logistic.log1pexp Log1pexpEnds64
      (fn.runAlt64 spAnyFn wEvery64 m) 2 := by
  by_cases hn : m = .nearest
  · have e : fn.runAlt64 spAnyFn wEvery64 m = fn.run :=
      funext fun x => by unfold Fn1D.runAlt64; exact ite_eq_right (fun h => h.1 hn)
    rw [e]; exact hf
  have hd := hm.resolve_left hn
  have e : fn.runAlt64 spAnyFn wEvery64 m = sp64 (spExp.runM m) (spLog1p.runM m) := by
    rw [← spAnyIR_runM spExp spLog1p "mathri_log1pexp_p2_any" m]
    funext x
    unfold Fn1D.runAlt64
    rw [ite_eq_left ⟨hn, spEvery x⟩]
    rfl
  rw [e]
  exact sp64_spec (Mathri.Exp.F64.AnyMode.NoFma.Inst.wide_spec "exp_any_nf_wide" m hd)
    (Mathri.Log1p.F64.AnyMode.NoFma.Inst.any_spec "log1p_any_nf" hd)

/-- The entry for `Mathri.Registry.altModes64NoFma`: outside the program without FMA. -/
def log1pexp : AltMode64 where
  F := log1pexp64
  onRun g := fun | .cr => False | .p n => Spec64 DomAll Mathri.Special.Logistic.log1pexp Log1pexpEnds64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofLog1pexp P2.Inst.log1pexp_p2
  alt := spAnyFn
  bound := wEvery64
  anyMode := spAlt_spec P2.Inst.log1pexp_p2.sound
  theorem_ := "Mathri.Special.Logistic.F64.AnyMode.log1pexp"

/-- The entry for `Mathri.Registry.altModes64`: outside the program with FMA. -/
def log1pexpFma : AltMode64 where
  F := log1pexp64
  onRun g := fun | .cr => False | .p n => Spec64 DomAll Mathri.Special.Logistic.log1pexp Log1pexpEnds64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofLog1pexp P2.Inst.log1pexp_p2Fma
  alt := spAnyFn
  bound := wEvery64
  anyMode := spAlt_spec P2.Inst.log1pexp_p2Fma.sound
  theorem_ := "Mathri.Special.Logistic.F64.AnyMode.log1pexpFma"

end Mathri.Special.Logistic.F64.AnyMode
