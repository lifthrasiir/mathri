/-
`mathri_asinf_p1`, `mathri_acosf_p1` and `mathri_atanf_p1`: binary32 `asin`, `acos` and `atan`
within 2 ulp on every input, in binary32 arithmetic with FMA (`Mathri.Atan.F32.P1.Fn`), with no
axiom. Outside round-to-nearest they run `mathri_asinf_p0_any`, `mathri_acosf_p0_any` and
`mathri_atanf_p0`, faithful in every mode (`…_p1_any`).
-/
module

public import Mathri.Atan.F32.P1.AtanSpec
public import Mathri.Atan.F32.P1.Alt
public import Mathri.Atan.F32.Inst
public import Mathri.Atan.F32.P0.Inst

@[expose] public section

namespace Mathri.Atan.F32.P1.Inst

open Mathri.Atan Mathri.Atan.P1

theorem asinf_spec : AsinSpec32 P1.asinfG 1 :=
  P1.asinfG_spec fun _ hx h1 h12 => asinK_spec hx h1 h12
theorem acosf_spec : AcosSpec32 P1.acosfG 1 :=
  P1.acosfG_spec fun _ hx h1 => acosK_spec hx h1
theorem atanf_spec : AtanSpec32 P1.atanfG 1 :=
  P1.atanfG_spec fun _ hx h12 => atanK_spec hx h12

def asinf_p1 : CertifiedAsinf where
  fn := P1.asinfFn "mathri_asinf_p1"
  p := 1
  theorem_ := "Mathri.Atan.F32.P1.Inst.asinf_p1"
  sound := by
    rw [show (P1.asinfFn _).run = P1.asinfG from funext (P1.asinfFn_run _)]; exact asinf_spec

def acosf_p1 : CertifiedAcosf where
  fn := P1.acosfFn "mathri_acosf_p1"
  p := 1
  theorem_ := "Mathri.Atan.F32.P1.Inst.acosf_p1"
  sound := by
    rw [show (P1.acosfFn _).run = P1.acosfG from funext (P1.acosfFn_run _)]; exact acosf_spec

def atanf_p1 : CertifiedAtanf where
  fn := P1.atanfFn "mathri_atanf_p1"
  p := 1
  theorem_ := "Mathri.Atan.F32.P1.Inst.atanf_p1"
  sound := by
    rw [show (P1.atanfFn _).run = P1.atanfG from funext (P1.atanfFn_run _)]; exact atanf_spec

/-- `asinf_p1`, with `mathri_asinf_p0_any` outside round-to-nearest, keeps its promise in every
mode. -/
theorem asinf_p1_any (m : Mathri.IR.Mode) :
    AsinSpec32 (asinf_p1.fn.runAlt Atan.F32.Inst.asinf_p0w.fn m) 1 :=
  asinf_alt asinf_p1 Atan.F32.Inst.asinf_p0w Atan.F32.Inst.asinf_p0w_any (by decide) m

theorem acosf_p1_any (m : Mathri.IR.Mode) :
    AcosSpec32 (acosf_p1.fn.runAlt Atan.F32.Inst.acosf_p0w.fn m) 1 :=
  acosf_alt acosf_p1 Atan.F32.Inst.acosf_p0w Atan.F32.Inst.acosf_p0w_any (by decide) m

theorem atanf_p1_any (m : Mathri.IR.Mode) :
    AtanSpec32 (atanf_p1.fn.runAlt Atan.F32.P0.Inst.atanf_p0.fn m) 1 :=
  atanf_alt atanf_p1 Atan.F32.P0.Inst.atanf_p0 Atan.F32.P0.Inst.atanf_p0_any (by decide) m

end Mathri.Atan.F32.P1.Inst
