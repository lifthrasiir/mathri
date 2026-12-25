/-
`mathri_asinhf_p2`, `mathri_acoshf_p2` and `mathri_atanhf_p2`: within `2^2` ulp in
round-to-nearest with no axiom, in binary32 arithmetic with FMA, with `<f>_p0` on the other inputs:
`asinhf` and `acoshf` on the kernel of `logf_p1` (`Mathri.Asinh.F32.P2.Fn`, its data `PE`), `atanhf` on
the half-angle kernel (`Mathri.Asinh.F32.HalfFn`), with no table. Outside round-to-nearest they run
`<f>_p0` (`MATHRI_RM_ALT`, `<f>_p2_any`), faithful in every mode.
-/
module

public import Mathri.Asinh.F32.HalfSpec
public import Mathri.Asinh.F32.P2.Spec
public import Mathri.Asinh.F32.P0.Inst
public import Mathri.Asinh.Promise
public import Mathri.Log2.F32.P1.Data

@[expose] public section

namespace Mathri.Asinh

/-! ## Run as another program outside round-to-nearest (candidates for `Mathri.Asinh.Promise`) -/

theorem asinhf_alt (c c0 : CertifiedAsinhf) (h0 : ∀ m : IR.Mode, AsinhSpec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : AsinhSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx => F32.close_mono ((h0 m).1 x hx) hp, (h0 m).2⟩

def altAsinhf (c c0 : CertifiedAsinhf) (h0 : ∀ m : IR.Mode, AsinhSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, AsinhSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) : AltMode32 :=
  ⟨asinhf, asinhfOn, fun _ a => by cases a <;> exact Iff.rfl, ofAsinhf c, anyAsinhf c0 h0 thm0, h,
    thm⟩

theorem acoshf_alt (c c0 : CertifiedAcoshf) (h0 : ∀ m : IR.Mode, AcoshSpec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : AcoshSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx h1 => F32.close_mono ((h0 m).1 x hx h1) hp, (h0 m).2⟩

def altAcoshf (c c0 : CertifiedAcoshf) (h0 : ∀ m : IR.Mode, AcoshSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, AcoshSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) : AltMode32 :=
  ⟨acoshf, acoshfOn, fun _ a => by cases a <;> exact Iff.rfl, ofAcoshf c, anyAcoshf c0 h0 thm0, h,
    thm⟩

theorem atanhf_alt (c c0 : CertifiedAtanhf) (h0 : ∀ m : IR.Mode, AtanhSpec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : AtanhSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx h1 => F32.close_mono ((h0 m).1 x hx h1) hp, (h0 m).2⟩

def altAtanhf (c c0 : CertifiedAtanhf) (h0 : ∀ m : IR.Mode, AtanhSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, AtanhSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) : AltMode32 :=
  ⟨atanhf, atanhfOn, fun _ a => by cases a <;> exact Iff.rfl, ofAtanhf c, anyAtanhf c0 h0 thm0, h,
    thm⟩

end Mathri.Asinh

namespace Mathri.Asinh.F32.P2.Inst

open Mathri.Asinh Mathri.Asinh.F32.P0.Inst
open Mathri.Log2.F32.P1.Data (PE instE)

def asinhf_p2 : CertifiedAsinhf where
  fn := a2AsinhFn PE asinhf_p0.fn.body "mathri_asinhf_p2"
  p := 2
  theorem_ := "Mathri.Asinh.F32.P2.Inst.asinhf_p2"
  sound := a2AsinhFn_spec instE asinhf_p0.sound _

/-- `asinhf_p2` in every rounding mode: `asinhf_p0` outside round-to-nearest. -/
theorem asinhf_p2_any (m : IR.Mode) : AsinhSpec32 (asinhf_p2.fn.runAlt asinhf_p0.fn m) 2 :=
  asinhf_alt _ _ asinhf_p0_any (by decide) m

def acoshf_p2 : CertifiedAcoshf where
  fn := a2AcoshFn PE acoshf_p0.fn.body "mathri_acoshf_p2"
  p := 2
  theorem_ := "Mathri.Asinh.F32.P2.Inst.acoshf_p2"
  sound := a2AcoshFn_spec instE acoshf_p0.sound _

/-- `acoshf_p2` in every rounding mode: `acoshf_p0` outside round-to-nearest. -/
theorem acoshf_p2_any (m : IR.Mode) : AcoshSpec32 (acoshf_p2.fn.runAlt acoshf_p0.fn m) 2 :=
  acoshf_alt _ _ acoshf_p0_any (by decide) m

theorem bound : 101 / 100 * (1 / 2 ^ 28) + 39 / 10 * hU ≤ 2 ^ (2 : ℤ) * 2 ^ (-24 : ℤ) := by
  unfold hU; norm_num

/-- `atanhf_p0` gives `x` on the tiny inputs. -/
theorem atanhf_tiny (cold : String) : TinyId (coldFn atanhf_p0.fn cold) := fastAtanhf_tiny _ _ _

def atanhf_p2 : CertifiedAtanhf where
  fn := atHalfFn hp4 (coldFn atanhf_p0.fn "atanhf_p0_full") "mathri_atanhf_p2"
  p := 2
  theorem_ := "Mathri.Asinh.F32.P2.Inst.atanhf_p2"
  sound := atHalfFn_spec hq4_ok (by norm_num) (by norm_num) (by norm_num) bound
    (coldFn_atanh (p := 0) atanhf_p0.sound _) (atanhf_tiny _) _

/-- `atanhf_p2` in every rounding mode: `atanhf_p0` outside round-to-nearest. -/
theorem atanhf_p2_any (m : IR.Mode) : AtanhSpec32 (atanhf_p2.fn.runAlt atanhf_p0.fn m) 2 :=
  atanhf_alt _ _ atanhf_p0_any (by decide) m

end Mathri.Asinh.F32.P2.Inst
