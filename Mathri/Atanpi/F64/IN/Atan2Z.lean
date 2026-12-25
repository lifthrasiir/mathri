/-
`mathri_atan2pi_in`, with FMA and without (docs/atan2pi.md): the first stage of `mathri_atan2pi_cr` with the
neighbour test in place of its rounding test (`Mathri.Atan2.z2InFn`), and the program of
`Mathri.Atanpi.F64.IN.Atan2Gen`, called as a cold function, where the test fails and outside the first
stage's range; that one alone needs the axiom `Mathri.TMD.atan2pi_in_tmd`.
-/
module

public import Mathri.Atan2.F64.CR.ZEnd
public import Mathri.Atanpi.F64.CR.Atan2ZGen
public import Mathri.Atanpi.F64.IN.Atan2Gen
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atanpi.F64.IN.Atan2Z

open Mathri.IR Mathri.F64 Mathri.Atan2 Mathri.Atanpi

/-- `mathri_atan2pi_in` with or without FMA, around the former program. -/
def fn (fm : Bool) : Fn2DI :=
  z2InFn CR.Atan2ZGen.W (atan2piZKIR CR.Atan2ZGen.cW fm) (Atan2Gen.cert fm "").fn
    (restIR (Atan2Gen.cert fm "").fn.body (if fm then "atan2pi_in_rest" else "atan2pi_in_rest_nf"))
    (if fm then "atan2pi_in_slow" else "atan2pi_in_slow_nf") "mathri_atan2pi_in"

/-- The certificate of `mathri_atan2pi_in` with or without FMA. -/
def cert (fm : Bool) (theorem_ : String) : CertifiedAtan2piIn where
  fn := fn fm
  theorem_ := theorem_
  sound := by
    have h := z2InFn_cases CR.Atan2ZGen.inst (atan2piZKIR_ok _ fm) (CR.Atan2ZGen.kfail fm)
      (CR.Atan2ZGen.ker fm)
      (Atan2Gen.cert fm "").fn
      (restIR_eval (Atan2Gen.cert fm "").fn.body (if fm then "atan2pi_in_rest" else "atan2pi_in_rest_nf"))
      (if fm then "atan2pi_in_slow" else "atan2pi_in_slow_nf") "mathri_atan2pi_in"
    obtain ⟨s1, s2, s3⟩ := (Atan2Gen.cert fm "").sound
    have key : ∀ y x, (FloatLib.Floats.ExecFloat.Binary.isFinite y = false ∨
        FloatLib.Floats.ExecFloat.Binary.isFinite x = false ∨ val y = 0 ∨ val x = 0) →
        (fn fm).run y x = (Atan2Gen.cert fm "").fn.run y x := fun y x k => by
      rcases h y x with h | ⟨fy, fx, y0, x0, -⟩
      · exact h
      · exact absurd k (not_or.2 ⟨by rw [fy]; decide, not_or.2 ⟨by rw [fx]; decide, not_or.2 ⟨y0, x0⟩⟩⟩)
    have nan := fun x hx => Bool.eq_false_iff.2 (sp64_nan_not_fin (x := x) hx)
    refine ⟨fun y x hy hx hy0 hx0 => ?_,
      A2Ends.congr nan (fun y x k => congrArg Prod.fst (key y x k)) s2,
      A2Ends.congr nan (fun y x k => congrArg Prod.snd (key y x k)) s3⟩
    rcases h y x with h | ⟨-, -, -, -, h⟩
    · rw [show (fn fm).run y x = _ from h]; exact s1 y x hy hx hy0 hx0
    · rw [one_div_mul_eq_div] at h; exact h

/-- `mathri_atan2pi_in` with FMA. -/
def atan2pi_in : CertifiedAtan2piIn := cert true "Mathri.Atanpi.F64.IN.Atan2Z.atan2pi_in"

/-- `mathri_atan2pi_in` without FMA. -/
def atan2pi_inNoFma : CertifiedAtan2piIn := cert false "Mathri.Atanpi.F64.IN.Atan2Z.atan2pi_inNoFma"

end Mathri.Atanpi.F64.IN.Atan2Z
