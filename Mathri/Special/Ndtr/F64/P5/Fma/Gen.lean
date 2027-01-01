/-
`mathri_ndtr_p5` with FMA (docs/ndtr.md): the binary64 `Φ` within 32 ulp in every rounding mode, with no axiom. `alt`:
outside round-to-nearest the same program, without a change of mode.
-/
module

public import Mathri.Special.Ndtr.F64.P5.Fma.Spec
public import Mathri.Special.Ndtr.F64.AnyMode.NoFma
public import Mathri.Special.Ndtr.Promise
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Special.Ndtr.F64.P5.Fma.Gen

open Mathri.IR Mathri.F64 Mathri.Special.Ndtr FloatLib.Floats

/-- `mathri_ndtr_p5` with FMA. -/
def p5 : Certified64 where
  fn := ⟨"mathri_ndtr_p5", ndtr64FIR⟩
  p := 5
  theorem_ := "Mathri.Special.Ndtr.F64.P5.Fma.Gen.p5"
  sound := by
    have h := p5F_spec "mathri_ndtr_p5" .nearest
    rwa [show (⟨"mathri_ndtr_p5", ndtr64FIR⟩ : Fn1D).runM .nearest = (⟨"mathri_ndtr_p5", ndtr64FIR⟩ : Fn1D).run from
      funext fun x => Fn1D.runM_nearest _ x] at h

/-- The entry for `Mathri.Registry.altModes64`. -/
def alt : AltMode64 where
  F := Ndtr.ndtr64
  onRun g := fun | .cr => Spec64CR g | .p n => Spec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Ndtr.of64 p5
  alt := ⟨"mathri_ndtr_p5_any", ndtr64FIR⟩
  bound := AnyMode.wFin
  anyMode m _ := by
    obtain ⟨h1, h2, h3, h4⟩ := p5F_spec "mathri_ndtr_p5_any" m
    obtain ⟨k1, k2, k3, k4⟩ := p5.sound
    have e : ∀ x, p5.fn.runAlt64 ⟨"mathri_ndtr_p5_any", ndtr64FIR⟩ AnyMode.wFin m x =
        (⟨"mathri_ndtr_p5_any", ndtr64FIR⟩ : Fn1D).runM m x ∨
        p5.fn.runAlt64 ⟨"mathri_ndtr_p5_any", ndtr64FIR⟩ AnyMode.wFin m x = p5.fn.run x := fun x => by
      unfold Fn1D.runAlt64; split_ifs
      · exact .inl rfl
      · exact .inr rfl
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
    · change Fin64 (p5.fn.runAlt64 _ _ m x) ∧ |val (p5.fn.runAlt64 _ _ m x) - _| ≤ _
      rcases e x with e | e <;> rw [e]
      · exact h1 x hx
      · exact k1 x hx
    · change ExecFloat.Binary.isNaN (p5.fn.runAlt64 _ _ m x) = true
      rcases e x with e | e <;> rw [e]
      · exact h2 x hx
      · exact k2 x hx
    · exact (e _).elim (fun e => e.trans h3) fun e => e.trans k3
    · exact (e _).elim (fun e => e.trans h4) fun e => e.trans k4
  theorem_ := "Mathri.Special.Ndtr.F64.P5.Fma.p5F_spec"

end Mathri.Special.Ndtr.F64.P5.Fma.Gen
