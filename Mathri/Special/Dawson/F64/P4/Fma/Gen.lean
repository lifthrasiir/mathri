/-
`mathri_dawson_p4` with FMA (docs/dawson.md): the binary64 `dawson` within 16 ulp in every rounding mode, with no axiom:
the tables and branches of `Mathri.Special.Dawson.F64.P4.Gen`, Estrin's scheme in place of Horner's. `alt`: outside
round-to-nearest the same program, without a change of mode.
-/
module

public import Mathri.Special.Dawson.F64.P4.Fma.Spec
public import Mathri.Special.Dawson.F64.AnyMode.NoFma
public import Mathri.Special.Dawson.Promise
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Special.Dawson.F64.P4.Fma.Gen

open Mathri.IR Mathri.F64 Mathri.Special.Dawson.F64.Fma FloatLib.Floats
open Mathri.Special.Dawson.F32.Data (Q words)

/-- `mathri_dawson_p4` with FMA. -/
def p4 : CertifiedDawson where
  fn := daFFn Q words "mathri_dawson_p4"
  p := 4
  theorem_ := "Mathri.Special.Dawson.F64.P4.Fma.Gen.p4"
  sound := by
    have h := daFFn_spec .nearest "mathri_dawson_p4"
    rwa [show (daFFn Q words "mathri_dawson_p4").runM .nearest = (daFFn Q words "mathri_dawson_p4").run from
      funext fun x => Fn1D.runM_nearest _ x] at h

/-- The entry for `Mathri.Registry.altModes64`. -/
def alt : AltMode64 where
  F := Dawson.dawson64
  onRun g := fun | .cr => False | .p n => DawsonSpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Dawson.ofDawson p4
  alt := daFFn Q words "mathri_dawson_p4_any"
  bound := AnyMode.wFin
  anyMode m _ := by
    have h := daFFn_spec m "mathri_dawson_p4_any"
    have k := p4.sound
    have e : ∀ x, p4.fn.runAlt64 (daFFn Q words "mathri_dawson_p4_any") AnyMode.wFin m x =
        (daFFn Q words "mathri_dawson_p4_any").runM m x ∨
        p4.fn.runAlt64 (daFFn Q words "mathri_dawson_p4_any") AnyMode.wFin m x = p4.fn.run x := fun x => by
      unfold Fn1D.runAlt64; split_ifs
      · exact .inl rfl
      · exact .inr rfl
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    obtain ⟨k1, k2, k3, k4, k5⟩ := k
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
    · change Fin64 (p4.fn.runAlt64 _ _ m x) ∧ |val (p4.fn.runAlt64 _ _ m x) - _| ≤ _
      rcases e x with e | e <;> rw [e]
      · exact h1 x hx
      · exact k1 x hx
    · change ExecFloat.Binary.isNaN (p4.fn.runAlt64 _ _ m x) = true
      rcases e x with e | e <;> rw [e]
      · exact h2 x hx
      · exact k2 x hx
    · exact (e _).elim (fun e => e.trans h3) fun e => e.trans k3
    · exact (e _).elim (fun e => e.trans h4) fun e => e.trans k4
    · exact (e _).elim (fun e => e.trans (h5 x hx h0)) fun e => e.trans (k5 x hx h0)
  theorem_ := "Mathri.Special.Dawson.F64.Fma.daFFn_spec"

end Mathri.Special.Dawson.F64.P4.Fma.Gen
