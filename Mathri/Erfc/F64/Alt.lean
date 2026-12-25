/-
A binary64 `erfc` program whose directed modes run, below a bound, the program that another one of the
same accuracy runs there (`Mathri.AltMode64`): it keeps the promise as well.
-/
module

public import Mathri.Erfc.Promise
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats

/-- A function that agrees on every input with one of two that keep a promise keeps it. -/
private theorem spec_or {h h₁ h₂ : Binary64 → Binary64} {p : ℤ} (s₁ : ErfcSpec64 h₁ p) (s₂ : ErfcSpec64 h₂ p)
    (e : ∀ x, h x = h₁ x ∨ h x = h₂ x) : ErfcSpec64 h p := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := s₁
  obtain ⟨b1, b2, b3, b4, b5⟩ := s₂
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases e x with k | k <;> rw [k]
    exacts [a1 x hx, b1 x hx]
  · rcases e x with k | k <;> rw [k]
    exacts [a2 x hx, b2 x hx]
  · exact (e _).elim (·.trans a3) (·.trans b3)
  · exact (e _).elim (·.trans a4) (·.trans b4)
  · exact (e x).elim (·.trans (a5 x hx h0)) (·.trans (b5 x hx h0))

/-- **`f` in place of `f₀`**, with the same program `g` in the directed modes. -/
theorem alt64_of {f f₀ g : IR.Fn1D} {b : BitVec 64} {m : IR.Mode} {p : ℤ} (hf : ErfcSpec64 f.run p)
    (h : ErfcSpec64 (f₀.runAlt64 g b m) p) : ErfcSpec64 (f.runAlt64 g b m) p :=
  spec_or hf h fun x => by
    unfold IR.Fn1D.runAlt64
    split_ifs
    · exact .inr rfl
    · exact .inl rfl

end Mathri.Erfc
