/-
An interval `atan2` that is another one except on finite nonzero operands, where it encloses strictly,
keeps that one's promise (`spec32In_of`, `spec64In_of`).
-/
module

public import Mathri.Atan2.Spec
import Mathri.Atan2.F64.Word
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Atan2

open FloatLib.Floats
open Mathri.Real (atan2R)

theorem spec32In_of {f g : Binary32 → Binary32 → Binary32 × Binary32}
    (h : ∀ y x, f y x = g y x ∨ (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
      F32.EnclX (f y x).1 (f y x).2 (atan2R (F32.val y) (F32.val x)))) (hg : Atan2Spec32In g) :
    Atan2Spec32In f := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hg
  have key : ∀ y x, ¬ (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0) → f y x = g y x :=
    fun y x hn => (h y x).resolve_right fun k => hn ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1⟩
  refine ⟨fun y x a b c d => ?_, fun y x hh => ?_, fun y x a b c => ?_, fun y x a b c d => ?_,
    fun y x a b c => ?_, fun y x a c => ?_⟩
  · rcases h y x with e | ⟨-, -, -, -, e⟩
    · rw [e]; exact g0 y x a b c d
    · exact e
  · rw [key y x]
    · exact g1 y x hh
    · rintro ⟨fy, fx, -, -⟩
      rcases hh with hh | hh
      · rw [F32.not_nan_of_fin fy] at hh; exact Bool.noConfusion hh
      · rw [F32.not_nan_of_fin fx] at hh; exact Bool.noConfusion hh
  · rw [key y x (fun hn => hn.2.2.1 b)]; exact g2 y x a b c
  · rw [key y x (fun hn => hn.2.2.2 d)]; exact g3 y x a b c d
  · rw [key y x (fun hn => by have := hn.2.1; rw [F32.Fin32, c.1] at this; exact Bool.noConfusion this)]
    exact g4 y x a b c
  · rw [key y x (fun hn => by have := hn.1; rw [F32.Fin32, a.1] at this; exact Bool.noConfusion this)]
    exact g5 y x a c

theorem spec64In_of {f g : Binary64 → Binary64 → Binary64 × Binary64}
    (h : ∀ y x, f y x = g y x ∨ (F64.Fin64 y ∧ F64.Fin64 x ∧ F64.val y ≠ 0 ∧ F64.val x ≠ 0 ∧
      F64.EnclX (f y x).1 (f y x).2 (atan2R (F64.val y) (F64.val x)))) (hg : Atan2Spec64In g) :
    Atan2Spec64In f := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hg
  have key : ∀ y x, ¬ (F64.Fin64 y ∧ F64.Fin64 x ∧ F64.val y ≠ 0 ∧ F64.val x ≠ 0) → f y x = g y x :=
    fun y x hn => (h y x).resolve_right fun k => hn ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1⟩
  refine ⟨fun y x a b c d => ?_, fun y x hh => ?_, fun y x a b c => ?_, fun y x a b c d => ?_,
    fun y x a b c => ?_, fun y x a c => ?_⟩
  · rcases h y x with e | ⟨-, -, -, -, e⟩
    · rw [e]; exact g0 y x a b c d
    · exact e
  · rw [key y x]
    · exact g1 y x hh
    · rintro ⟨fy, fx, -, -⟩
      rcases hh with hh | hh
      · rw [w64_not_nan_of_fin fy] at hh; exact Bool.noConfusion hh
      · rw [w64_not_nan_of_fin fx] at hh; exact Bool.noConfusion hh
  · rw [key y x (fun hn => hn.2.2.1 b)]; exact g2 y x a b c
  · rw [key y x (fun hn => hn.2.2.2 d)]; exact g3 y x a b c d
  · rw [key y x (fun hn => by have := hn.2.1; rw [F64.Fin64, c.1] at this; exact Bool.noConfusion this)]
    exact g4 y x a b c
  · rw [key y x (fun hn => by have := hn.1; rw [F64.Fin64, a.1] at this; exact Bool.noConfusion this)]
    exact g5 y x a c

end Mathri.Atan2
