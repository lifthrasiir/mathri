/-
What the frames of the two-stage binary64 `atan2` and `atan2pi` need of a kernel, its error bound
(`Z2KerOK`), and of the operands: the first stage takes finite nonzero ones only (`z2_in_fin`), and the
values at zeros, infinities and NaN are those of the function behind it (`A2Ends.congr`).
-/
module

public import Mathri.Atan2.F64.CR.ZWord
public import Mathri.Atan2.Spec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- A kernel's error bound. -/
def Z2KerOK (κ : ℝ) (k : Z2Ker) : Prop :=
  ∀ (σ Cs f : ℝ) (t h l c cl as bs a b : Binary64), Z2Arg κ σ Cs f t h l c cl as bs a b →
    ZNear (19 / 10 / 2 ^ 64) (k t h l c cl as bs a b).1 (k t h l c cl as bs a b).2 f

/-- The first stage takes finite nonzero operands only. -/
theorem z2_in_fin {x : Binary64}
    (h : ((absW x) - 0x2000000000000000#64).toNat < 0x4000000000000000) : Fin64 x ∧ val x ≠ 0 := by
  rw [BitVec.toNat_sub, sp64_absW] at h
  simp only [BitVec.toNat_ofNat] at h
  have hw := toNatBits_lt64 x
  have f : Fin64 x := by
    show ExecFloat.Binary.isFinite x = true
    rw [fin_iff_word64]; omega
  exact ⟨f, fun h0 => by have := sp64_zero f h0; omega⟩

/-- `A2Ends` depends on the special operands only. -/
theorem A2Ends.congr {B : Type} {nan fin : B → Bool} {v : B → ℝ} {bits : B → ℕ} {ofW : ℕ → B}
    {K : A2Words} {f g : B → B → B} (hn : ∀ x, nan x = true → fin x = false)
    (h : ∀ y x, (fin y = false ∨ fin x = false ∨ v y = 0 ∨ v x = 0) → f y x = g y x)
    (hg : A2Ends nan fin v bits ofW K g) : A2Ends nan fin v bits ofW K f := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  refine ⟨fun y x h0 => ?_, fun y x h0 h1 h2 => ?_, fun y x h0 h1 h2 h3 => ?_, fun y x h0 h1 h2 => ?_,
    fun y x h0 h1 => ?_⟩
  · rw [h y x (h0.elim (fun e => Or.inl (hn _ e)) (fun e => Or.inr (Or.inl (hn _ e))))]
    exact g1 y x h0
  · rw [h y x (Or.inr (Or.inr (Or.inl h1)))]; exact g2 y x h0 h1 h2
  · rw [h y x (Or.inr (Or.inr (Or.inr h3)))]; exact g3 y x h0 h1 h2 h3
  · rw [h y x (Or.inr (Or.inl h2.1))]; exact g4 y x h0 h1 h2
  · rw [h y x (Or.inl h0.1)]; exact g5 y x h0 h1

end Mathri.Atan2
