/-
The strict enclosure of `-v` from that of `v` (`Mathri.F64.EnclX`): the ends negated and swapped.
-/
module

public import Mathri.F64.Directed
import Mathri.F64.Bits
import Mathri.F64.Interval
import Mathri.F64.Ops
import Mathri.F64.Word

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem neg_pinf : -pinf = ninf := by decide +kernel

private theorem neg_ninf : -ninf = pinf := by decide +kernel

/-- Negation flips the sign bit. -/
theorem signBit_neg (y : Binary64) : signBit (-y) = !signBit y := by
  have hw := toNatBits_lt64 y
  unfold signBit
  rw [← sp64_xor_neg, bits_lt64 _ (BitVec.isLt _)]
  have h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) ^^^ 0x8000000000000000#64).msb =
      !(BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).msb := by
    rw [BitVec.msb_xor, show (0x8000000000000000#64).msb = true by decide, Bool.xor_true]
  rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at h
  exact h

/-- **The enclosure of `-v`**: the ends negated and swapped. -/
theorem encl_neg {lo hi : Binary64} {v : ℝ} (h : Encl lo hi v) : Encl (-hi) (-lo) (-v) := by
  obtain ⟨hl, hh, hz⟩ := h
  refine ⟨?_, ?_, fun z fz hlo hhi => hz (-z) (neg_fin fz) ?_ ?_⟩
  · rcases hh with rfl | ⟨f, e⟩
    · exact .inl neg_pinf
    · exact .inr ⟨neg_fin f, by rw [val_neg f]; linarith only [e]⟩
  · rcases hl with rfl | ⟨f, e⟩
    · exact .inl neg_ninf
    · exact .inr ⟨neg_fin f, by rw [val_neg f]; linarith only [e]⟩
  · rcases hl with rfl | ⟨f, -⟩
    · exact .inl rfl
    · rcases hhi with e | ⟨-, e⟩
      · exact absurd (e ▸ neg_fin f) pinf_not_fin
      · rw [val_neg f] at e; exact .inr ⟨f, by rw [val_neg fz]; linarith only [e]⟩
  · rcases hh with rfl | ⟨f, -⟩
    · exact .inl rfl
    · rcases hlo with e | ⟨-, e⟩
      · exact absurd (e ▸ neg_fin f) ninf_not_fin
      · rw [val_neg f] at e; exact .inr ⟨f, by rw [val_neg fz]; linarith only [e]⟩

/-- **The strict enclosure of `-v`.** -/
theorem enclX_neg {lo hi : Binary64} {v : ℝ} (h : EnclX lo hi v) : EnclX (-hi) (-lo) (-v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hf : ∀ {y : Binary64}, Fin64 (-y) → Fin64 y := fun {y} f => by
    unfold Fin64 at f ⊢; rwa [ExecFloat.Binary.isFinite_neg] at f
  refine ⟨encl_neg h1, fun hne z fz e => h2 (fun e' => hne (by rw [e'])) (-z) (neg_fin fz)
    (by rw [val_neg fz, e, neg_neg]), fun hv fl e => ?_, fun hv fh e => ?_⟩
  · rw [val_neg (hf fl), neg_eq_zero] at e
    rw [signBit_neg, h4 (by linarith only [hv]) (hf fl) e]; rfl
  · rw [val_neg (hf fh), neg_eq_zero] at e
    rw [signBit_neg, h3 (by linarith only [hv]) (hf fh) e]; rfl

end Mathri.F64
