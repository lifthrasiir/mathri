/-
Binary64 words against values: a comparison of words is one of the values.
-/
module

public import Mathri.Special.Beta.Spec64
public import Mathri.Special.GammaInc.F64.Fn
import Mathri.F64.Interval
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.Special.GammaInc.F64.Cold

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Beta (Pos64 Zero64 Neg64)
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F64

/-- A word `w` of the value `q`: it splits the positive numbers. -/
theorem wT {w : ℕ} {q : ℚ} (h : decodes w q = true) (hw : w < 2 ^ 63) {x : Binary64} (hx : Pos64 x) :
    (ExecFloat.Binary.toNatBits x < w → val x < q) ∧ (w ≤ ExecFloat.Binary.toNatBits x → (q : ℝ) ≤ val x) ∧ (ExecFloat.Binary.toNatBits x ≤ w → val x ≤ q) := by
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary64) = w := bits_lt64 w (by omega)
  obtain ⟨f, v⟩ := of_decodes h
  have p := word_pos hx.1 hx.2
  rw [val_eq_wordVal f (by rw [hb]; exact hw), hb] at v
  rw [val_eq_wordVal hx.1 (by omega), ← v]
  exact ⟨wordVal_lt, wordVal_le, wordVal_le⟩

/-- The words of the positive numbers. -/
theorem pos_of_word {x : Binary64} (h0 : 0 < ExecFloat.Binary.toNatBits x) (h1 : ExecFloat.Binary.toNatBits x < 0x7ff0000000000000) : Pos64 x := by
  have f : Fin64 x := by have := fin_of_word h1; rwa [ExecFloat.Binary.ofNatBits_toNatBits] at this
  refine ⟨f, ?_⟩
  obtain ⟨a, -, -, -⟩ := val_word_sign x f
  refine lt_of_le_of_ne (a (by omega)) fun e => ?_
  have := sp64_zero f e.symm
  omega

end Mathri.Special.GammaIncInv.F64
