/-
**`mathri_cbrt_in` encloses `∛x`, in every rounding mode** (`cbInF_spec`), with no axiom: on a
finite nonzero `x` the kernel of `mathri_cbrt_cr` gives the point `b·2^(Eb - 1076)` and the side of
`∛|x|` against it (`pt_spec`), which name the cell of the 54-bit grid that holds `∛|x|` (a binary64
exactly when the side is `0`, and then `b` is even), and `cellPtIn_enclX` takes its end words, with
the sign of `x`. `±0` and `±∞` give `[x, x]`, NaN gives `[NaN, NaN]`.
-/
module

public import Mathri.Cbrt.F64.IN.Fn
public import Mathri.Cbrt.F64.Spec
import Mathri.Cbrt.F64.CR.Spec
import Mathri.F64.EndsX
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.F64.Normal
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Real (cbrt)

/-- **`cbrt_in` on finite nonzero inputs** is a strict enclosure. -/
theorem cbInF_encl (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) :
    EnclX (cbInF m x).1 (cbInF m x).2 (cbrt (val x)) := by
  have hw := toNatBits_lt64 x
  have hab := toNatBits_abs64 x
  have hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) - 1#64).toNat <
      (0x7fefffffffffffff#64).toNat := by
    rw [hab]
    have hnz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun h =>
      h0 ((val_word_sign x hx).2.2.2 h)
    have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 63 by norm_num)
    have hf := sp64_fin_lt hx
    exact (test_iff _ this).2 ⟨by omega, by omega⟩
  have hax : (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x))).toNat : Binary64) =
      ExecFloat.Binary.abs x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
      ExecFloat.Binary.ofNatBits_toNatBits]
  have hpos : 0 < val (ExecFloat.Binary.abs x) := by rw [val_abs hx]; exact abs_pos.2 h0
  obtain ⟨b, Eb, s, F, hk, hb1, hb2, hE1, hE2, -, -, hval, hF1, hF2, hcell, hpar⟩ :=
    pt_spec m (abs_fin hx) hpos (cellPtIn (sgw (decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x))))
  unfold cbInF
  simp only
  rw [a_word x, sg_word x, ite_eq_left hc, hax, hk, cbrt_sign hx h0, ← val_abs hx, hval]
  exact cellPtIn_enclX _ hb1 hb2 hE1 hE2 hF1 hF2 hcell hpar

/-- **`cbrt_in` keeps its promise in every mode.** -/
theorem cbInF_spec (m : Mode) : CbrtSpec64In (cbInF m) := by
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h0 : val x = 0
    · have e : cbInF m x = (x, x) := by
        have hw := toNatBits_lt64 x
        have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
          by_contra hc; exact (val_word_sign x hx).2.2.1 hc h0
        have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨
            x = ExecFloat.Binary.ofNatBits 0x8000000000000000 := by
          rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 63) with h | h
          · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
          · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
        rcases hx' with rfl | rfl <;>
        · unfold cbInF
          simp +decide only [ite_false]
          cases m <;> decide
      rw [e]
      simp only
      rw [h0, Mathri.Real.cbrt_zero, ← h0]
      exact enclX_self hx
    · exact cbInF_encl m hx h0
  · unfold cbInF
    simp +decide only [inf64, ite_false]
    cases m <;> decide
  · unfold cbInF
    simp +decide only [ninf64, ite_false]
    cases m <;> decide
  · intro x hx
    have hn := sp64_nan_word hx
    have hw := toNatBits_lt64 x
    unfold cbInF
    simp only
    rw [a_word x, toNatBits_abs64]
    have h1 : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) - 1#64).toNat <
        (0x7fefffffffffffff#64).toNat := by
      have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 63 by norm_num)
      rw [test_iff _ this]; omega
    rw [ite_eq_right h1]
    exact ⟨add_nan hx m, add_nan hx m⟩
  · intro x hx h0
    have hw := toNatBits_lt64 x
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      by_contra hc; exact (val_word_sign x hx).2.2.1 hc h0
    have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨
        x = ExecFloat.Binary.ofNatBits 0x8000000000000000 := by
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 63) with h | h
      · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
      · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    rcases hx' with rfl | rfl <;>
    · unfold cbInF
      simp +decide only [ite_false]
      cases m <;> decide

end Mathri.Cbrt.F64
