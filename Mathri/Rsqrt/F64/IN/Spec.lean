/-
**`mathri_rsqrt_in` encloses `1/√x`, in every rounding mode** (`rsInF_spec`), with no axiom: on a
finite positive `x` the kernel of `mathri_rsqrt_cr` gives the point `b·2^(Eb - 1076)` and the side
of `1/√x` against it (`pt_spec`), which name the cell of the 54-bit grid that holds `1/√x` (a
binary64 exactly when the side is `0`, and then `b` is even), and `cellPtIn_enclX` takes its end
words. The other inputs give the ends of `mathri_rsqrt_cr` twice.
-/
module

public import Mathri.Rsqrt.F64.IN.Fn
public import Mathri.Rsqrt.F64.Spec
import Mathri.Rsqrt.F64.CR.Spec
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- **`rsqrt_in` on finite positive inputs** is a strict enclosure. -/
theorem rsInF_encl (m : Mode) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    EnclX (rsInF m x).1 (rsInF m x).2 (rsqrtR (val x)) := by
  have hw := toNatBits_lt64 x
  obtain ⟨-, h2, -, h4⟩ := val_word_sign x hx
  have hfw := sp64_fin_lt hx
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h; linarith only [h2 (not_lt.1 h), hpos]
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := by
    intro h; linarith only [h4 h, hpos]
  have hc := (test_pos _ hw).2 ⟨by omega, by omega⟩
  obtain ⟨b, Eb, s, F, hk, hb1, hb2, hE1, hE2, -, -, hval, hF1, hF2, hcell, hpar⟩ :=
    pt_spec m hx hpos (cellPtIn 0#64)
  unfold rsInF
  simp only
  rw [ite_eq_left hc, hk, hval]
  have := cellPtIn_enclX false hb1 hb2 hE1 hE2 hF1.le hF2 hcell hpar
  simpa [sgw, sgr] using this

/-- **`rsqrt_in` keeps its promise in every mode.** -/
theorem rsInF_spec (m : Mode) : RsqrtSpec64In (rsInF m) := by
  have hmain : ∀ x : Binary64,
      ¬ (1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000) →
      ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat <
        (0x7fefffffffffffff#64).toNat :=
    fun x h h' => h ((test_pos _ (toNatBits_lt64 x)).1 h')
  have hz : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) <<< 1 = 0#64) ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
    intro x
    rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, word_toNat, Nat.shiftLeft_eq,
      show (0#64).toNat = 0 from rfl]
    have := toNatBits_lt64 x
    omega
  have hi : ∀ x : Binary64,
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x7ff0000000000000#64) ↔
      ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 := by
    intro x
    rw [← BitVec.toNat_inj, word_toNat]; rfl
  refine ⟨fun x hx hpos => rsInF_encl m hx hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rsInF zero64 inf64; simp +decide only [ite_true, ite_false]
  · unfold rsInF Mathri.Rsqrt.nzero64 ninf64; simp +decide only [ite_true, ite_false]
  · unfold rsInF inf64 zero64; simp +decide only [ite_true, ite_false]
  · intro x hx hneg
    obtain ⟨h1, -, -, h4⟩ := val_word_sign x hx
    have hw := toNatBits_lt64 x
    have hs : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; linarith only [h1 (not_le.1 h), hneg]
    have hnz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := by
      intro h; linarith only [h4 h, hneg]
    have ht := hmain x (by omega)
    have ha : ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) <<< 1 = 0#64 :=
      fun h => hnz ((hz x).1 h)
    have hb : ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x7ff0000000000000#64 :=
      fun h => by have := (hi x).1 h; omega
    unfold rsInF; simp only [ht, ha, hb, ite_false]; exact ⟨by decide, by decide⟩
  · unfold rsInF ninf64; simp +decide only [ite_false]
  · intro x hx
    have hn := sp64_nan_word hx
    have hw := toNatBits_lt64 x
    have ht := hmain x (by omega)
    have ha : ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) <<< 1 = 0#64 := fun h => by
      have := (hz x).1 h; omega
    have hb : ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x7ff0000000000000#64 :=
      fun h => by have := (hi x).1 h; omega
    unfold rsInF; simp only [ht, ha, hb, ite_false]; exact ⟨by decide, by decide⟩

end Mathri.Rsqrt.F64
