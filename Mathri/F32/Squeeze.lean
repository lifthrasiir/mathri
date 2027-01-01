/-
Rounding is monotone: a real `Y` between two binary64 values that round alike to binary32, in a mode `m`, rounds
as they do (`isRound_squeeze`). So a program that has an interval around its result may round both ends in the
caller's mode, with no rounding-mode guard, and return the common value.
-/
module

public import Mathri.F32.Directed
public import Mathri.F64.Mode
import Mathri.F32.Bits
import Mathri.F32.CellNeg
import Mathri.F64.ModeRound
import Mathri.F32.Cvt

@[expose] public section

namespace Mathri.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Equal words are equal values. -/
theorem eq_of_bits {y z : Binary32} (h : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) =
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) : y = z := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bits32_lt y), Nat.mod_eq_of_lt (bits32_lt z)] at this
  rw [← ExecFloat.Binary.ofNatBits_toNatBits y, this, ExecFloat.Binary.ofNatBits_toNatBits]

private theorem val_rndM (m : Mode) {a : Binary64} (ha : Fin64 a) (hr : |F64.val a| ≤ maxR) :
    val (rndM m a) = Model.roundAt fmt (F64.val a) m := by
  obtain ⟨-, h2⟩ := Model.cast_finite_roundAt fmt_ieee m ha hr
  unfold rndM val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

/-- **Between two values that round alike**, all on one side of zero. -/
theorem isRound_squeeze (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (ma : |F64.val a| ≤ maxR)
    (mb : |F64.val b| ≤ maxR) (hz : rndM m a = rndM m b) {Y : ℝ}
    (h : 0 < F64.val a ∧ F64.val a ≤ Y ∧ Y ≤ F64.val b ∨ F64.val a < 0 ∧ F64.val b ≤ Y ∧ Y ≤ F64.val a) :
    IsRound m Y (rndM m a) := by
  have e : Model.roundAt fmt (F64.val a) m = Model.roundAt fmt (F64.val b) m := by
    rw [← val_rndM m ha ma, ← val_rndM m hb mb, hz]
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · have r1 := Model.roundAt_mono fmt h1 m
    have r2 := Model.roundAt_mono fmt h2 m
    exact rndM_isRound m ha h0 ((le_abs_self _).trans ma) (h0.trans_le h1) (le_antisymm r1 (e ▸ r2))
  · have r1 := Model.roundAt_mono fmt h1 m
    have r2 := Model.roundAt_mono fmt h2 m
    exact rndM_isRound_neg m ha h0 (abs_le.1 ma).1 (h2.trans_lt h0) (le_antisymm (e ▸ r1) r2)

end Mathri.F32
