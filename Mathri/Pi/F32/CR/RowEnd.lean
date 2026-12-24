/-
The test of the fast range of the row kernels of `sinpif`, `cospif` and `tanpif`: `|x|` below a power
of two, on the word of `x`. A comparison of `|x|` as a binary32 raises `invalid` on a quiet NaN.
-/
module

public import Mathri.F32.Word
public import Mathri.F32.Cmp
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Pi

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `|x|` is below the binary32 of word `c`. -/
def rowIn (c : Nat) (x : Binary32) : Bool :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).ult (BitVec.ofNat 32 c)

private theorem rowIn_iff {c : ℕ} (hc : c < 2 ^ 32) (x : Binary32) :
    rowIn c x = true ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 < c := by
  rw [rowIn, BitVec.ult, decide_eq_true_eq, F32.ax_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

theorem rowIn_fin {c : ℕ} (h0 : 2 ^ 23 ≤ c) (hc : c < 2 ^ 32) {x : Binary32} (hx : F32.Fin32 x) :
    rowIn c x = true ↔ |F32.val x| < F32.wordAbs32 c := by
  rw [rowIn_iff hc]
  obtain ⟨a, b, d⟩ := F32.word_cmp32 hx h0
  refine ⟨a, fun h => ?_⟩
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) c with e | e | e
  · exact e
  · exact absurd h (b e).not_lt
  · exact absurd h (d e).not_gt

theorem rowIn_not_fin {c : ℕ} (hc : c ≤ 0x7f800000) {x : Binary32} (hx : ¬ F32.Fin32 x) :
    ¬ rowIn c x = true := by
  rw [rowIn_iff (by omega)]
  exact fun h => hx (F32.fin_of_magword (by omega))

end Mathri.Pi
