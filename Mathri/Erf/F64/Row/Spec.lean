/-
The rows of the binary64 `erf` with FMA (docs/erf.md): what the checks of a table give
(`ErfRowOK`), and the range of the inputs.
-/
module

public import Mathri.Erf.F64.Row.Fn
public import Mathri.Erf.F64.Row.Zero
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erf_neg)

set_option exponentiation.threshold 2000

/-- The checks of the rows. -/
structure ErfRowOK (T : List (BitVec 64)) : Prop where
  cells : ∀ j : ℕ, 1 ≤ j → j < 96 → ∃ C F,
    polyOK j (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4)) C = true ∧
    rowOK 0 1 (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4))
      (rwAt T (BitVec.ofNat 32 j <<< 4) 12) C.s0 C.eP F = true
  zero : ∃ F N n m e₁, zeroOK (rowW T (BitVec.ofNat 32 0 <<< 4) (BitVec.ofNat 32 0 <<< 4))
      (rwAt T (BitVec.ofNat 32 0 <<< 4) 12) F N n m e₁ = true

/-- `|x|` from its word, in a range of words between normal numbers. -/
theorem row_range {x : Binary64} {lo hi : ℕ} (h0 : 2 ^ 52 ≤ lo) (h1 : lo < hi) (h2 : hi < 0x7ff0000000000000)
    (h : (absW x - BitVec.ofNat 64 lo).toNat < hi - lo) :
    Fin64 x ∧ Fin64 (f64w (absW x).toNat) ∧ val (f64w (absW x).toNat) = |val x| ∧
      wordAbs lo ≤ |val x| ∧ |val x| < wordAbs hi := by
  have hw := sp64_absW x
  have h3 := ExecFloat.Binary.toNatBits x |>.mod_lt (show 0 < 2 ^ 63 by norm_num)
  have hr : lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi := by
    rw [BitVec.toNat_sub, hw, BitVec.toNat_ofNat] at h; omega
  have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := sp64_abs hx (by omega)
  exact ⟨hx, a1, a3.trans a4.symm, word_ge hx h0 (not_lt.2 hr.1), (word_cmp hx (by omega)).1 hr.2⟩

/-- A binary64 of magnitude at least `2^-60` is a multiple of `2^-112`; so is the reduced argument. -/
theorem row_grid {a : ℝ} (ha : OnGrid a) (h0 : 1 / 2 ^ 60 ≤ |a|) (j : ℕ) :
    ∃ k : ℤ, (a - j / 16) * 2 ^ 112 = k := by
  obtain ⟨n, hn⟩ := exists_int_of_le ha (-60) (by
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact h0)
  refine ⟨n - j * 2 ^ 108, ?_⟩
  rw [hn, show (2 : ℝ) ^ (-60 - 52 : ℤ) = 1 / 2 ^ 112 by norm_num]
  push_cast; ring

end Mathri.Erf
