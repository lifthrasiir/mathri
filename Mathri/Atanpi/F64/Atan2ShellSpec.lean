/-
The shell of the binary64 `atan2pi` (`Mathri.Atanpi.atan2pG`) keeps the special values of C23
F.10.1.5 (`atan2pG_ends`), and on finite `x ≠ 0`, `y ≠ 0` puts the sign of `y` on the magnitude of
the general case: within `E` of `atan2pi(y, x)` for a magnitude within `E` of `a2F/π`
(`shellP_close`). The proofs are those of the `atan2` shell (`Mathri.Atan2.atan2G_ends`,
`Mathri.Atan2.shell64_close`) with `1`, `1/2`, `1/4`, `3/4` for `RN(π)`, `RN(π/2)`, `RN(π/4)`,
`RN(3π/4)`.
-/
module

public import Mathri.Atanpi.F64.Atan2Shell
public import Mathri.Atanpi.Atan2Spec64
public import Mathri.Atan2.F64.Spec
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan2 (A2Ends w64_not_nan w64_not_nan_of_fin w64_fin w64_zero w64_nonzero w64_inf w64_abs
  w64_cs getElem_sign64 a2F a2F_nonneg atan2R_sgn64)
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- Setting the clear sign bit of a word adds `2^63`. -/
private theorem or_sign_eq_add64 (M : BitVec 64) (hM : M.toNat < 2 ^ 63) :
    M ||| 0x8000000000000000#64 = M + 0x8000000000000000#64 := by
  have m63 : M[63] = false := by
    rw [BitVec.getElem_eq_testBit_toNat]; exact Nat.testBit_lt_two_pow hM
  rw [BitVec.add_eq_or_of_and_eq_zero]
  ext i hi
  rw [BitVec.getElem_and, getElem_sign64 i hi]
  by_cases h : i = 63
  · subst h; simp [m63]
  · simp [h]

private theorem w64_nan_ax {x : Binary64} (h : ExecFloat.Binary.isNaN x = true) :
    ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000001#64).toNat := by
  have := sp64_nan_word h
  rw [sp64_absW]; simp only [BitVec.toNat_ofNat]; omega

/-! ## The special values -/

section
variable (gen : BitVec 64 → BitVec 64 → BitVec 64 → Binary64)

/-- The shell on non-NaN words. -/
private theorem atan2pG_num {y x : Binary64} (hy : ExecFloat.Binary.isNaN y = false)
    (hx : ExecFloat.Binary.isNaN x = false) :
    atan2pG gen y x = ExecFloat.Binary.ofNatBits
      (((bits64 (a2pMag gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
          (bits64 y &&& 0x7fffffffffffffff#64)) &&& 0x7fffffffffffffff#64) |||
        (bits64 y &&& 0x8000000000000000#64)).toNat) := by
  have h1 := w64_not_nan hy
  have h2 := w64_not_nan hx
  unfold atan2pG
  rw [ite_eq_left (by rw [sp64_absW]; simp only [BitVec.toNat_ofNat]; omega),
    ite_eq_left (by rw [sp64_absW]; simp only [BitVec.toNat_ofNat]; omega)]

private theorem atan2pG_nan : ∀ y x : Binary64,
    (ExecFloat.Binary.isNaN y = true ∨ ExecFloat.Binary.isNaN x = true) →
      ExecFloat.Binary.isNaN (atan2pG gen y x) = true := by
  intro y x h
  unfold atan2pG
  rcases h with h | h
  · rw [ite_eq_right (w64_nan_ax h)]; exact sp64_isNaN_nan
  · dsimp only
    split_ifs with h1 h2
    · exact absurd h2 (w64_nan_ax h)
    · exact sp64_isNaN_nan
    · exact sp64_isNaN_nan

/-- A special magnitude `w < 2^63`, with the sign of `y`. -/
private theorem num_sgP {y x : Binary64} (hy : ExecFloat.Binary.isNaN y = false)
    (hx : ExecFloat.Binary.isNaN x = false) {w : ℕ} (hw : w < 2 ^ 63)
    (h : a2pMag gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
      (bits64 y &&& 0x7fffffffffffffff#64) = d64 w) :
    atan2pG gen y x = ExecFloat.Binary.ofNatBits
      (if decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits y) then w + 2 ^ 63 else w) := by
  rw [atan2pG_num gen hy hx, h]
  congr 1
  have hb : bits64 (d64 w) &&& 0x7fffffffffffffff#64 = BitVec.ofNat 64 w := by
    apply BitVec.eq_of_toNat_eq
    rw [sp64_absW, toNatBits_ofNatBits_lt _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.mod_eq_of_lt (by omega)]
  rw [hb, show bits64 y = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) from rfl,
    sp64_sign_mask _ (toNatBits_lt64 y)]
  by_cases hs : ExecFloat.Binary.toNatBits y < 2 ^ 63
  · rw [ite_eq_left hs, BitVec.or_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [show ¬ 2 ^ 63 ≤ ExecFloat.Binary.toNatBits y by omega, decide_false,
      Bool.false_eq_true, ite_false]
  · rw [ite_eq_right hs, or_sign_eq_add64 _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat, show 2 ^ 63 ≤ ExecFloat.Binary.toNatBits y by omega,
      decide_true, ite_true]
    omega

/-- The magnitude of `a2pMag` on the numbers of `ux`, `ax`, `ay`, around `g`. -/
def magP64 (g : Binary64) (ux ax ay : ℕ) : Binary64 :=
  if ay < 0x7ff0000000000000 then
    if ax < 0x7ff0000000000000 then
      if ay < 1 then (if ux < 2 ^ 63 then d64 wZero64 else d64 wOne64)
      else if ax < 1 then d64 wHalf64 else g
    else (if ux < 2 ^ 63 then d64 wZero64 else d64 wOne64)
  else if ax < 0x7ff0000000000000 then d64 wHalf64
  else (if ux < 2 ^ 63 then d64 wQ64 else d64 wQ3_64)

private theorem ends_magP (y x : Binary64) :
    a2pMag gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) =
      magP64 (gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64))
        (ExecFloat.Binary.toNatBits x) (ExecFloat.Binary.toNatBits x % 2 ^ 63)
        (ExecFloat.Binary.toNatBits y % 2 ^ 63) := by
  unfold a2pMag magP64
  rw [sp64_absW, sp64_absW, sp64_bits]
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]

private theorem magP64_y0 (g : Binary64) {ux ax ay : ℕ} (h0 : ay = 0) :
    magP64 g ux ax ay = if ux < 2 ^ 63 then d64 wZero64 else d64 wOne64 := by
  unfold magP64; split_ifs <;> first | rfl | (exfalso; omega)

private theorem magP64_x0 (g : Binary64) {ux ax ay : ℕ} (hy0 : 0 < ay) (hy : ay < 0x7ff0000000000000)
    (hx : ax = 0) : magP64 g ux ax ay = d64 wHalf64 := by
  unfold magP64; split_ifs <;> first | rfl | (exfalso; omega)

private theorem magP64_xinf (g : Binary64) {ux ax ay : ℕ} (hy : ay < 0x7ff0000000000000)
    (hx : ax = 0x7ff0000000000000) :
    magP64 g ux ax ay = if ux < 2 ^ 63 then d64 wZero64 else d64 wOne64 := by
  unfold magP64; split_ifs <;> first | rfl | (exfalso; omega)

private theorem magP64_yinf (g : Binary64) {ux ax ay : ℕ} (hy : ay = 0x7ff0000000000000)
    (hx : ax < 0x7ff0000000000000) : magP64 g ux ax ay = d64 wHalf64 := by
  unfold magP64; split_ifs <;> first | rfl | (exfalso; omega)

private theorem magP64_inf (g : Binary64) {ux ax ay : ℕ} (hy : ay = 0x7ff0000000000000)
    (hx : ax = 0x7ff0000000000000) :
    magP64 g ux ax ay = if ux < 2 ^ 63 then d64 wQ64 else d64 wQ3_64 := by
  unfold magP64; split_ifs <;> first | rfl | (exfalso; omega)

private theorem magP64_gen (g : Binary64) {ux ax ay : ℕ} (hy0 : 0 < ay) (hy : ay < 0x7ff0000000000000)
    (hx0 : 0 < ax) (hx : ax < 0x7ff0000000000000) : magP64 g ux ax ay = g := by
  unfold magP64; split_ifs <;> first | rfl | (exfalso; omega)

theorem atan2pG_ends : Atan2piEnds64 (atan2pG gen) := by
  unfold Atan2piEnds64 A2Ends
  simp only []
  refine ⟨atan2pG_nan gen, ?_, ?_, ?_, ?_⟩
  · -- `y = ±0`
    intro y x hyf hy0 hxn
    have hyn := w64_not_nan_of_fin hyf
    have hw := w64_zero hyf hy0
    have hly := toNatBits_lt64 y
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [num_sgP gen hyn hxn (w := 0) (by norm_num)
        (by rw [ends_magP, magP64_y0 _ hw, ite_eq_left hs]; rfl)]
      have : ¬ (9223372036854775808 ≤ ExecFloat.Binary.toNatBits x) := by omega
      simp only [a2pw64, this, decide_false, Bool.false_eq_true, ite_false]
      conv_rhs => rw [← ExecFloat.Binary.ofNatBits_toNatBits y]
      congr 1
      split_ifs with hc <;> simp only [decide_eq_true_eq] at hc <;> omega
    · rw [num_sgP gen hyn hxn (w := wOne64) (by unfold wOne64; norm_num)
        (by rw [ends_magP, magP64_y0 _ hw, ite_eq_right hs])]
      have : 9223372036854775808 ≤ ExecFloat.Binary.toNatBits x := by omega
      simp only [a2pw64, this, decide_true, ite_true]
      rfl
  · -- finite `y ≠ 0`, `x = ±0`
    intro y x hyf hy0 hxf hx0
    have hyn := w64_not_nan_of_fin hyf
    have hxn := w64_not_nan_of_fin hxf
    have h1 := w64_fin hyf
    have h2 := w64_nonzero hyf hy0
    have h3 := w64_zero hxf hx0
    rw [num_sgP gen hyn hxn (w := wHalf64) (by unfold wHalf64; norm_num)
      (by rw [ends_magP, magP64_x0 _ (by omega) h1 h3])]
    rfl
  · -- finite `y ≠ 0`, `x = ±∞`
    intro y x hyf hy0 ⟨hxf, hxn⟩
    have hyn := w64_not_nan_of_fin hyf
    have h1 := w64_fin hyf
    have h2 := w64_nonzero hyf hy0
    have h3 := w64_inf hxf hxn
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [num_sgP gen hyn hxn (w := 0) (by norm_num)
        (by rw [ends_magP, magP64_xinf _ h1 h3, ite_eq_left hs]; rfl)]
      have : ¬ (9223372036854775808 ≤ ExecFloat.Binary.toNatBits x) := by omega
      simp only [a2pw64, this, decide_false, Bool.false_eq_true, ite_false]
      rfl
    · rw [num_sgP gen hyn hxn (w := wOne64) (by unfold wOne64; norm_num)
        (by rw [ends_magP, magP64_xinf _ h1 h3, ite_eq_right hs])]
      have : 9223372036854775808 ≤ ExecFloat.Binary.toNatBits x := by omega
      simp only [a2pw64, this, decide_true, ite_true]
      rfl
  · -- `y = ±∞`
    intro y x ⟨hyf, hyn⟩ hxn
    have h1 := w64_inf hyf hyn
    by_cases hxf : ExecFloat.Binary.isFinite x = true
    · have h2 := w64_fin hxf
      rw [num_sgP gen hyn hxn (w := wHalf64) (by unfold wHalf64; norm_num)
        (by rw [ends_magP, magP64_yinf _ h1 h2])]
      simp only [hxf, ite_true, a2pw64]
      rfl
    · have hxf' : ExecFloat.Binary.isFinite x = false := by simpa using hxf
      have h2 := w64_inf hxf' hxn
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · rw [num_sgP gen hyn hxn (w := wQ64) (by unfold wQ64; norm_num)
          (by rw [ends_magP, magP64_inf _ h1 h2, ite_eq_left hs])]
        have : ¬ (9223372036854775808 ≤ ExecFloat.Binary.toNatBits x) := by omega
        simp only [hxf', a2pw64, this, decide_false, Bool.false_eq_true, ite_false]
        rfl
      · rw [num_sgP gen hyn hxn (w := wQ3_64) (by unfold wQ3_64; norm_num)
          (by rw [ends_magP, magP64_inf _ h1 h2, ite_eq_right hs])]
        have : 9223372036854775808 ≤ ExecFloat.Binary.toNatBits x := by omega
        simp only [hxf', a2pw64, this, decide_true, ite_true, Bool.false_eq_true, ite_false]
        rfl

end

/-! ## The general case -/

section
variable (gen : BitVec 64 → BitVec 64 → BitVec 64 → Binary64)

/-- On finite `x ≠ 0`, `y ≠ 0`, the shell runs `gen` and puts the sign of `y` on its magnitude. -/
private theorem atan2pG_gen {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0)
    (hx0 : val x ≠ 0) {r : Binary64}
    (hr : gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) = r) :
    atan2pG gen y x = if ExecFloat.Binary.toNatBits y < 2 ^ 63 then
      d64 (ExecFloat.Binary.toNatBits r % 2 ^ 63) else -(d64 (ExecFloat.Binary.toNatBits r % 2 ^ 63)) := by
  rw [atan2pG_num gen (w64_not_nan_of_fin hy) (w64_not_nan_of_fin hx), ends_magP]
  have h1 := w64_fin hy
  have h2 := w64_nonzero hy hy0
  have h3 := w64_fin hx
  have h4 := w64_nonzero hx hx0
  rw [magP64_gen _ (by omega) h1 (by omega) h3, hr]
  exact w64_cs r y

/-- **The shell, within `E` of `a2F/π`**: a magnitude within `E` of `a2F/π` gives `atan2pi`
within `E`. -/
theorem shellP_close {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0)
    (hx0 : val x ≠ 0) {r : Binary64} (hrf : Fin64 r)
    (hr : gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) = r)
    {E : ℝ} (hE : |val r - a2F (val y) (val x) / Real.pi| ≤ E) :
    Fin64 (atan2pG gen y x) ∧ |val (atan2pG gen y x) - atan2piR (val y) (val x)| ≤ E ∧
      ulp (atan2piR (val y) (val x)) = ulp (a2F (val y) (val x) / Real.pi) := by
  rw [atan2pG_gen gen hy hx hy0 hx0 hr]
  unfold atan2piR
  rw [atan2R_sgn64 hy hy0 hx0]
  obtain ⟨f, -, v⟩ := w64_abs hrf
  have hF : 0 ≤ a2F (val y) (val x) / Real.pi := div_nonneg (a2F_nonneg _ _) Real.pi_pos.le
  have k : |(|val r| - a2F (val y) (val x) / Real.pi)| ≤ E := by
    have := abs_abs_sub_abs_le_abs_sub (val r) (a2F (val y) (val x) / Real.pi)
    rw [abs_of_nonneg hF] at this
    exact this.trans hE
  split_ifs
  · refine ⟨f, ?_, by rw [one_mul]⟩
    rw [v, one_mul]; exact k
  · refine ⟨neg_fin f, ?_, by rw [neg_one_mul, neg_div, ulp_neg]⟩
    rw [val_neg f, v, show -|val r| - -1 * a2F (val y) (val x) / Real.pi =
      -(|val r| - a2F (val y) (val x) / Real.pi) by ring, abs_neg]
    exact k

end

end Mathri.Atanpi
