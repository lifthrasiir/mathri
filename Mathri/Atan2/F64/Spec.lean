/-
The binary64 `atan2` shell (`Mathri.Atan2.atan2G`) keeps the special values of ISO C Annex F
(`atan2G_ends`), and on finite `x ≠ 0`, `y ≠ 0` puts the sign of `y` on the magnitude of the general
case: within `E` of `atan2(y, x)` for a magnitude within `E` of `a2F` (`shell64_close`), and
`RN(atan2(y, x))` for `RN(a2F)` (`shell64_rn`).
-/
module

public import Mathri.Atan2.F64.Gen
public import Mathri.Atan2.Spec
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (wPI2h wPIh)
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
private theorem atan2G_num {y x : Binary64} (hy : ExecFloat.Binary.isNaN y = false)
    (hx : ExecFloat.Binary.isNaN x = false) :
    atan2G gen y x = ExecFloat.Binary.ofNatBits
      (((bits64 (a2Mag gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
          (bits64 y &&& 0x7fffffffffffffff#64)) &&& 0x7fffffffffffffff#64) |||
        (bits64 y &&& 0x8000000000000000#64)).toNat) := by
  have h1 := w64_not_nan hy
  have h2 := w64_not_nan hx
  unfold atan2G
  rw [ite_eq_left (by rw [sp64_absW]; simp only [BitVec.toNat_ofNat]; omega),
    ite_eq_left (by rw [sp64_absW]; simp only [BitVec.toNat_ofNat]; omega)]

private theorem atan2G_nan : ∀ y x : Binary64,
    (ExecFloat.Binary.isNaN y = true ∨ ExecFloat.Binary.isNaN x = true) →
      ExecFloat.Binary.isNaN (atan2G gen y x) = true := by
  intro y x h
  unfold atan2G
  rcases h with h | h
  · rw [ite_eq_right (w64_nan_ax h)]; exact sp64_isNaN_nan
  · dsimp only
    split_ifs with h1 h2
    · exact absurd h2 (w64_nan_ax h)
    · exact sp64_isNaN_nan
    · exact sp64_isNaN_nan

/-- A special magnitude `w < 2^63`, with the sign of `y`. -/
private theorem num_sg64 {y x : Binary64} (hy : ExecFloat.Binary.isNaN y = false)
    (hx : ExecFloat.Binary.isNaN x = false) {w : ℕ} (hw : w < 2 ^ 63)
    (h : a2Mag gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
      (bits64 y &&& 0x7fffffffffffffff#64) = d64 w) :
    atan2G gen y x = ExecFloat.Binary.ofNatBits
      (if decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits y) then w + 2 ^ 63 else w) := by
  rw [atan2G_num gen hy hx, h]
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

/-- The magnitude of `a2Mag` on the numbers of `ux`, `ax`, `ay`, around `g`. -/
def magN64 (g : Binary64) (ux ax ay : ℕ) : Binary64 :=
  if ay < 0x7ff0000000000000 then
    if ax < 0x7ff0000000000000 then
      if ay < 1 then (if ux < 2 ^ 63 then d64 wZero64 else d64 wPIh)
      else if ax < 1 then d64 wPI2h else g
    else (if ux < 2 ^ 63 then d64 wZero64 else d64 wPIh)
  else if ax < 0x7ff0000000000000 then d64 wPI2h
  else (if ux < 2 ^ 63 then d64 wPI4h else d64 wPI34h)

private theorem ends_mag64 (y x : Binary64) :
    a2Mag gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) =
      magN64 (gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64))
        (ExecFloat.Binary.toNatBits x) (ExecFloat.Binary.toNatBits x % 2 ^ 63)
        (ExecFloat.Binary.toNatBits y % 2 ^ 63) := by
  unfold a2Mag magN64
  rw [sp64_absW, sp64_absW, sp64_bits]
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]

private theorem magN64_y0 (g : Binary64) {ux ax ay : ℕ} (h0 : ay = 0) :
    magN64 g ux ax ay = if ux < 2 ^ 63 then d64 wZero64 else d64 wPIh := by
  unfold magN64; split_ifs <;> first | rfl | (exfalso; omega)

private theorem magN64_x0 (g : Binary64) {ux ax ay : ℕ} (hy0 : 0 < ay) (hy : ay < 0x7ff0000000000000)
    (hx : ax = 0) : magN64 g ux ax ay = d64 wPI2h := by
  unfold magN64; split_ifs <;> first | rfl | (exfalso; omega)

private theorem magN64_xinf (g : Binary64) {ux ax ay : ℕ} (hy : ay < 0x7ff0000000000000)
    (hx : ax = 0x7ff0000000000000) :
    magN64 g ux ax ay = if ux < 2 ^ 63 then d64 wZero64 else d64 wPIh := by
  unfold magN64; split_ifs <;> first | rfl | (exfalso; omega)

private theorem magN64_yinf (g : Binary64) {ux ax ay : ℕ} (hy : ay = 0x7ff0000000000000)
    (hx : ax < 0x7ff0000000000000) : magN64 g ux ax ay = d64 wPI2h := by
  unfold magN64; split_ifs <;> first | rfl | (exfalso; omega)

private theorem magN64_inf (g : Binary64) {ux ax ay : ℕ} (hy : ay = 0x7ff0000000000000)
    (hx : ax = 0x7ff0000000000000) :
    magN64 g ux ax ay = if ux < 2 ^ 63 then d64 wPI4h else d64 wPI34h := by
  unfold magN64; split_ifs <;> first | rfl | (exfalso; omega)

private theorem magN64_gen (g : Binary64) {ux ax ay : ℕ} (hy0 : 0 < ay) (hy : ay < 0x7ff0000000000000)
    (hx0 : 0 < ax) (hx : ax < 0x7ff0000000000000) : magN64 g ux ax ay = g := by
  unfold magN64; split_ifs <;> first | rfl | (exfalso; omega)

theorem atan2G_ends : Atan2Ends64 (atan2G gen) := by
  unfold Atan2Ends64 A2Ends
  simp only []
  refine ⟨atan2G_nan gen, ?_, ?_, ?_, ?_⟩
  · -- `y = ±0`
    intro y x hyf hy0 hxn
    have hyn := w64_not_nan_of_fin hyf
    have hw := w64_zero hyf hy0
    have hly := toNatBits_lt64 y
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [num_sg64 gen hyn hxn (w := 0) (by norm_num)
        (by rw [ends_mag64, magN64_y0 _ hw, ite_eq_left hs]; rfl)]
      have : ¬ (9223372036854775808 ≤ ExecFloat.Binary.toNatBits x) := by omega
      simp only [a2w64, this, decide_false, Bool.false_eq_true, ite_false]
      conv_rhs => rw [← ExecFloat.Binary.ofNatBits_toNatBits y]
      congr 1
      split_ifs with hc <;> simp only [decide_eq_true_eq] at hc <;> omega
    · rw [num_sg64 gen hyn hxn (w := wPIh) (by unfold wPIh; norm_num)
        (by rw [ends_mag64, magN64_y0 _ hw, ite_eq_right hs])]
      have : 9223372036854775808 ≤ ExecFloat.Binary.toNatBits x := by omega
      simp only [a2w64, this, decide_true, ite_true]
      rfl
  · -- finite `y ≠ 0`, `x = ±0`
    intro y x hyf hy0 hxf hx0
    have hyn := w64_not_nan_of_fin hyf
    have hxn := w64_not_nan_of_fin hxf
    have h1 := w64_fin hyf
    have h2 := w64_nonzero hyf hy0
    have h3 := w64_zero hxf hx0
    rw [num_sg64 gen hyn hxn (w := wPI2h) (by unfold wPI2h; norm_num)
      (by rw [ends_mag64, magN64_x0 _ (by omega) h1 h3])]
    rfl
  · -- finite `y ≠ 0`, `x = ±∞`
    intro y x hyf hy0 ⟨hxf, hxn⟩
    have hyn := w64_not_nan_of_fin hyf
    have h1 := w64_fin hyf
    have h2 := w64_nonzero hyf hy0
    have h3 := w64_inf hxf hxn
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [num_sg64 gen hyn hxn (w := 0) (by norm_num)
        (by rw [ends_mag64, magN64_xinf _ h1 h3, ite_eq_left hs]; rfl)]
      have : ¬ (9223372036854775808 ≤ ExecFloat.Binary.toNatBits x) := by omega
      simp only [a2w64, this, decide_false, Bool.false_eq_true, ite_false]
      rfl
    · rw [num_sg64 gen hyn hxn (w := wPIh) (by unfold wPIh; norm_num)
        (by rw [ends_mag64, magN64_xinf _ h1 h3, ite_eq_right hs])]
      have : 9223372036854775808 ≤ ExecFloat.Binary.toNatBits x := by omega
      simp only [a2w64, this, decide_true, ite_true]
      rfl
  · -- `y = ±∞`
    intro y x ⟨hyf, hyn⟩ hxn
    have h1 := w64_inf hyf hyn
    by_cases hxf : ExecFloat.Binary.isFinite x = true
    · have h2 := w64_fin hxf
      rw [num_sg64 gen hyn hxn (w := wPI2h) (by unfold wPI2h; norm_num)
        (by rw [ends_mag64, magN64_yinf _ h1 h2])]
      simp only [hxf, ite_true, a2w64]
      rfl
    · have hxf' : ExecFloat.Binary.isFinite x = false := by simpa using hxf
      have h2 := w64_inf hxf' hxn
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · rw [num_sg64 gen hyn hxn (w := wPI4h) (by unfold wPI4h; norm_num)
          (by rw [ends_mag64, magN64_inf _ h1 h2, ite_eq_left hs])]
        have : ¬ (9223372036854775808 ≤ ExecFloat.Binary.toNatBits x) := by omega
        simp only [hxf', a2w64, this, decide_false, Bool.false_eq_true, ite_false]
        rfl
      · rw [num_sg64 gen hyn hxn (w := wPI34h) (by unfold wPI34h; norm_num)
          (by rw [ends_mag64, magN64_inf _ h1 h2, ite_eq_right hs])]
        have : 9223372036854775808 ≤ ExecFloat.Binary.toNatBits x := by omega
        simp only [hxf', a2w64, this, decide_true, ite_true, Bool.false_eq_true, ite_false]
        rfl

end

/-! ## The general case -/

section
variable (gen : BitVec 64 → BitVec 64 → BitVec 64 → Binary64)

/-- On finite `x ≠ 0`, `y ≠ 0`, the shell runs `gen` and puts the sign of `y` on its magnitude. -/
private theorem atan2G_gen {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0)
    (hx0 : val x ≠ 0) {r : Binary64}
    (hr : gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) = r) :
    atan2G gen y x = if ExecFloat.Binary.toNatBits y < 2 ^ 63 then
      d64 (ExecFloat.Binary.toNatBits r % 2 ^ 63) else -(d64 (ExecFloat.Binary.toNatBits r % 2 ^ 63)) := by
  rw [atan2G_num gen (w64_not_nan_of_fin hy) (w64_not_nan_of_fin hx), ends_mag64]
  have h1 := w64_fin hy
  have h2 := w64_nonzero hy hy0
  have h3 := w64_fin hx
  have h4 := w64_nonzero hx hx0
  have hY2 : ¬ ExecFloat.Binary.toNatBits y % 2 ^ 63 < 1 := by omega
  have hX2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1 := by omega
  rw [magN64_gen _ (by omega) h1 (by omega) h3, hr]
  exact w64_cs r y

/-- `atan2` is `±a2F`, by the sign of `y`. -/
theorem atan2R_sgn64 {y x : Binary64} (hy : Fin64 y) (hy0 : val y ≠ 0) (hx0 : val x ≠ 0) :
    atan2R (val y) (val x) =
      (if ExecFloat.Binary.toNatBits y < 2 ^ 63 then 1 else -1) * a2F (val y) (val x) := by
  rw [Mathri.Real.atan2R_abs hy0 hx0]
  obtain ⟨s0, s1, -, -⟩ := val_word_sign y hy
  congr 1
  by_cases h : ExecFloat.Binary.toNatBits y < 2 ^ 63
  · rw [ite_eq_left (lt_of_le_of_ne (s0 h) (Ne.symm hy0)), ite_eq_left h]
  · rw [ite_eq_right (not_lt.2 (s1 (by omega))), ite_eq_right h]

/-- **The shell, within `E` of `a2F`**: a magnitude within `E` of `a2F` gives `atan2` within
`E`. -/
theorem shell64_close {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0)
    (hx0 : val x ≠ 0) {r : Binary64} (hrf : Fin64 r)
    (hr : gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) = r)
    {E : ℝ} (hE : |val r - a2F (val y) (val x)| ≤ E) :
    Fin64 (atan2G gen y x) ∧ |val (atan2G gen y x) - atan2R (val y) (val x)| ≤ E ∧
      ulp (atan2R (val y) (val x)) = ulp (a2F (val y) (val x)) := by
  rw [atan2G_gen gen hy hx hy0 hx0 hr, atan2R_sgn64 hy hy0 hx0]
  obtain ⟨f, -, v⟩ := w64_abs hrf
  have hF := a2F_nonneg (val y) (val x)
  have k : |(|val r| - a2F (val y) (val x))| ≤ E := by
    have := abs_abs_sub_abs_le_abs_sub (val r) (a2F (val y) (val x))
    rw [abs_of_nonneg hF] at this
    exact this.trans hE
  split_ifs
  · refine ⟨f, ?_, by rw [one_mul]⟩
    rw [v, one_mul]; exact k
  · refine ⟨neg_fin f, ?_, by rw [neg_one_mul, ulp_neg]⟩
    rw [val_neg f, v, show -|val r| - -1 * a2F (val y) (val x) = -(|val r| - a2F (val y) (val x)) by
      ring, abs_neg]
    exact k

/-- **The shell, `RN(a2F)`**: a magnitude `RN(a2F)` gives `RN(atan2)`. -/
theorem shell64_rn {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0)
    (hx0 : val x ≠ 0) {r : Binary64} (hrf : Fin64 r)
    (hrv : val r = Model.roundAt fmt (a2F (val y) (val x)))
    (hr : gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) = r) :
    Fin64 (atan2G gen y x) ∧
      val (atan2G gen y x) = Model.roundAt fmt (atan2R (val y) (val x)) := by
  rw [atan2G_gen gen hy hx hy0 hx0 hr, atan2R_sgn64 hy hy0 hx0]
  obtain ⟨f, -, v⟩ := w64_abs hrf
  have h0 : 0 ≤ val r := by
    rw [hrv]
    have := Model.roundAt_mono fmt (a2F_nonneg (val y) (val x))
    rwa [roundAt_of_onGrid (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num))] at this
  rw [abs_of_nonneg h0] at v
  split_ifs
  · exact ⟨f, by rw [v, hrv, one_mul]⟩
  · refine ⟨neg_fin f, ?_⟩
    rw [val_neg f, v, hrv, neg_one_mul, Model.roundAt_neg_nearest]

end

end Mathri.Atan2
