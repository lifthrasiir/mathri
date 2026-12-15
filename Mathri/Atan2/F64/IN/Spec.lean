/-
**`atan2_in` encloses `atan2` strictly** (`Mathri.Atan2.atan2GIn_spec`, axiom
`Mathri.TMD.atan2_in_tmd`): the special words as `Atan2Spec64In` gives them, and on finite nonzero
`y`, `x` the general case (`a2GenIn_enclX` in `IN/GenSpec.lean`: the tiny branch, the clamps and the
tail) with the sign of `y`, which negates and swaps the ends word by word (`enclX_neg64`).
-/
module

public import Mathri.Atan2.F64.IN.Fn
public import Mathri.Atan2.Spec
import Mathri.Atan2.F64.Spec
import Mathri.Atan2.F64.IN.TMD
import Mathri.Atan2.F64.IN.TinyGrid
import Mathri.Atan2.F64.CR.TinyRound
import Mathri.Atan.F64.IN.Spec
import Mathri.Atan.F64.SpecWord
import Mathri.F64.EndsX
import Mathri.F64.EndsS
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.Real.PiBounds
public import Mathri.Atan2.F64.IN.GenSpec

@[expose] public section

namespace Mathri.Atan2

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Atan (A64CRWords A64K2OK wPI2h wPIh arc64InSel)

set_option exponentiation.threshold 2000

/-! ## The shell -/

section
variable (gen : BitVec 64 → BitVec 64 → BitVec 64 → Binary64 × Binary64)

private theorem nan_ax64 {x : Binary64} (h : ExecFloat.Binary.isNaN x = true) :
    ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000001#64).toNat := by
  have := sp64_nan_word h
  rw [sp64_absW]; simp only [BitVec.toNat_ofNat]; omega

/-- The shell on non-NaN words: the magnitude's ends, negated and swapped for a negative `y`. -/
private theorem atan2GIn_num {y x : Binary64} (hy : ExecFloat.Binary.isNaN y = false)
    (hx : ExecFloat.Binary.isNaN x = false) :
    atan2GIn gen y x =
      if ExecFloat.Binary.toNatBits y < 2 ^ 63 then
        a2MagIn gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64)
      else a2Neg (a2MagIn gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
        (bits64 y &&& 0x7fffffffffffffff#64)) := by
  have h1 := w64_not_nan hy
  have h2 := w64_not_nan hx
  unfold atan2GIn
  rw [ite_eq_left (by rw [sp64_absW]; simp only [BitVec.toNat_ofNat]; omega),
    ite_eq_left (by rw [sp64_absW]; simp only [BitVec.toNat_ofNat]; omega), sp64_bits]
  rfl

private theorem atan2GIn_nan : ∀ y x : Binary64,
    (ExecFloat.Binary.isNaN y = true ∨ ExecFloat.Binary.isNaN x = true) →
      ExecFloat.Binary.isNaN (atan2GIn gen y x).1 = true ∧
        ExecFloat.Binary.isNaN (atan2GIn gen y x).2 = true := by
  intro y x h
  unfold atan2GIn
  rcases h with h | h
  · rw [ite_eq_right (nan_ax64 h)]; exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩
  · dsimp only
    by_cases h1 : (bits64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000001#64).toNat
    · rw [ite_eq_left h1, ite_eq_right (nan_ax64 h)]; exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩
    · rw [ite_eq_right h1]; exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩

/-- The magnitude's ends on the numbers of `ux`, `ax`, `ay`, around `g`. -/
def magIN64 (g : Binary64 × Binary64) (ux ax ay : ℕ) : Binary64 × Binary64 :=
  if ay < 0x7ff0000000000000 then
    if ax < 0x7ff0000000000000 then
      if ay < 1 then (if ux < 2 ^ 63 then (d64 wZero64, d64 wZero64) else a2Up (d64 wPIh))
      else if ax < 1 then a2Up (d64 wPI2h) else g
    else (if ux < 2 ^ 63 then (d64 wZero64, d64 wZero64) else a2Up (d64 wPIh))
  else if ax < 0x7ff0000000000000 then a2Up (d64 wPI2h)
  else (if ux < 2 ^ 63 then a2Up (d64 wPI4h) else a2Up (d64 wPI34h))

private theorem magI_eq64 (y x : Binary64) :
    a2MagIn gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) =
      magIN64 (gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64))
        (ExecFloat.Binary.toNatBits x) (ExecFloat.Binary.toNatBits x % 2 ^ 63)
        (ExecFloat.Binary.toNatBits y % 2 ^ 63) := by
  unfold a2MagIn magIN64
  rw [sp64_absW, sp64_absW, sp64_bits]
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]

/-- Constant magnitude ends `[l, h]` with the sign of `y`. -/
private theorem num_sgI {y x : Binary64} (hy : ExecFloat.Binary.isNaN y = false)
    (hx : ExecFloat.Binary.isNaN x = false) {l h : ℕ} (hl : l < 2 ^ 63) (hh : h < 2 ^ 63)
    (hM : magIN64 (gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
        (bits64 y &&& 0x7fffffffffffffff#64))
      (ExecFloat.Binary.toNatBits x) (ExecFloat.Binary.toNatBits x % 2 ^ 63)
      (ExecFloat.Binary.toNatBits y % 2 ^ 63) = (d64 l, d64 h)) :
    atan2GIn gen y x =
      if decide (0x8000000000000000 ≤ ExecFloat.Binary.toNatBits y) then
        (ExecFloat.Binary.ofNatBits (h + 0x8000000000000000),
          ExecFloat.Binary.ofNatBits (l + 0x8000000000000000))
      else (ExecFloat.Binary.ofNatBits l, ExecFloat.Binary.ofNatBits h) := by
  rw [atan2GIn_num gen hy hx, magI_eq64, hM]
  by_cases hs : ExecFloat.Binary.toNatBits y < 2 ^ 63
  · have : ¬ 0x8000000000000000 ≤ ExecFloat.Binary.toNatBits y := by omega
    simp only [hs, ite_true, this, decide_false, Bool.false_eq_true, ite_false]
  · have : 0x8000000000000000 ≤ ExecFloat.Binary.toNatBits y := by omega
    simp only [hs, ite_false, this, decide_true, ite_true]
    rw [a2Neg_eq (by rw [toNatBits_ofNatBits_lt _ (by omega)]; exact hl)
      (by rw [toNatBits_ofNatBits_lt _ (by omega)]; exact hh)]
    simp only [toNatBits_ofNatBits_lt _ (show l < 2 ^ 64 by omega),
      toNatBits_ofNatBits_lt _ (show h < 2 ^ 64 by omega)]
    rfl

end

/-- The special magnitudes from the cases on the words. -/
local macro "magI_tac" : tactic =>
  `(tactic| (unfold magIN64; split_ifs <;> first | (exfalso; omega) | assumption | rfl))

/-- **`atan2_in`**: strict ends on finite nonzero `y`, `x`, and the special ends. -/
theorem atan2GIn_spec {W : A64CRWords} (hK : A64K2OK W)
    {acc : Binary64 → Binary64 → Bool → Bool → Binary64} (hacc : A2AccInSpec acc) :
    Atan2Spec64In (atan2GIn (a2GenIn fm W acc)) := by
  set gen := a2GenIn fm W acc with hgen
  have u2 := a2Up_eq wPI2h (by unfold wPI2h; norm_num)
  have u1 := a2Up_eq wPIh (by unfold wPIh; norm_num)
  have u4 := a2Up_eq wPI4h (by unfold wPI4h; norm_num)
  have u34 := a2Up_eq wPI34h (by unfold wPI34h; norm_num)
  have z0 : (d64 wZero64, d64 wZero64) = (d64 0, d64 0) := rfl
  unfold Atan2Spec64In
  simp only []
  refine ⟨?_, atan2GIn_nan gen, ?_, ?_, ?_, ?_⟩
  · -- finite nonzero `y`, `x`
    intro y x hy hx hy0 hx0
    have h1 := w64_fin hy
    have h2 := w64_nonzero hy hy0
    have h3 := w64_fin hx
    have h4 := w64_nonzero hx hx0
    rw [atan2GIn_num gen (w64_not_nan_of_fin hy) (w64_not_nan_of_fin hx), magI_eq64]
    have hm : magIN64 (gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
        (bits64 y &&& 0x7fffffffffffffff#64)) (ExecFloat.Binary.toNatBits x)
        (ExecFloat.Binary.toNatBits x % 2 ^ 63) (ExecFloat.Binary.toNatBits y % 2 ^ 63) =
        gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) := by
      unfold magIN64; split_ifs <;> first | rfl | (exfalso; omega)
    rw [hm]
    have hE := a2GenIn_enclX (fm := fm) hK hacc hy hx hy0 hx0
    rw [← hgen] at hE
    have hF0 : 0 < a2F (val y) (val x) := by
      have hq : 0 < |val y| / |val x| := div_pos (abs_pos.2 hy0) (abs_pos.2 hx0)
      have h0 := Real.arctan_pos.2 hq
      have h1 := Real.arctan_lt_pi_div_two (|val y| / |val x|)
      have hp := Real.pi_pos
      unfold a2F; split_ifs <;> linarith
    rw [atan2R_sgn64 hy hy0 hx0]
    split_ifs with hs
    · rw [one_mul]; exact hE
    · rw [neg_one_mul]
      obtain ⟨wl, wh⟩ := ends_words hE hF0
      rw [a2Neg_eq wl wh]
      refine enclX_neg64 wl wh ?_ hF0
      rwa [show ∀ z : Binary64, d64 (ExecFloat.Binary.toNatBits z) = z from
        fun z => ExecFloat.Binary.ofNatBits_toNatBits z,
        show ∀ z : Binary64, d64 (ExecFloat.Binary.toNatBits z) = z from
        fun z => ExecFloat.Binary.ofNatBits_toNatBits z]
  · -- `y = ±0`
    intro y x hyf hy0 hxn
    have hw := w64_zero hyf hy0
    have hly := toNatBits_lt64 y
    have hyn := w64_not_nan_of_fin hyf
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have : ¬ (0x8000000000000000 ≤ ExecFloat.Binary.toNatBits x) := by omega
      rw [num_sgI gen hyn hxn (l := 0) (h := 0) (by norm_num) (by norm_num) (by magI_tac)]
      simp only [this, decide_false, Bool.false_eq_true, ite_false]
      by_cases hsy : 0x8000000000000000 ≤ ExecFloat.Binary.toNatBits y
      · have e : ExecFloat.Binary.toNatBits y = 0x8000000000000000 := by omega
        simp only [hsy, decide_true, ite_true, zero_add]
        rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]
      · have e : ExecFloat.Binary.toNatBits y = 0 := by omega
        simp only [hsy, decide_false, Bool.false_eq_true, ite_false]
        rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]
    · have : 0x8000000000000000 ≤ ExecFloat.Binary.toNatBits x := by omega
      rw [num_sgI gen hyn hxn (l := wPIh) (h := wPIh + 1) (by unfold wPIh; norm_num)
        (by unfold wPIh; norm_num) (by magI_tac)]
      simp only [this, decide_true, ite_true]
      rfl
  · -- finite `y ≠ 0`, `x = ±0`
    intro y x hyf hy0 hxf hx0
    have h1 := w64_fin hyf
    have h2 := w64_nonzero hyf hy0
    have h3 := w64_zero hxf hx0
    have hY1 : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x7ff0000000000000 := h1
    have hY2 : ¬ ExecFloat.Binary.toNatBits y % 2 ^ 63 < 1 := by omega
    rw [num_sgI gen (w64_not_nan_of_fin hyf) (w64_not_nan_of_fin hxf) (l := wPI2h) (h := wPI2h + 1)
      (by unfold wPI2h; norm_num) (by unfold wPI2h; norm_num)
      (by magI_tac)]
    rfl
  · -- finite `y ≠ 0`, `x = ±∞`
    intro y x hyf hy0 ⟨hxf, hxn⟩
    have h1 := w64_fin hyf
    have h3 := w64_inf hxf hxn
    have hyn := w64_not_nan_of_fin hyf
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have : ¬ (0x8000000000000000 ≤ ExecFloat.Binary.toNatBits x) := by omega
      rw [num_sgI gen hyn hxn (l := 0) (h := 0) (by norm_num) (by norm_num) (by magI_tac)]
      simp only [this, decide_false, Bool.false_eq_true, ite_false]
    · have : 0x8000000000000000 ≤ ExecFloat.Binary.toNatBits x := by omega
      rw [num_sgI gen hyn hxn (l := wPIh) (h := wPIh + 1) (by unfold wPIh; norm_num)
        (by unfold wPIh; norm_num) (by magI_tac)]
      simp only [this, decide_true, ite_true]
      rfl
  · -- `y = ±∞`
    intro y x ⟨hyf, hyn⟩ hxn
    have h1 := w64_inf hyf hyn
    by_cases hxf : ExecFloat.Binary.isFinite x = true
    · have h2 := w64_fin hxf
      rw [num_sgI gen hyn hxn (l := wPI2h) (h := wPI2h + 1) (by unfold wPI2h; norm_num)
        (by unfold wPI2h; norm_num) (by magI_tac)]
      simp only [hxf, ite_true]
      rfl
    · have hxf' : ExecFloat.Binary.isFinite x = false := by simpa using hxf
      have h2 := w64_inf hxf' hxn
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · have : ¬ (0x8000000000000000 ≤ ExecFloat.Binary.toNatBits x) := by omega
        rw [num_sgI gen hyn hxn (l := wPI4h) (h := wPI4h + 1) (by unfold wPI4h; norm_num)
          (by unfold wPI4h; norm_num) (by magI_tac)]
        simp only [hxf', this, decide_false, Bool.false_eq_true, ite_false]
        rfl
      · have : 0x8000000000000000 ≤ ExecFloat.Binary.toNatBits x := by omega
        rw [num_sgI gen hyn hxn (l := wPI34h) (h := wPI34h + 1) (by unfold wPI34h; norm_num)
          (by unfold wPI34h; norm_num) (by magI_tac)]
        simp only [hxf', this, decide_true, ite_true, Bool.false_eq_true, ite_false]
        rfl

end Mathri.Atan2
