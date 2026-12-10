/-
`atan2f` (`Mathri.Atan2.atan2fG`) keeps its promises: the special values of ISO C Annex F
(`atan2fG_ends`), and on finite `x ≠ 0`, `y ≠ 0` the sign of `y` on the magnitude word
(`atan2fG_gen`). With the faithful tail, it is within an ulp (`atan2fG_p0`).
-/
import Mathri.Atan2.F32.Kernel
import Mathri.Atan2.Spec
import Mathri.Atan.F32.Spec

namespace Mathri.Atan2

set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (AtWords AtInst wordOf atB sgnOr sgnOr_eq sign_mask32 bits32_lt nan_ax nan32
  nan32_isNaN rnd_faithful)
open Mathri.Real (atan2R)

/-! ## Words -/

/-- Above the word of `∞` (without the sign bit), a NaN. -/
theorem nan_of_word {x : Binary32} (h : 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    ExecFloat.Binary.isNaN x = true := by
  obtain ⟨m, hm⟩ : ∃ m : Model F32.fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have hn : ExecFloat.Binary.isNaN x = m.isNaN := by rw [← hm]; rfl
  obtain ⟨-, hE, hF⟩ := F32.fields_of_word m
  have hlt := bits32_lt x
  have he : m.expField = 255 := by rw [hE, ← hb]; omega
  have hf : m.fracField ≠ 0 := by rw [hF, ← hb]; omega
  have henc : F32.fmt.encoding = .ieee := by decide
  have h255 : F32.fmt.expAllOnesNat = 255 := by decide
  rw [hn]
  simp [Model.isNaN, henc, Model.IEEE.isNaN, h255, he, hf]

theorem word_not_nan {x : Binary32} (h : ExecFloat.Binary.isNaN x = false) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x7f800000 := by
  by_contra hc; push Not at hc
  rw [nan_of_word hc] at h; exact Bool.noConfusion h

theorem word_inf {x : Binary32} (hf : ExecFloat.Binary.isFinite x = false)
    (hn : ExecFloat.Binary.isNaN x = false) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 := by
  have h1 := word_not_nan hn
  have h2 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra h; rw [(F32.fin_iff_word x).2 h] at hf; exact Bool.noConfusion hf
  have := bits32_lt x
  omega

theorem word_fin {x : Binary32} (hf : ExecFloat.Binary.isFinite x = true) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
  have h := (F32.fin_iff_word x).1 hf
  have := bits32_lt x
  omega

theorem word_zero {x : Binary32} (hf : ExecFloat.Binary.isFinite x = true) (h0 : F32.val x = 0) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
  obtain ⟨-, -, hnz, -⟩ := F32.val_word_sign x hf
  by_contra h; exact hnz h h0

theorem word_nonzero {x : Binary32} (hf : ExecFloat.Binary.isFinite x = true) (h0 : F32.val x ≠ 0) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
  obtain ⟨-, -, -, hz⟩ := F32.val_word_sign x hf
  exact fun h => h0 (hz h)

theorem ax_nat (x : Binary32) :
    (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
  Mathri.Sin.word_abs_toNat _ (bits32_lt x)

theorem ux_nat (x : Binary32) : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bits32_lt x)]

/-- A magnitude word with the sign of `y`. -/
theorem xor_sg (M : BitVec 32) (hM : M.toNat < 2 ^ 31) (y : Binary32) :
    (M ^^^ (wordOf y &&& 0x80000000#32)).toNat =
      if decide (0x80000000 ≤ ExecFloat.Binary.toNatBits y) then M.toNat + 0x80000000 else M.toNat := by
  rw [sign_mask32 _ (bits32_lt y)]
  by_cases h : ExecFloat.Binary.toNatBits y < 2 ^ 31
  · have : ¬ 0x80000000 ≤ ExecFloat.Binary.toNatBits y := by omega
    simp only [h, ite_true, BitVec.xor_zero, this, decide_false, Bool.false_eq_true, ite_false]
  · have : 0x80000000 ≤ ExecFloat.Binary.toNatBits y := by omega
    simp only [h, ite_false, this, decide_true, ite_true]
    have hb : M < 0x80000000#32 := by rw [BitVec.lt_def]; simpa using hM
    have e : M ^^^ 0x80000000#32 = M + 0x80000000#32 := by bv_decide
    rw [e, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega

/-! ## The special values -/

section
variable (gen : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32)

/-- The shell on non-NaN words, with the magnitude word and the sign of `y`. -/
theorem atan2fG_num {y x : Binary32} (hy : ExecFloat.Binary.isNaN y = false)
    (hx : ExecFloat.Binary.isNaN x = false) :
    atan2fG gen y x = ExecFloat.Binary.ofNatBits
      ((a2fMag gen (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) ^^^
        (wordOf y &&& 0x80000000#32)).toNat) := by
  have h1 := word_not_nan hy
  have h2 := word_not_nan hx
  unfold atan2fG
  rw [ite_eq_left (by rw [ax_nat]; simp only [BitVec.toNat_ofNat]; omega),
    ite_eq_left (by rw [ax_nat]; simp only [BitVec.toNat_ofNat]; omega)]

theorem atan2fG_nan : ∀ y x : Binary32,
    (ExecFloat.Binary.isNaN y = true ∨ ExecFloat.Binary.isNaN x = true) →
      ExecFloat.Binary.isNaN (atan2fG gen y x) = true := by
  intro y x h
  unfold atan2fG
  rcases h with h | h
  · rw [ite_eq_right (nan_ax h)]; exact nan32_isNaN
  · dsimp only
    split_ifs with h1 h2
    · exact absurd h2 (nan_ax h)
    · exact nan32_isNaN
    · exact nan32_isNaN

/-- The magnitude word of a special case is a constant below `2^31`; with the sign of `y`. -/
theorem num_sg {y x : Binary32} (hy : ExecFloat.Binary.isNaN y = false)
    (hx : ExecFloat.Binary.isNaN x = false) {M : BitVec 32} (hM : M.toNat < 2 ^ 31)
    (h : a2fMag gen (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) = M) :
    atan2fG gen y x = ExecFloat.Binary.ofNatBits
      (if decide (0x80000000 ≤ ExecFloat.Binary.toNatBits y) then M.toNat + 0x80000000 else M.toNat) := by
  rw [atan2fG_num gen hy hx, h, xor_sg M hM]

/-- The magnitude word of `a2fMag` on the numbers of `ux`, `ax`, `ay`, around `g`. -/
def magN (g : BitVec 32) (ux ax ay : ℕ) : BitVec 32 :=
  if ay < 2139095040 then
    if ax < 2139095040 then
      if ay < 1 then (if ux < 2147483648 then 0#32 else wPIf)
      else if ax < 1 then wPI2f else g
    else (if ux < 2147483648 then 0#32 else wPIf)
  else if ax < 2139095040 then wPI2f
  else (if ux < 2147483648 then wPI4f else wPI34f)

theorem ends_mag (y x : Binary32) :
    a2fMag gen (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
      magN (gen (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32))
        (ExecFloat.Binary.toNatBits x) (ExecFloat.Binary.toNatBits x % 2147483648)
        (ExecFloat.Binary.toNatBits y % 2147483648) := by
  have h32 : ExecFloat.Binary.toNatBits x % 4294967296 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (bits32_lt x)
  unfold a2fMag magN
  simp only [ax_nat, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, h32]

theorem not_nan_of_fin {x : Binary32} (h : ExecFloat.Binary.isFinite x = true) :
    ExecFloat.Binary.isNaN x = false := by
  cases hn : ExecFloat.Binary.isNaN x
  · rfl
  · exact absurd h (Mathri.Atan.nan_not_fin hn)

theorem atan2fG_ends : Atan2Ends32 (atan2fG gen) := by
  unfold Atan2Ends32 A2Ends
  simp only []
  refine ⟨atan2fG_nan gen, ?_, ?_, ?_, ?_⟩
  · -- `y = ±0`
    intro y x hyf hy0 hxn
    have hyn := not_nan_of_fin hyf
    have hw := word_zero hyf hy0
    have hY : ExecFloat.Binary.toNatBits y % 2147483648 = 0 := by omega
    have hly := bits32_lt y
    by_cases hs : ExecFloat.Binary.toNatBits x < 2147483648
    · rw [num_sg gen hyn hxn (M := 0#32) (by decide) (by rw [ends_mag, hY]; simp [magN, hs])]
      have : ¬ (2147483648 ≤ ExecFloat.Binary.toNatBits x) := by omega
      simp only [a2w32, this, decide_false, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
      conv_rhs => rw [← ExecFloat.Binary.ofNatBits_toNatBits y]
      congr 1
      split_ifs with hc <;> simp only [decide_eq_true_eq] at hc <;> omega
    · rw [num_sg gen hyn hxn (M := wPIf) (by decide) (by rw [ends_mag, hY]; simp [magN, hs])]
      have : 2147483648 ≤ ExecFloat.Binary.toNatBits x := by omega
      simp only [a2w32, this, decide_true, ite_true]
      rfl
  · -- finite `y ≠ 0`, `x = ±0`
    intro y x hyf hy0 hxf hx0
    have hyn := not_nan_of_fin hyf
    have hxn := not_nan_of_fin hxf
    have h1 := word_fin hyf
    have h2 := word_nonzero hyf hy0
    have h3 := word_zero hxf hx0
    have hX : ExecFloat.Binary.toNatBits x % 2147483648 = 0 := by omega
    have hY1 : ExecFloat.Binary.toNatBits y % 2147483648 < 2139095040 := by omega
    have hY2 : ¬ ExecFloat.Binary.toNatBits y % 2147483648 < 1 := by omega
    rw [num_sg gen hyn hxn (M := wPI2f) (by decide) (by rw [ends_mag, hX]; simp [magN, hY1, hY2])]
    rfl
  · -- finite `y ≠ 0`, `x = ±∞`
    intro y x hyf hy0 ⟨hxf, hxn⟩
    have hyn := not_nan_of_fin hyf
    have h1 := word_fin hyf
    have h3 := word_inf hxf hxn
    have hX : ExecFloat.Binary.toNatBits x % 2147483648 = 2139095040 := by omega
    have hY1 : ExecFloat.Binary.toNatBits y % 2147483648 < 2139095040 := by omega
    by_cases hs : ExecFloat.Binary.toNatBits x < 2147483648
    · rw [num_sg gen hyn hxn (M := 0#32) (by decide) (by rw [ends_mag, hX]; simp [magN, hY1, hs])]
      have : ¬ (2147483648 ≤ ExecFloat.Binary.toNatBits x) := by omega
      simp only [a2w32, this, decide_false, Bool.false_eq_true, ite_false]
      rfl
    · rw [num_sg gen hyn hxn (M := wPIf) (by decide) (by rw [ends_mag, hX]; simp [magN, hY1, hs])]
      have : 2147483648 ≤ ExecFloat.Binary.toNatBits x := by omega
      simp only [a2w32, this, decide_true, ite_true]
      rfl
  · -- `y = ±∞`
    intro y x ⟨hyf, hyn⟩ hxn
    have h1 := word_inf hyf hyn
    have hY : ExecFloat.Binary.toNatBits y % 2147483648 = 2139095040 := by omega
    by_cases hxf : ExecFloat.Binary.isFinite x = true
    · have h2 := word_fin hxf
      have hX1 : ExecFloat.Binary.toNatBits x % 2147483648 < 2139095040 := by omega
      rw [num_sg gen hyn hxn (M := wPI2f) (by decide) (by rw [ends_mag, hY]; simp [magN, hX1])]
      simp only [hxf, ite_true, a2w32]
      rfl
    · have hxf' : ExecFloat.Binary.isFinite x = false := by simpa using hxf
      have h2 := word_inf hxf' hxn
      have hX : ExecFloat.Binary.toNatBits x % 2147483648 = 2139095040 := by omega
      by_cases hs : ExecFloat.Binary.toNatBits x < 2147483648
      · rw [num_sg gen hyn hxn (M := wPI4f) (by decide) (by rw [ends_mag, hY, hX]; simp [magN, hs])]
        have : ¬ (2147483648 ≤ ExecFloat.Binary.toNatBits x) := by omega
        simp only [hxf', a2w32, this, decide_false, Bool.false_eq_true, ite_false]
        rfl
      · rw [num_sg gen hyn hxn (M := wPI34f) (by decide) (by rw [ends_mag, hY, hX]; simp [magN, hs])]
        have : 2147483648 ≤ ExecFloat.Binary.toNatBits x := by omega
        simp only [hxf', a2w32, this, decide_true, ite_true, Bool.false_eq_true, ite_false]
        rfl

end

/-! ## The general case -/

section
variable (gen : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32)

/-- On finite `x ≠ 0`, `y ≠ 0`, the shell runs `gen` and puts the sign of `y` back. -/
theorem atan2fG_gen {y x : Binary32} (hy : F32.Fin32 y) (hx : F32.Fin32 x) (hy0 : F32.val y ≠ 0)
    (hx0 : F32.val x ≠ 0) {z : Binary32}
    (hz : gen (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) :
    atan2fG gen y x = sgnOr z (wordOf y) := by
  rw [atan2fG_num gen (not_nan_of_fin hy) (not_nan_of_fin hx), ends_mag]
  have h1 := word_fin hy
  have h2 := word_nonzero hy hy0
  have h3 := word_fin hx
  have h4 := word_nonzero hx hx0
  have hY1 : ExecFloat.Binary.toNatBits y % 2147483648 < 2139095040 := by omega
  have hY2 : ¬ ExecFloat.Binary.toNatBits y % 2147483648 < 1 := by omega
  have hX1 : ExecFloat.Binary.toNatBits x % 2147483648 < 2139095040 := by omega
  have hX2 : ¬ ExecFloat.Binary.toNatBits x % 2147483648 < 1 := by omega
  simp only [magN, hY1, hY2, hX1, hX2, ite_true, ite_false, hz]
  rfl

/-- `atan2` is `±F`, by the sign of `y`. -/
theorem atan2R_sgn {y x : Binary32} (hy : F32.Fin32 y) (hy0 : F32.val y ≠ 0) (hx0 : F32.val x ≠ 0) :
    atan2R (F32.val y) (F32.val x) =
      (if ExecFloat.Binary.toNatBits y < 2 ^ 31 then 1 else -1) * a2fF (F32.val y) (F32.val x) := by
  rw [Mathri.Real.atan2R_abs hy0 hx0]
  obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign y hy
  congr 1
  by_cases h : ExecFloat.Binary.toNatBits y < 2 ^ 31
  · rw [ite_eq_left (lt_of_le_of_ne (hs0 h) (Ne.symm hy0)), ite_eq_left h]
  · rw [ite_eq_right (not_lt.2 (hs1 (by omega))), ite_eq_right h]

/-- The sign step on a finite `z`. -/
theorem sgnOr_val {y z : Binary32} (hz : F32.Fin32 z) :
    F32.Fin32 (sgnOr z (wordOf y)) ∧ F32.val (sgnOr z (wordOf y)) =
      (if ExecFloat.Binary.toNatBits y < 2 ^ 31 then 1 else -1) * F32.val z := by
  rw [sgnOr_eq]
  split_ifs
  · exact ⟨hz, by ring⟩
  · exact ⟨F32.neg_fin hz, by rw [F32.val_neg hz]; ring⟩

theorem a2fF_bnd (vy vx : ℝ) : 0 ≤ a2fF vy vx ∧ a2fF vy vx ≤ 4 := by
  have h0 : 0 ≤ Real.arctan (|vy| / |vx|) := Real.arctan_nonneg.2 (by positivity)
  have h1 := Real.arctan_lt_pi_div_two (|vy| / |vx|)
  have hp := Real.pi_lt_four
  have hp3 := Real.pi_gt_three
  unfold a2fF
  split_ifs <;> constructor <;> linarith only [h0, h1, hp, hp3]

/-- **The shell, within `E` of `F`**: a magnitude word within `E` of `F` gives `atan2` within `E`. -/
theorem shell_close {y x z : Binary32} (hy : F32.Fin32 y) (hx : F32.Fin32 x) (hy0 : F32.val y ≠ 0)
    (hx0 : F32.val x ≠ 0) (hzf : F32.Fin32 z)
    (hz : gen (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) :
    F32.Fin32 (atan2fG gen y x) ∧ |F32.val (atan2fG gen y x) - atan2R (F32.val y) (F32.val x)| =
      |F32.val z - a2fF (F32.val y) (F32.val x)| ∧
      F32.ulp (atan2R (F32.val y) (F32.val x)) = F32.ulp (a2fF (F32.val y) (F32.val x)) := by
  rw [atan2fG_gen gen hy hx hy0 hx0 hz, atan2R_sgn hy hy0 hx0]
  obtain ⟨f, v⟩ := sgnOr_val (y := y) hzf
  refine ⟨f, ?_, ?_⟩
  · rw [v]
    split_ifs
    · simp only [one_mul]
    · rw [show -1 * F32.val z - -1 * a2fF (F32.val y) (F32.val x) =
        -(F32.val z - a2fF (F32.val y) (F32.val x)) by ring, abs_neg]
  · split_ifs
    · rw [one_mul]
    · rw [neg_one_mul, Mathri.Sin.ulp_neg]

/-- The same for `RN(F)`. -/
theorem shell_rn {y x z : Binary32} (hy : F32.Fin32 y) (hx : F32.Fin32 x) (hy0 : F32.val y ≠ 0)
    (hx0 : F32.val x ≠ 0) (hzf : F32.Fin32 z)
    (hzv : F32.val z = Model.roundAt F32.fmt (a2fF (F32.val y) (F32.val x)))
    (hz : gen (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) :
    F32.Fin32 (atan2fG gen y x) ∧
      F32.val (atan2fG gen y x) = Model.roundAt F32.fmt (atan2R (F32.val y) (F32.val x)) := by
  rw [atan2fG_gen gen hy hx hy0 hx0 hz, atan2R_sgn hy hy0 hx0]
  obtain ⟨f, v⟩ := sgnOr_val (y := y) hzf
  refine ⟨f, ?_⟩
  rw [v, hzv]
  split_ifs
  · simp only [one_mul]
  · rw [neg_one_mul, neg_one_mul, Model.roundAt_neg_nearest]

end

/-! ## The faithful `atan2f` -/

/-- **`atan2f` within an ulp**, with no axiom. -/
theorem atan2fG_p0 {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) :
    Atan2Spec32 (atan2fG (a2fGen W a2fTailP0)) 0 := by
  refine ⟨fun y x hy hx hy0 hx0 => ?_, atan2fG_ends _⟩
  obtain ⟨hF0, hF4⟩ := a2fF_bnd (F32.val y) (F32.val x)
  obtain ⟨z, zf, ze, hz⟩ : ∃ z : Binary32, F32.Fin32 z ∧
      |F32.val z - a2fF (F32.val y) (F32.val x)| ≤ F32.ulp (a2fF (F32.val y) (F32.val x)) ∧
      a2fGen W a2fTailP0 (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z) := by
    rcases a2fGen_cases hI a2fTailP0 hx hy hx0 hy0 with ⟨z, zf, zv, hz⟩ |
        ⟨r, a, b, xpos, inv, rf, re, -, -, -, -, -, -, -, -, -, -, -, hz⟩
    · refine ⟨z, zf, ?_, hz⟩
      rw [zv]
      obtain ⟨c, -, hc, -, -⟩ := F32.ulp_spec (a2fF (F32.val y) (F32.val x))
      apply F32.faithful
      rw [sub_self, abs_zero, hc]; positivity
    · obtain ⟨f, e⟩ := rnd_faithful rf hF0 hF4 re
      exact ⟨_, f, e, hz⟩
  obtain ⟨f, e, hu⟩ := shell_close _ hy hx hy0 hx0 zf hz
  refine ⟨f, ?_⟩
  rw [e, hu, zpow_zero, one_mul]
  exact ze

end Mathri.Atan2
