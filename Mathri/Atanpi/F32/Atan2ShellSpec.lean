/-
The shell of the binary32 `atan2pi` programs keeps the special values of C23 F.10.1.5
(`atan2pfS_ends`: any function equal to `atan2pfS` off the general case), and on finite nonzero
`y`, `x` runs the general case with the sign of `y` (`atan2pfG_gen`, `atan2pfGI_gen`).
-/
module

public import Mathri.Atanpi.F32.Atan2Shell
import Mathri.Atan2.F32.Spec
import Mathri.F32.Class
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Atanpi

open FloatLib.Floats
open Mathri.F32 (nan32 wordOf Ends32 endsW bits32_lt nan32_isNaN nan_ax sign_mask32 word_not_nan
  word_inf word_fin word_zero word_nonzero not_nan_of_fin)
open Mathri.Atan2 (negEnds ax_nat ux_nat A2Ends)

/-! ## Words -/

private theorem sub1_lt (a : BitVec 32) (ha : a.toNat < 2 ^ 31) :
    (a - 1#32).toNat < (0x7f7fffff#32).toNat ↔ 1 ≤ a.toNat ∧ a.toNat < 0x7f800000 := by
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The general test on the words of `y`, `x`. -/
theorem general_eq (y x : Binary32) :
    a2pGeneral (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
      (decide (1 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 31 ∧
          ExecFloat.Binary.toNatBits y % 2 ^ 31 < 0x7f800000) &&
        decide (1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000)) := by
  have hy := ax_nat y
  have hx := ax_nat x
  have hy' : (wordOf y &&& 0x7fffffff#32).toNat < 2 ^ 31 := by rw [hy]; omega
  have hx' : (wordOf x &&& 0x7fffffff#32).toNat < 2 ^ 31 := by rw [hx]; omega
  unfold a2pGeneral
  congr 1
  · exact decide_eq_decide.2 (by rw [sub1_lt _ hy', hy])
  · exact decide_eq_decide.2 (by rw [sub1_lt _ hx', hx])

theorem general_of {y x : Binary32} (hy : F32.Fin32 y) (hx : F32.Fin32 x) (hy0 : F32.val y ≠ 0)
    (hx0 : F32.val x ≠ 0) :
    a2pGeneral (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) = true := by
  have h1 := word_fin hy
  have h2 := word_nonzero hy hy0
  have h3 := word_fin hx
  have h4 := word_nonzero hx hx0
  rw [general_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- A magnitude word with the sign of `y`. -/
private theorem xor_sg (M : BitVec 32) (hM : M.toNat < 2 ^ 31) (y : Binary32) :
    (M ^^^ (wordOf y &&& 0x80000000#32)).toNat =
      if decide (0x80000000 ≤ ExecFloat.Binary.toNatBits y) then M.toNat + 0x80000000 else M.toNat := by
  rw [sign_mask32 _ (bits32_lt y)]
  by_cases h : ExecFloat.Binary.toNatBits y < 2 ^ 31
  · have : ¬ 0x80000000 ≤ ExecFloat.Binary.toNatBits y := by omega
    simp only [h, ite_true, BitVec.xor_zero, this, decide_false, Bool.false_eq_true, ite_false]
  · have : 0x80000000 ≤ ExecFloat.Binary.toNatBits y := by omega
    simp only [h, ite_false, this, decide_true, ite_true]
    rw [F32.xor_sign_eq_add M hM, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega

/-! ## The special values -/

/-- The special magnitude on the numbers of `ux`, `ax`, `ay`. -/
def specN (ux ax ay : ℕ) : BitVec 32 :=
  if ay < 2139095040 then
    if ax < 2139095040 then
      if ay < 1 then (if ux < 2147483648 then 0#32 else wONEf) else wHALFf
    else (if ux < 2147483648 then 0#32 else wONEf)
  else if ax < 2139095040 then wHALFf
  else (if ux < 2147483648 then wQf else wQ3f)

private theorem special_eq (y x : Binary32) :
    a2pSpecial (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
      specN (ExecFloat.Binary.toNatBits x) (ExecFloat.Binary.toNatBits x % 2147483648)
        (ExecFloat.Binary.toNatBits y % 2147483648) := by
  have h32 : ExecFloat.Binary.toNatBits x % 4294967296 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (bits32_lt x)
  unfold a2pSpecial specN
  simp only [ax_nat, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, h32]

/-- The scalar shell on non-NaN words: a constant magnitude below `2^31` with the sign of `y`. -/
private theorem S_num {y x : Binary32} (hy : ExecFloat.Binary.isNaN y = false)
    (hx : ExecFloat.Binary.isNaN x = false) {M : BitVec 32} (hM : M.toNat < 2 ^ 31)
    (h : specN (ExecFloat.Binary.toNatBits x) (ExecFloat.Binary.toNatBits x % 2147483648)
        (ExecFloat.Binary.toNatBits y % 2147483648) = M) :
    atan2pfS y x = ExecFloat.Binary.ofNatBits
      (if decide (0x80000000 ≤ ExecFloat.Binary.toNatBits y) then M.toNat + 0x80000000 else M.toNat) := by
  have h1 := word_not_nan hy
  have h2 := word_not_nan hx
  unfold atan2pfS
  rw [ite_eq_left (by rw [ax_nat]; simp only [BitVec.toNat_ofNat]; omega),
    ite_eq_left (by rw [ax_nat]; simp only [BitVec.toNat_ofNat]; omega), special_eq, h, xor_sg M hM]

private theorem S_nan : ∀ y x : Binary32,
    (ExecFloat.Binary.isNaN y = true ∨ ExecFloat.Binary.isNaN x = true) →
      ExecFloat.Binary.isNaN (atan2pfS y x) = true := by
  intro y x h
  unfold atan2pfS
  rcases h with h | h
  · rw [ite_eq_right (nan_ax h)]; exact nan32_isNaN
  · dsimp only
    split_ifs with h1 h2
    · exact absurd h2 (nan_ax h)
    · exact nan32_isNaN
    · exact nan32_isNaN

/-- **The special values**: a function equal to `atan2pfS` off the general case keeps
`Atan2piEnds32`. -/
theorem atan2pfS_ends (F : Binary32 → Binary32 → Binary32)
    (hF : ∀ y x, a2pGeneral (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) = false →
      F y x = atan2pfS y x) :
    A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F32.val ExecFloat.Binary.toNatBits
      ExecFloat.Binary.ofNatBits a2pw32 F := by
  have ng : ∀ y x : Binary32, (ExecFloat.Binary.toNatBits y % 2 ^ 31 = 0 ∨
      0x7f800000 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 31 ∨ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 ∨
      0x7f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) → F y x = atan2pfS y x := by
    intro y x h
    refine hF y x ?_
    rw [general_eq]
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  unfold A2Ends
  simp only []
  refine ⟨fun y x h => ?_, ?_, ?_, ?_, ?_⟩
  · -- NaN
    have hng : ExecFloat.Binary.toNatBits y % 2 ^ 31 = 0 ∨
        0x7f800000 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 31 ∨ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 ∨
        0x7f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      rcases h with h | h
      · have := nan_ax h; rw [ax_nat] at this; simp only [BitVec.toNat_ofNat] at this; omega
      · have := nan_ax h; rw [ax_nat] at this; simp only [BitVec.toNat_ofNat] at this; omega
    rw [ng y x hng]; exact S_nan y x h
  · -- `y = ±0`
    intro y x hyf hy0 hxn
    have hyn := not_nan_of_fin hyf
    have hw := word_zero hyf hy0
    have hY : ExecFloat.Binary.toNatBits y % 2147483648 = 0 := by omega
    have hly := bits32_lt y
    rw [ng y x (.inl hw)]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2147483648
    · rw [S_num hyn hxn (M := 0#32) (by decide) (by rw [hY]; simp [specN, hs])]
      have : ¬ (2147483648 ≤ ExecFloat.Binary.toNatBits x) := by omega
      simp only [a2pw32, this, decide_false, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
      conv_rhs => rw [← ExecFloat.Binary.ofNatBits_toNatBits y]
      congr 1
      split_ifs with hc <;> simp only [decide_eq_true_eq] at hc <;> omega
    · rw [S_num hyn hxn (M := wONEf) (by decide) (by rw [hY]; simp [specN, hs])]
      have : 2147483648 ≤ ExecFloat.Binary.toNatBits x := by omega
      simp only [a2pw32, this, decide_true, ite_true]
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
    rw [ng y x (.inr (.inr (.inl h3))),
      S_num hyn hxn (M := wHALFf) (by decide) (by rw [hX]; simp [specN, hY1, hY2])]
    rfl
  · -- finite `y ≠ 0`, `x = ±∞`
    intro y x hyf hy0 ⟨hxf, hxn⟩
    have hyn := not_nan_of_fin hyf
    have h1 := word_fin hyf
    have h3 := word_inf hxf hxn
    have hX : ExecFloat.Binary.toNatBits x % 2147483648 = 2139095040 := by omega
    have hY1 : ExecFloat.Binary.toNatBits y % 2147483648 < 2139095040 := by omega
    rw [ng y x (.inr (.inr (.inr (by omega))))]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2147483648
    · rw [S_num hyn hxn (M := 0#32) (by decide) (by rw [hX]; simp [specN, hY1, hs])]
      have : ¬ (2147483648 ≤ ExecFloat.Binary.toNatBits x) := by omega
      simp only [a2pw32, this, decide_false, Bool.false_eq_true, ite_false]
      rfl
    · rw [S_num hyn hxn (M := wONEf) (by decide) (by rw [hX]; simp [specN, hY1, hs])]
      have : 2147483648 ≤ ExecFloat.Binary.toNatBits x := by omega
      simp only [a2pw32, this, decide_true, ite_true]
      rfl
  · -- `y = ±∞`
    intro y x ⟨hyf, hyn⟩ hxn
    have h1 := word_inf hyf hyn
    have hY : ExecFloat.Binary.toNatBits y % 2147483648 = 2139095040 := by omega
    rw [ng y x (.inr (.inl (by omega)))]
    by_cases hxf : ExecFloat.Binary.isFinite x = true
    · have h2 := word_fin hxf
      have hX1 : ExecFloat.Binary.toNatBits x % 2147483648 < 2139095040 := by omega
      rw [S_num hyn hxn (M := wHALFf) (by decide) (by rw [hY]; simp [specN, hX1])]
      simp only [hxf, ite_true, a2pw32]
      rfl
    · have hxf' : ExecFloat.Binary.isFinite x = false := by simpa using hxf
      have h2 := word_inf hxf' hxn
      have hX : ExecFloat.Binary.toNatBits x % 2147483648 = 2139095040 := by omega
      by_cases hs : ExecFloat.Binary.toNatBits x < 2147483648
      · rw [S_num hyn hxn (M := wQf) (by decide) (by rw [hY, hX]; simp [specN, hs])]
        have : ¬ (2147483648 ≤ ExecFloat.Binary.toNatBits x) := by omega
        simp only [hxf', a2pw32, this, decide_false, Bool.false_eq_true, ite_false]
        rfl
      · rw [S_num hyn hxn (M := wQ3f) (by decide) (by rw [hY, hX]; simp [specN, hs])]
        have : 2147483648 ≤ ExecFloat.Binary.toNatBits x := by omega
        simp only [hxf', a2pw32, this, decide_true, ite_true, Bool.false_eq_true, ite_false]
        rfl

theorem atan2pfG_ends (gen : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) :
    Atan2piEnds32 (atan2pfG gen) :=
  atan2pfS_ends _ fun y x h => by unfold atan2pfG; simp only [h, Bool.false_eq_true, ite_false]

theorem atan2pfGI_ends (gen : BitVec 32 → BitVec 32 → BitVec 32 → Ends32) :
    A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F32.val ExecFloat.Binary.toNatBits
      ExecFloat.Binary.ofNatBits a2pw32 (fun y x => (atan2pfGI gen y x).1) ∧
    A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F32.val ExecFloat.Binary.toNatBits
      ExecFloat.Binary.ofNatBits a2pw32 (fun y x => (atan2pfGI gen y x).2.1) :=
  ⟨atan2pfS_ends _ fun y x h => by unfold atan2pfGI; simp only [h, Bool.false_eq_true, ite_false],
    atan2pfS_ends _ fun y x h => by unfold atan2pfGI; simp only [h, Bool.false_eq_true, ite_false]⟩

/-! ## The general case -/

/-- On finite nonzero `y`, `x`, the shell runs `gen` and puts the sign of `y` back. -/
theorem atan2pfG_gen (gen : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) {y x : Binary32}
    (hy : F32.Fin32 y) (hx : F32.Fin32 x) (hy0 : F32.val y ≠ 0) (hx0 : F32.val x ≠ 0) {z : Binary32}
    (hz : gen (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) :
    atan2pfG gen y x = F32.sgnOr z (wordOf y) := by
  unfold atan2pfG
  simp only [general_of hy hx hy0 hx0, ite_true, hz]
  rfl

theorem atan2pfGI_gen (gen : BitVec 32 → BitVec 32 → BitVec 32 → Ends32) {y x : Binary32}
    (hy : F32.Fin32 y) (hx : F32.Fin32 x) (hy0 : F32.val y ≠ 0) (hx0 : F32.val x ≠ 0) :
    atan2pfGI gen y x =
      let M := gen (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32)
      if ExecFloat.Binary.toNatBits y < 2 ^ 31 then M else negEnds M := by
  unfold atan2pfGI
  simp only [general_of hy hx hy0 hx0, ite_true, ux_nat]
  rfl

end Mathri.Atanpi
