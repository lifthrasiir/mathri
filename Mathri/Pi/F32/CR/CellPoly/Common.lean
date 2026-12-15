/-
What the CellPoly `sinpif` and `cospif` share beyond the kernel: the binary32 word `a` of `|x|`
against the ranges of the program's branches, the integers and half-integers among large
binary32 values, the reduced argument at the exact points and off them (`pcRR_strict`,
`pcRR_int`, `pcRR_half`), and `±1` as a result in every mode (`pcOne_isRound`).
-/
module

public import Mathri.Pi.F32.CR.CellPoly.Near
public import Mathri.Pi.F32.CR.CellPoly.Path
public import Mathri.F32.Directed
public import Mathri.Pi.Spec
import Mathri.F32.Decode
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Grid
import Mathri.F32.Sign
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-! ## Words -/

/-- The word of `|x|` as the program reads it. -/
theorem pc_ax (x : Binary32) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
  F32.ax_toNat x

/-- The test `0 < a ≤ c` as the program writes it, `a - 1 < c` on 32 bits. -/
theorem pc_tiny_word (x : Binary32) (c : ℕ) (hc : c < 2 ^ 31) :
    ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 1#32).toNat < c ↔
      0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ c := by
  rw [BitVec.toNat_sub, pc_ax, show (1#32).toNat = 1 from rfl]
  have : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  omega

/-- A finite `x` has `a < 0x7f800000`, a NaN or infinity not. -/
theorem pc_fin_word (x : Binary32) :
    F32.Fin32 x ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
  rw [F32.Fin32, F32.fin_iff_word]
  have := F32.bits32_lt x
  omega

/-- `|x|` below the word `c`. -/
theorem pc_lt_word {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < c) : |F32.val x| < F32.wordAbs32 c :=
  (F32.word_cmp32 hx hc).1 h

/-- `|x|` from the word `c` up. -/
theorem pc_ge_word {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : F32.wordAbs32 c ≤ |F32.val x| := by
  rcases h.lt_or_eq with h | h
  · exact ((F32.word_cmp32 hx hc).2.2 h).le
  · exact ((F32.word_cmp32 hx hc).2.1 h.symm).ge

theorem pc_zero_word {x : Binary32} (hx : F32.Fin32 x) :
    F32.val x = 0 ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
  obtain ⟨-, -, h1, h2⟩ := F32.val_word_sign x hx
  exact ⟨F32.word_zero hx, h2⟩

theorem wordAbs_29 : F32.wordAbs32 0x31000000 = 2 ^ (-29 : ℤ) := by
  norm_num [F32.wordAbs32]

theorem wordAbs_14 : F32.wordAbs32 0x38800000 = 2 ^ (-14 : ℤ) := by
  norm_num [F32.wordAbs32]

theorem wordAbs_22 : F32.wordAbs32 0x4a800000 = 2 ^ 22 := by
  norm_num [F32.wordAbs32]

theorem wordAbs_23 : F32.wordAbs32 0x4b000000 = 2 ^ 23 := by
  norm_num [F32.wordAbs32]

theorem wordAbs_24 : F32.wordAbs32 0x4b800000 = 2 ^ 24 := by
  norm_num [F32.wordAbs32]

/-- The word of the zero with the sign of `x`. -/
theorem pc_zero_of (x : Binary32) :
    ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32).toNat : Binary32) =
      zeroOf32 x := by
  have hw := F32.bits32_lt x
  have hlt : ∀ v : BitVec 32, v.toNat < 2 ^ 32 := fun v => v.isLt
  rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (hlt _), F32.sign_mask32 _ hw, zeroOf32]
  split_ifs with h
  · rw [Nat.div_eq_of_lt h]; rfl
  · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 by omega]; rfl

/-! ## Large values -/

/-- From `2^22` up a binary32 is a multiple of `1/2`. -/
theorem pc_half_of_big {x : Binary32} (hx : F32.Fin32 x) (h : 2 ^ 22 ≤ |F32.val x|) :
    ∃ k : ℤ, 2 * F32.val x = k := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 22 (by
    rw [show (2 : ℝ) ^ (22 : ℤ) = 2 ^ 22 by norm_num]; exact h)
  exact ⟨n, by rw [hn]; norm_num; ring⟩

/-- From `2^23` up a binary32 is an integer. -/
theorem pc_int_of_big {x : Binary32} (hx : F32.Fin32 x) (h : 2 ^ 23 ≤ |F32.val x|) :
    ∃ k : ℤ, F32.val x = k := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 23 (by
    rw [show (2 : ℝ) ^ (23 : ℤ) = 2 ^ 23 by norm_num]; exact h)
  exact ⟨n, by rw [hn]; norm_num⟩

/-- A nonzero binary32 is at least `2^-149` in magnitude. -/
theorem pc_min {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    2 ^ (-149 : ℤ) ≤ |F32.val x| := by
  obtain ⟨n, e, hv, -, he⟩ := F32.onGrid_val hx
  rw [hv] at h0 ⊢
  have hn : n ≠ 0 := by rintro rfl; simp at h0
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    _ = 1 * 2 ^ e := (one_mul _).symm
    _ ≤ |(n : ℝ)| * 2 ^ e := mul_le_mul_of_nonneg_right h1 (by positivity)

/-! ## The reduced argument -/

/-- **Off the multiples of `1/2`**, `0 < r < 1/2` for both functions. -/
theorem pcRR_strict (cos : Bool) {A : ℝ} {K : ℤ} (hK : |A - K| ≤ 1)
    (h2 : ∀ k : ℤ, 2 * A ≠ k) : 0 < pcRR cos (A - K) ∧ pcRR cos (A - K) < 1 / 2 := by
  have ht : ∀ j : ℤ, A - K ≠ j / 2 := fun j e => h2 (2 * K + j) (by push_cast; linarith [e])
  have h0 : A - K ≠ 0 := by have := ht 0; simpa using this
  have hp : 0 < |A - K| := abs_pos.2 h0
  have h1 : |A - K| < 1 := by
    refine lt_of_le_of_ne hK fun e => ?_
    rcases abs_eq (zero_le_one) |>.1 e with e | e
    · exact ht 2 (by rw [e]; norm_num)
    · exact ht (-2) (by rw [e]; norm_num)
  have hh : 1 / 2 - |A - K| ≠ 0 := fun e => by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 (by linarith : |A - K| = 1 / 2) with e | e
    · exact ht 1 (by rw [e]; norm_num)
    · exact ht (-1) (by rw [e]; norm_num)
  have a1 : abs (1 / 2 - |A - K|) < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have a2 : 0 < abs (1 / 2 - |A - K|) := abs_pos.2 hh
  cases cos
  · simp only [pcRR, Bool.false_eq_true, ite_false]; constructor <;> linarith
  · simp only [pcRR, ite_true]; exact ⟨a2, a1⟩

/-- **At an integer**: `sinpi`'s `r` is `0`, `cospi`'s `1/2`. -/
theorem pcRR_int {A : ℝ} {K : ℤ} (hK : |A - K| ≤ 1) {n : ℤ} (hA : A = n) :
    pcRR false (A - K) = 0 ∧ pcRR true (A - K) = 1 / 2 := by
  have e : A - K = ((n - K : ℤ) : ℝ) := by rw [hA]; push_cast; ring
  rw [e] at hK ⊢
  have hj : |n - K| ≤ 1 := by rw [← Int.cast_abs] at hK; exact_mod_cast hK
  have : |((n - K : ℤ) : ℝ)| = 0 ∨ |((n - K : ℤ) : ℝ)| = 1 := by
    rw [← Int.cast_abs]
    rcases (show |n - K| = 0 ∨ |n - K| = 1 by have := abs_nonneg (n - K); omega) with h | h <;>
      rw [h] <;> simp
  simp only [pcRR, Bool.false_eq_true, ite_false, ite_true]
  rcases this with h | h <;> rw [h] <;> norm_num

/-- **At a half-integer**: `sinpi`'s `r` is `1/2`, `cospi`'s `0`. -/
theorem pcRR_half {A : ℝ} {K : ℤ} (hK : |A - K| ≤ 1) {n : ℤ} (hA : A = n + 1 / 2) :
    pcRR false (A - K) = 1 / 2 ∧ pcRR true (A - K) = 0 := by
  have e : A - K = ((n - K : ℤ) : ℝ) + 1 / 2 := by rw [hA]; push_cast; ring
  rw [e] at hK ⊢
  obtain ⟨l1, l2⟩ := abs_le.1 hK
  have j1 : n - K < 1 := by
    have : ((n - K : ℤ) : ℝ) < 1 := by linarith
    exact_mod_cast this
  have j2 : -2 < n - K := by
    have : (-2 : ℝ) < ((n - K : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have : |((n - K : ℤ) : ℝ) + 1 / 2| = 1 / 2 := by
    rcases (show n - K = 0 ∨ n - K = -1 by omega) with h | h <;> rw [h] <;> norm_num
  simp only [pcRR, Bool.false_eq_true, ite_false, ite_true]
  rw [this]; norm_num

/-! ## `±1` -/

theorem pcOne_spec (sg : BitVec 32) :
    F32.Fin32 (pcOne sg) ∧ F32.val (pcOne sg) = pcSgn sg := by
  unfold pcOne pcSgn
  split_ifs
  · have h := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
    push_cast at h; exact h
  · have h := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
    push_cast at h; exact h

/-- `±1` is its own rounding in every mode. -/
theorem pcOne_isRound (m : Mode) (sg : BitVec 32) {v : ℝ} (hv : v = pcSgn sg) :
    F32.IsRound m v (pcOne sg) := by
  obtain ⟨hf, hval⟩ := pcOne_spec sg
  have hr : Model.roundAt F32.fmt v m = v := by
    rw [hv, ← hval]
    exact Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 (F32.onGrid_val hf)) m
  have h1 : |v| = 1 := by
    rw [hv]; unfold pcSgn; split_ifs <;> simp
  unfold F32.IsRound
  have hle : |v| ≤ F32.maxR := by rw [h1, F32.maxR, F32.posMax_eq]; norm_num
  rw [hr]; simp only [hle, ↓reduceIte]
  refine ⟨hf, by rw [hval, hv], fun h0 => ?_⟩
  rw [h0, abs_zero] at h1; exact absurd h1 (by norm_num)

end Mathri.Pi
