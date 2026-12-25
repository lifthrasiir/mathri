/-
`e^(±x²)` and `e^(-x²/2)` of a binary32 `x` as one binary64 in any rounding mode: `x²` is exact in
binary64 (48 bits), so is its half, and `Mathri.Exp.expE` gives the exponential within
`5·2^-54` of it. The kernels of `expx2f`, `expmx2f` and `npdff` and the exponential in that of
`ndtrf`.
-/
module

public import Mathri.Special.Ndtr.F32.Shell
import Mathri.F32.Cmp
import Mathri.F32.Grid
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Special.Ndtr

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Erf (erfA)
open Mathri.Exp (expE expEIR expEIR_evalM expE_spec)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

/-- `1/2` as a binary64 word. -/
def wHalf : Nat := 0x3fe0000000000000

/-- `x²` of the word `w`. -/
noncomputable def sqM (m : Mode) (w : BitVec 32) : Binary64 :=
  mul64M m (extM m (erfA w)) (extM m (erfA w))

/-- `x²`, on `w` in front of the context. -/
def sqIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .let_ "" (.ext (.ofBits (v# 0))) (.mul64 (v# 0) (v# 0))

/-- `a²` is exact in binary64 for a binary32 `a`, and so is its half. -/
private theorem sq_onGrid {x : Binary32} (hx : F32.Fin32 x) :
    OnGrid (F32.val x * F32.val x) ∧ OnGrid (F32.val x * F32.val x * (1 / 2)) := by
  obtain ⟨mm, ee, he, hm, hee⟩ := F32.onGrid_val hx
  have hb : |mm * mm| < 2 ^ 53 := by
    rw [abs_mul]
    have h0 : 0 ≤ |mm| := abs_nonneg _
    have : |mm| * |mm| < 2 ^ 24 * 2 ^ 24 := by nlinarith only [hm, h0]
    omega
  have e : F32.val x * F32.val x = ((mm * mm : ℤ) : ℝ) * 2 ^ (ee + ee) := by
    rw [he, zpow_add₀ (by norm_num)]; push_cast; ring
  refine ⟨e ▸ onGrid_of_int _ _ hb (by omega), ?_⟩
  have e' : F32.val x * F32.val x * (1 / 2) = ((mm * mm : ℤ) : ℝ) * 2 ^ (ee + ee - 1) := by
    rw [e, zpow_sub_one₀ (by norm_num)]; ring
  exact e' ▸ onGrid_of_int _ _ hb (by omega)

/-- **`x²` is exact** for `|x| < 16`. -/
theorem sqM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (ha : |F32.val x| < 16) :
    Fin64 (sqM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      val (sqM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) = F32.val x ^ 2 ∧
      F32.val x ^ 2 < 256 := by
  have hA : erfA (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = x := by
    unfold erfA
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x), ExecFloat.Binary.ofNatBits_toNatBits]
  obtain ⟨zf, zv⟩ := extM_spec m hx
  have h2 : F32.val x ^ 2 < 256 := by
    rw [← sq_abs]
    have := mul_self_lt_mul_self (abs_nonneg _) ha
    rw [pow_two]; linarith only [this]
  have hb : |val (extM m x) * val (extM m x)| ≤ 2 ^ (1023 : ℤ) := by
    rw [zv, abs_mul_self, ← pow_two]
    exact le_trans h2.le (by norm_num)
  obtain ⟨sf, sv⟩ := mulM_exact (m := m) zf zf hb (by rw [zv]; exact (sq_onGrid hx).1)
  unfold sqM
  rw [hA]
  exact ⟨sf, by rw [pow_two, ← zv]; exact sv, h2⟩

/-- The binary64 `1/2`. -/
theorem half_spec : Fin64 (f64w wHalf) ∧ val (f64w wHalf) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by unfold wHalf; decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

/-- `-x²/2` as computed. -/
noncomputable def hsqM (m : Mode) (w : BitVec 32) : Binary64 :=
  -(mul64M m (sqM m w) (f64w wHalf))

/-- `-x²/2`, on `w` in front of the context. -/
def hsqIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 := .neg64 (.mul64 sqIR (.f64 wHalf))

/-- **`-x²/2` is exact** for `|x| < 16`. -/
theorem hsqM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (ha : |F32.val x| < 16) :
    Fin64 (hsqM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      val (hsqM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) = -(F32.val x ^ 2 / 2) := by
  obtain ⟨sf, sv, h2⟩ := sqM_spec m hx ha
  have h0 : 0 ≤ F32.val x ^ 2 := by positivity
  obtain ⟨hf, hv⟩ := mulM_exact (m := m) sf half_spec.1
    (by rw [sv, half_spec.2, abs_of_nonneg (by positivity)]
        exact le_trans (by linarith only [h2] : F32.val x ^ 2 * (1 / 2) ≤ 256) (by norm_num))
    (by rw [sv, half_spec.2, pow_two]; exact (sq_onGrid hx).2)
  unfold hsqM
  refine ⟨neg_fin hf, ?_⟩
  rw [val_neg hf]
  have : val (mul64M m (sqM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) (f64w wHalf)) =
      F32.val x ^ 2 * (1 / 2) := by rw [← half_spec.2, ← sv]; exact hv
  rw [this]; ring

/-- **`e^(x²)`** within `5·2^-54` of it, for `|x| < 16`. -/
theorem expSq_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (ha : |F32.val x| < 16) :
    Fin64 (expE T512 m (sqM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) ∧
      |val (expE T512 m (sqM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) -
        Real.exp (F32.val x ^ 2)| ≤ 5 / 2 ^ 54 * Real.exp (F32.val x ^ 2) := by
  obtain ⟨sf, sv, h2⟩ := sqM_spec m hx ha
  have h0 : 0 ≤ F32.val x ^ 2 := by positivity
  obtain ⟨h1, h3, -⟩ := expE_spec tab512OK m sf (by
    rw [sv, abs_of_nonneg h0]; linarith only [h2])
  rw [sv] at h3
  exact ⟨h1, h3⟩

/-- **`e^(-x²)`** within `5·2^-54` of it, for `|x| < 16`. -/
theorem expNegSq_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (ha : |F32.val x| < 16) :
    Fin64 (expE T512 m (-(sqM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))) ∧
      |val (expE T512 m (-(sqM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))) -
        Real.exp (-F32.val x ^ 2)| ≤ 5 / 2 ^ 54 * Real.exp (-F32.val x ^ 2) := by
  obtain ⟨sf, sv, h2⟩ := sqM_spec m hx ha
  have h0 : 0 ≤ F32.val x ^ 2 := by positivity
  have hv := val_neg sf
  rw [sv] at hv
  obtain ⟨h1, h3, -⟩ := expE_spec tab512OK m (neg_fin sf) (by
    rw [hv, abs_neg, abs_of_nonneg h0]; linarith only [h2])
  rw [hv] at h3
  exact ⟨h1, h3⟩

/-- **`e^(-x²/2)`** within `5·2^-54` of it, for `|x| < 16`. -/
theorem expHalfSq_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (ha : |F32.val x| < 16) :
    Fin64 (expE T512 m (hsqM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) ∧
      |val (expE T512 m (hsqM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) -
        Real.exp (-(F32.val x ^ 2 / 2))| ≤ 5 / 2 ^ 54 * Real.exp (-(F32.val x ^ 2 / 2)) ∧
      (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (-(F32.val x ^ 2 / 2)) := by
  obtain ⟨-, -, h2⟩ := sqM_spec m hx ha
  obtain ⟨sf, sv⟩ := hsqM_spec m hx ha
  have h0 : 0 ≤ F32.val x ^ 2 := by positivity
  have h := expE_spec tab512OK m sf (by
    rw [sv, abs_neg, abs_of_nonneg (by positivity)]; linarith only [h2])
  rw [sv] at h
  exact h

/-! ## The words of a finite nonnegative binary32 -/

/-- The magnitude word of a nonnegative finite nonzero binary32 is its word. -/
theorem word_pos {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) :
    ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
  by_contra h
  have := (F32.val_word_sign x hx).2.1 (by omega)
  linarith only [this, hp]

/-- `x < v` from a word bound, for `0 < x`. -/
theorem lt_word {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    {v : ℝ} (hv : F32.wordAbs32 c = v) (h : ExecFloat.Binary.toNatBits x < c) : F32.val x < v := by
  have hw := word_pos hx hp
  have := Erfc.abs_lt_word hx hc hv (by rwa [Nat.mod_eq_of_lt hw])
  rwa [abs_of_pos hp] at this

/-- `v ≤ x` from a word bound, for `0 < x`. -/
theorem le_word {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    {v : ℝ} (hv : F32.wordAbs32 c = v) (h : c ≤ ExecFloat.Binary.toNatBits x) : v ≤ F32.val x := by
  have hw := word_pos hx hp
  have := Erfc.le_abs_word hx hc hv (by rwa [Nat.mod_eq_of_lt hw])
  rwa [abs_of_pos hp] at this

/-- `x ≤ v` from a word up to the bound, for `0 < x`. -/
theorem word_le {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) {c : ℕ}
    (hc : 2 ^ 23 ≤ c) {v : ℝ} (hv : F32.wordAbs32 c = v) (h : ExecFloat.Binary.toNatBits x ≤ c) :
    F32.val x ≤ v := by
  have hw := word_pos hx hp
  have hcmp := F32.word_cmp32 hx hc
  rw [hv, Nat.mod_eq_of_lt hw, abs_of_pos hp] at hcmp
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) c with h' | h'
  · exact (hcmp.1 h').le
  · exact (hcmp.2.1 (by omega)).le

/-- The magnitude word is positive for a nonzero binary32. -/
theorem word_ne0 {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 :=
  fun h => h0 ((F32.val_word_sign x hx).2.2.2 h)

/-! ## The programs' evaluation -/

theorem sqIR_evalM (m : Mode) {Γ : List Ty} (w : BitVec 32) (ρ : Env Γ) :
    (sqIR (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = sqM m w := rfl

theorem hsqIR_evalM (m : Mode) {Γ : List Ty} (w : BitVec 32) (ρ : Env Γ) :
    (hsqIR (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = hsqM m w := rfl

end Mathri.Special.Ndtr
