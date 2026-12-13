/-
The reduction of the accurate path of the correctly rounded binary64 `exp2`: on a finite `x` with
`-1075 < x < 1024` and `|x| ≥ 2^-56`, the exponent field `E` of its word lies in `[967, 1033]`
and `a64Red` gives `(x + 2048)·2^128` exactly, so `ie' = ⌊Y/2^128⌋ = ⌊x⌋ + 2048` lies in
`[973, 3071]`.
-/
module

public import Mathri.Exp2.F64.CR.Acc
public import Mathri.Sin.F64.CR.AccOut

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- **The reduction is exact**: `a64Red w = (x + 2048)·2^128`. -/
theorem a64Red_spec {x : Binary64} (hx : Fin64 x) (hlo : -1075 < val x) (hhi : val x < 1024)
    (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    967 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ∧ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≤ 1033 ∧
      ((a64Red (ExecFloat.Binary.toNatBits x) : ℕ) : ℝ) = (val x + 2048) * 2 ^ 128 := by
  obtain ⟨hE1, -, -, -⟩ := Mathri.F64.acc_word_input_k (k := 56) (by norm_num) hx htiny
  have hv := val_of_word x hx (by omega)
  have hw64 := toNatBits_lt64 x
  unfold a64Red
  simp only
  set w := ExecFloat.Binary.toNatBits x with hw
  set E := w / 2 ^ 52 % 2048 with hE
  set m := 2 ^ 52 + w % 2 ^ 52 with hm
  set M : ℝ := (m : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 1075) with hM
  have hM0 : 0 < M := by positivity
  have hm52 : 2 ^ 52 ≤ m := by omega
  have hvx : val x = (if w / 2 ^ 63 = 1 then -1 else 1) * M := by rw [hv, hM, mul_assoc]
  have habs : |val x| = M := by
    rw [hvx]; split_ifs <;> simp [abs_of_pos hM0]
  have hM2048 : M < 2048 := by
    rw [← habs]; exact abs_lt.2 ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have hE2 : E ≤ 1033 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ 52 ≤ m := by exact_mod_cast hm52
    have h2 : (2 : ℝ) ^ (-41 : ℤ) ≤ 2 ^ ((E : ℤ) - 1075) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ 52 * 2 ^ (-41 : ℤ) ≤ M := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (2 : ℝ) ^ 52 * 2 ^ (-41 : ℤ) = 2048 := by norm_num
    linarith only [h3, h4, hM2048]
  refine ⟨hE1, hE2, ?_⟩
  have hX : ((m * 2 ^ (E - 947) : ℕ) : ℝ) = M * 2 ^ 128 := by
    have hp : (2 : ℝ) ^ (E - 947) = 2 ^ ((E : ℤ) - 1075) * 2 ^ 128 := by
      rw [← zpow_natCast, show ((E - 947 : ℕ) : ℤ) = ((E : ℤ) - 1075) + 128 by omega, zpow_add₀ (by norm_num)]
      norm_num
    push_cast
    rw [hp, hM]
    ring
  have hsgn : w / 2 ^ 63 % 2 = w / 2 ^ 63 := by omega
  rw [hsgn]
  split_ifs with hs
  · rw [ite_eq_left hs] at hvx
    have hXr : M * 2 ^ 128 ≤ 2 ^ 139 := by linarith only [hM2048]
    have hXle : m * 2 ^ (E - 947) ≤ 2 ^ 139 := by
      have : ((m * 2 ^ (E - 947) : ℕ) : ℝ) ≤ ((2 ^ 139 : ℕ) : ℝ) := by rw [hX, Nat.cast_pow, Nat.cast_ofNat]; exact hXr
      exact_mod_cast this
    rw [Nat.cast_sub hXle, hX, hvx]
    push_cast
    ring
  · rw [ite_eq_right hs] at hvx
    push_cast at hX ⊢
    rw [hX, hvx]
    ring

/-- **The domain of the accurate path**: the exponent field of `x` lies in `[967, 1033]` and
`ie' = ⌊x⌋ + 2048` in `[973, 3071]`. -/
theorem a64_domain {D : A64Data} {x : Binary64} (hx : Fin64 x) (hlo : -1075 < val x) (hhi : val x < 1024)
    (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    967 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ∧ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≤ 1033 ∧
      973 ≤ (a64Ker D (ExecFloat.Binary.toNatBits x)).2 ∧ (a64Ker D (ExecFloat.Binary.toNatBits x)).2 ≤ 3071 := by
  obtain ⟨h1, h2, hY⟩ := a64Red_spec hx hlo hhi htiny
  refine ⟨h1, h2, ?_, ?_⟩
  · change 973 ≤ a64Red _ / 2 ^ 128
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have : ((973 * 2 ^ 128 : ℕ) : ℝ) ≤ a64Red (ExecFloat.Binary.toNatBits x) := by
      rw [hY]; push_cast; linarith only [hlo]
    exact_mod_cast this
  · change a64Red _ / 2 ^ 128 ≤ 3071
    rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul (by positivity)]
    have : (a64Red (ExecFloat.Binary.toNatBits x) : ℝ) < ((3072 * 2 ^ 128 : ℕ) : ℝ) := by
      rw [hY]; push_cast; linarith only [hhi]
    exact_mod_cast this

end Mathri.Exp2
