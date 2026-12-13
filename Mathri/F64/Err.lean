/-
Error propagation for binary64 in round-to-nearest: bounds of products and sums of perturbed reals
(`err_mul`, `err_rnd`, `pm`), and one rounded operation whose operands are bounded: finite, within
`u·|z| + η` of the exact result `z`, and at most `2|z| + 1` (`rn_add`, `rn_sub`, `rn_mul`, `rn_fma`,
`rn_div`). With `u` and `η` as numerals (`u_eq`, `η_le`, `weaken_η`) the bounds stay linear, which
is what `linarith` needs.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## Error propagation on real numbers -/

theorem err_mul {x x' y y' a b X Y : ℝ} (hx : |x - x'| ≤ a) (hy : |y - y'| ≤ b) (hX : |x'| ≤ X)
    (hY : |y| ≤ Y) : |x * y - x' * y'| ≤ a * Y + X * b := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hx hY (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hX hy (abs_nonneg _) ((abs_nonneg _).trans hX))

theorem err_rnd {r z z' a U E : ℝ} (hU : 0 ≤ U) (h : |r - z| ≤ U * |z| + E) (hz : |z - z'| ≤ a) :
    |r - z'| ≤ a + U * (|z'| + a) + E := by
  have h1 : |z| ≤ |z'| + a := by have := abs_sub_abs_le_abs_sub z z'; linarith
  have h2 : U * |z| ≤ U * (|z'| + a) := mul_le_mul_of_nonneg_left h1 hU
  have e : r - z' = (r - z) + (z - z') := by ring
  rw [e]; exact (abs_add_le _ _).trans (by linarith)

theorem pm {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem abs_le_of_sub {x y a : ℝ} (h : |x - y| ≤ a) : |x| ≤ |y| + a := by
  have := abs_sub_abs_le_abs_sub x y; linarith

theorem abs_add4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_add_le (a + b + c) d
  have h2 := abs_add_le (a + b) c
  have h3 := abs_add_le a b
  linarith

theorem u_eq : u = 1 / 9007199254740992 := by norm_num
theorem η_le : η ≤ 1 / 2 ^ 200 := by
  rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- An operation error with `η` replaced by the numeral `2^-200`. -/
theorem weaken_η {x z : ℝ} (h : |x - z| ≤ u * |z| + η) :
    |x - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200 := by
  have := η_le; rw [u_eq] at h; linarith

/-! ## One rounded operation -/

theorem two64_le : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- One rounded multiplication: finite, within `u·|z| + η`, and at most `2|z| + 1`. -/
theorem rn_mul {a b : Binary64} {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A)
    (hB : |val b| ≤ B) (hAB : A * B ≤ 2 ^ 64) :
    Fin64 (a * b) ∧ |val (a * b) - val a * val b| ≤ u * |val a * val b| + η ∧
      |val (a * b)| ≤ 2 * (A * B) + 1 := by
  have hp := pm hA hB
  have hf : Fin64 (a * b) := mul_fin ha hb (hp.trans (hAB.trans two64_le))
  have he : |val (a * b) - val a * val b| ≤ u * |val a * val b| + η := by
    rw [mul_val hf]; exact roundAt_err _
  refine ⟨hf, he, ?_⟩
  have := abs_le_of_sub he
  have h1 : u * |val a * val b| ≤ A * B := by
    have : u ≤ 1 := by norm_num
    nlinarith [abs_nonneg (val a * val b)]
  have h2 : η ≤ 1 := η_le.trans (by norm_num)
  linarith

/-- One rounded addition: finite, within `u·|z| + η`, and at most `2|z| + 1`. -/
theorem rn_add {a b : Binary64} {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A)
    (hB : |val b| ≤ B) (hAB : A + B ≤ 2 ^ 64) :
    Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ u * |val a + val b| + η ∧
      |val (a + b)| ≤ 2 * (A + B) + 1 := by
  have hp : |val a + val b| ≤ A + B := (abs_add_le _ _).trans (add_le_add hA hB)
  have hf : Fin64 (a + b) := add_fin ha hb (hp.trans (hAB.trans two64_le))
  have he : |val (a + b) - (val a + val b)| ≤ u * |val a + val b| + η := by
    rw [add_val hf]; exact roundAt_err _
  refine ⟨hf, he, ?_⟩
  have := abs_le_of_sub he
  have h1 : u * |val a + val b| ≤ A + B := by
    have : u ≤ 1 := by norm_num
    nlinarith [abs_nonneg (val a + val b)]
  have h2 : η ≤ 1 := η_le.trans (by norm_num)
  linarith

/-- One rounded FMA: finite, within `u·|z| + η`, and at most `2|z| + 1`. -/
theorem rn_fma {a b c : Binary64} {A B C : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (hAB : A * B + C ≤ 2 ^ 64) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤ u * |val a * val b + val c| + η ∧
      |val (ExecFloat.Binary.fma a b c)| ≤ 2 * (A * B + C) + 1 := by
  have hp : |val a * val b + val c| ≤ A * B + C := (abs_add_le _ _).trans (add_le_add (pm hA hB) hC)
  have hf : Fin64 (ExecFloat.Binary.fma a b c) := fma_fin ha hb hc (hp.trans (hAB.trans two64_le))
  have he : |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
      u * |val a * val b + val c| + η := by
    rw [fma_val hf]; exact roundAt_err _
  refine ⟨hf, he, ?_⟩
  have := abs_le_of_sub he
  have h1 : u * |val a * val b + val c| ≤ A * B + C := by
    have : u ≤ 1 := by norm_num
    nlinarith [abs_nonneg (val a * val b + val c)]
  have h2 : η ≤ 1 := η_le.trans (by norm_num)
  linarith

/-- One rounded subtraction: finite, within `u·|z| + η`, and at most `2|z| + 1`. -/
theorem rn_sub {a b : Binary64} {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A)
    (hB : |val b| ≤ B) (hAB : A + B ≤ 2 ^ 64) :
    Fin64 (a - b) ∧ |val (a - b) - (val a - val b)| ≤ u * |val a - val b| + η ∧
      |val (a - b)| ≤ 2 * (A + B) + 1 := by
  have hp : |val a - val b| ≤ A + B := (abs_sub _ _).trans (add_le_add hA hB)
  have hf : Fin64 (a - b) := sub_fin ha hb (hp.trans (hAB.trans two64_le))
  have he : |val (a - b) - (val a - val b)| ≤ u * |val a - val b| + η := by
    rw [sub_val hf]; exact roundAt_err _
  refine ⟨hf, he, ?_⟩
  have := abs_le_of_sub he
  have h1 : u * |val a - val b| ≤ A + B := by
    have : u ≤ 1 := by norm_num
    nlinarith [abs_nonneg (val a - val b)]
  have h2 : η ≤ 1 := η_le.trans (by norm_num)
  linarith

theorem rn_div {a b : Binary64} {A : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A)
    (hb0 : 1 / 2 ≤ val b) (hAB : A ≤ 2 ^ 60) :
    Fin64 (a / b) ∧ |val (a / b) - val a / val b| ≤ u * |val a / val b| + η ∧
      |val (a / b)| ≤ 2 * (2 * A) + 1 := by
  have hb0' : 0 < val b := by linarith
  have hq : |val a / val b| ≤ 2 * A := by
    rw [abs_div, abs_of_pos hb0', div_le_iff₀ hb0']
    have := abs_nonneg (val a); nlinarith
  have hf : Fin64 (a / b) := div_fin ha hb hb0'.ne' (hq.trans (by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    calc 2 * A ≤ 2 * 2 ^ 60 := by linarith
      _ ≤ 2 ^ 1023 := by norm_num))
  have he : |val (a / b) - val a / val b| ≤ u * |val a / val b| + η := by
    rw [div_val hb hf]; exact roundAt_err _
  refine ⟨hf, he, ?_⟩
  have := abs_le_of_sub he
  have hu : u ≤ 1 := by unfold u; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hη : η ≤ 1 := by unfold η; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have : u * |val a / val b| ≤ 2 * A := (mul_le_of_le_one_left (abs_nonneg _) hu).trans hq
  linarith

theorem u_val : u = 1 / 2 ^ 53 := by norm_num

end Mathri.F64
