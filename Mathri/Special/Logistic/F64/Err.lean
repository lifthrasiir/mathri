/-
Relative errors of the binary64 operations behind the family, in round-to-nearest, on values from
`2^-1000` on: a rounding within `1.01u` (`u = 2^-53`, `round_rel`), an ulp within `2u` (`ulp_rel`), the
sum, difference and quotient; `e^x` from any `E` within one ulp (`exp_rel`), within `2^-52`
relatively (`ExpRel`) or within `15/4·u` (`ExpRelW`); and the quotient of two rounded values
(`quot_real`).
-/
module

public import Mathri.Special.Logistic.Real
public import Mathri.Exp.Spec
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Relative errors -/

theorem u_val : u = 1 / 2 ^ 53 := by norm_num [u]

/-- Rounding, relatively, from `2^-1000` on. -/
theorem round_rel {z : ℝ} (h : 1 / 2 ^ 1000 ≤ |z|) :
    |Model.roundAt fmt z - z| ≤ 101 / 100 / 2 ^ 53 * |z| := by
  have h1 := roundAt_err z
  have e : η = 1 / 2 ^ 75 * (1 / 2 ^ 1000) := by norm_num [η]
  have h2 : η ≤ 1 / 2 ^ 75 * |z| := by
    rw [e]; exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [u_val] at h1
  have h3 : 1 / 2 ^ 53 * |z| + 1 / 2 ^ 75 * |z| ≤ 101 / 100 / 2 ^ 53 * |z| := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg z)
  linarith only [h1, h2, h3]

/-- An ulp, relatively, from `2^-1000` on. -/
theorem ulp_rel {z : ℝ} (h : 1 / 2 ^ 1000 ≤ |z|) : ulp z ≤ 1 / 2 ^ 52 * |z| := by
  have h0 : z ≠ 0 := by
    intro e; rw [e, abs_zero] at h
    exact absurd h (not_le.2 (by positivity))
  obtain ⟨E, h1, h2⟩ := exists_binade h0
  have hE : (-1021 : ℤ) ≤ E + 1 := by
    by_contra hc
    push Not at hc
    have h3 : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-1000 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 := by rw [zpow_neg, one_div]; norm_cast
    rw [e] at h3
    linarith only [h, h2, h3]
  refine (ulp_le_of_lt h0 hE h2).trans ?_
  have e : (2 : ℝ) ^ (E + 1 - 53) = 1 / 2 ^ 52 * 2 ^ E := by
    rw [show E + 1 - 53 = -52 + E by ring, zpow_add₀ (by norm_num)]; norm_num
  rw [e]; exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem two_1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast

/-- `a + b`, relatively. -/
theorem add_rel {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h0 : 1 / 2 ^ 1000 ≤ |val a + val b|)
    (h1 : |val a + val b| ≤ 2 ^ 1023) :
    Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ 101 / 100 / 2 ^ 53 * |val a + val b| := by
  have hf := add_fin ha hb (by rw [two_1023]; exact h1)
  exact ⟨hf, by rw [add_val hf]; exact round_rel h0⟩

/-- `a - b`, relatively. -/
theorem sub_rel {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h0 : 1 / 2 ^ 1000 ≤ |val a - val b|)
    (h1 : |val a - val b| ≤ 2 ^ 1023) :
    Fin64 (a - b) ∧ |val (a - b) - (val a - val b)| ≤ 101 / 100 / 2 ^ 53 * |val a - val b| := by
  have hf := sub_fin ha hb (by rw [two_1023]; exact h1)
  exact ⟨hf, by rw [sub_val hf]; exact round_rel h0⟩

/-- `a / b`, relatively. -/
theorem div_rel {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hb0 : val b ≠ 0)
    (h0 : 1 / 2 ^ 1000 ≤ |val a / val b|) (h1 : |val a / val b| ≤ 2 ^ 1023) :
    Fin64 (a / b) ∧ |val (a / b) - val a / val b| ≤ 101 / 100 / 2 ^ 53 * |val a / val b| := by
  have hf := div_fin ha hb hb0 (by rw [two_1023]; exact h1)
  exact ⟨hf, by rw [div_val hb hf]; exact round_rel h0⟩

/-! ## The constants -/

theorem one_spec : Fin64 (f64w 0x3ff0000000000000) ∧ val (f64w 0x3ff0000000000000) = 1 := by
  obtain ⟨h1, h2⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨h1, by rw [h2]; norm_num⟩

theorem half_spec : Fin64 (f64w 0x3fe0000000000000) ∧ val (f64w 0x3fe0000000000000) = 1 / 2 := by
  obtain ⟨h1, h2⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨h1, by rw [h2]; norm_num⟩

/-- `E` is `e^y` within `2^-52`, relatively, for `|y| ≤ R`. -/
def ExpRel (E : Binary64 → Binary64) (R : ℝ) : Prop :=
  ∀ y : Binary64, Fin64 y → |val y| ≤ R →
    Fin64 (E y) ∧ |val (E y) - Real.exp (val y)| ≤ 1 / 2 ^ 52 * Real.exp (val y)

/-- `E` is `e^y` within `15/4·u` (`u = 2^-53`), relatively, for `|y| ≤ R`: what an `e^x` of any
rounding mode keeps. -/
def ExpRelW (E : Binary64 → Binary64) (R : ℝ) : Prop :=
  ∀ y : Binary64, Fin64 y → |val y| ≤ R →
    Fin64 (E y) ∧ |val (E y) - Real.exp (val y)| ≤ 15 / 4 / 2 ^ 53 * Real.exp (val y)

theorem ExpRel.weak {E : Binary64 → Binary64} {R : ℝ} (hE : ExpRel E R) : ExpRelW E R :=
  fun y hy hb => ⟨(hE y hy hb).1,
    (hE y hy hb).2.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)⟩

/-- A kernel within one ulp is. -/
theorem ExpRel.of_spec {E : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0) :
    ExpRel E 690 := by
  intro y hy hb
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have hl := Real.log_two_gt_d9
  obtain ⟨hf, he⟩ := hE.1 y hy (by linarith only [b2, hl])
  have h1 := two_pow_le_exp (x := val y) 1000 (by norm_num; linarith only [b1])
  have h3 := ulp_rel (z := Real.exp (val y)) (by rwa [abs_of_pos (Real.exp_pos _)])
  rw [abs_of_pos (Real.exp_pos _)] at h3
  rw [zpow_zero, one_mul] at he
  exact ⟨hf, he.trans h3⟩

/-- `e^y`, relatively, for `|y| ≤ 690`, and its range. -/
theorem exp_rel' {E : Binary64 → Binary64} (hE : ExpRel E 690) {y : Binary64}
    (hy : Fin64 y) (hb : |val y| ≤ 690) :
    Fin64 (E y) ∧ |val (E y) - Real.exp (val y)| ≤ 1 / 2 ^ 52 * Real.exp (val y) ∧
      1 / 2 ^ 1000 ≤ Real.exp (val y) ∧ Real.exp (val y) ≤ 2 ^ 1000 := by
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  obtain ⟨hf, he⟩ := hE y hy hb
  exact ⟨hf, he, two_pow_le_exp (x := val y) 1000 (by norm_num; linarith only [b1]),
    exp_le_two_pow' (x := val y) 1000 (by norm_num; linarith only [b2])⟩

/-- `e^y`, relatively, for `|y| ≤ 690`. -/
theorem exp_rel {E : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0) {y : Binary64}
    (hy : Fin64 y) (hb : |val y| ≤ 690) :
    Fin64 (E y) ∧ |val (E y) - Real.exp (val y)| ≤ 1 / 2 ^ 52 * Real.exp (val y) ∧
      1 / 2 ^ 1000 ≤ Real.exp (val y) ∧ Real.exp (val y) ≤ 2 ^ 1000 :=
  exp_rel' (ExpRel.of_spec hE) hy hb

/-- A finite binary64 at or above `1/4`, on the grid of `2^-54`. -/
theorem grid_quarter {y : Binary64} (hy : Fin64 y) (h : 1 / 4 ≤ val y) :
    ∃ n : ℤ, val y = n * (1 / 2 ^ 54) := by
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hy) (-2) (by
    rw [abs_of_pos (by linarith only [h])]; norm_num; exact h)
  exact ⟨n, by rw [hn]; norm_num⟩

/-- The quotient of two values within `1.01u`: within `3.1u`. -/
theorem quot_real {n d n' d' q : ℝ} (hn : 0 < n) (hd : 0 < d)
    (h1 : |n' - n| ≤ 101 / 100 / 2 ^ 53 * n) (h2 : |d' - d| ≤ 101 / 100 / 2 ^ 53 * d)
    (hq : |q - n' / d'| ≤ 101 / 100 / 2 ^ 53 * |n' / d'|) :
    |q - n / d| ≤ 31 / 10 / 2 ^ 53 * (n / d) := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  have c1 : 0 < d' := by
    have : 101 / 100 / 2 ^ 53 * d ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right (by norm_num) hd.le
    linarith only [this, b1, hd]
  have c2 : 0 < n' := by
    have : 101 / 100 / 2 ^ 53 * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right (by norm_num) hn.le
    linarith only [this, a1, hn]
  rw [abs_of_pos (by positivity : 0 < n' / d')] at hq
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have hB : 0 < n / d := by positivity
  have en : n = n / d * d := by field_simp
  set B := n / d
  have r1 : (1 - 203 / 100 / 2 ^ 53) * B ≤ n' / d' := by
    rw [le_div_iff₀ c1]
    have t1 : (1 - 203 / 100 / 2 ^ 53) * B * d' ≤
        (1 - 203 / 100 / 2 ^ 53) * B * ((1 + 101 / 100 / 2 ^ 53) * d) :=
      mul_le_mul_of_nonneg_left (by linarith only [b2]) (mul_nonneg (by norm_num) hB.le)
    have t2 : (1 - 203 / 100 / 2 ^ 53) * B * ((1 + 101 / 100 / 2 ^ 53) * d) =
        (1 - 203 / 100 / 2 ^ 53) * (1 + 101 / 100 / 2 ^ 53) * (B * d) := by ring
    have t3 : (1 - 203 / 100 / 2 ^ 53 : ℝ) * (1 + 101 / 100 / 2 ^ 53) * (B * d) ≤
        (1 - 101 / 100 / 2 ^ 53) * (B * d) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_pos hB hd).le
    rw [← en] at t2 t3
    linarith only [t1, t2, t3, a1]
  have r2 : n' / d' ≤ (1 + 203 / 100 / 2 ^ 53) * B := by
    rw [div_le_iff₀ c1]
    have t1 : (1 + 203 / 100 / 2 ^ 53) * B * ((1 - 101 / 100 / 2 ^ 53) * d) ≤
        (1 + 203 / 100 / 2 ^ 53) * B * d' :=
      mul_le_mul_of_nonneg_left (by linarith only [b1]) (mul_nonneg (by norm_num) hB.le)
    have t2 : (1 + 203 / 100 / 2 ^ 53) * B * ((1 - 101 / 100 / 2 ^ 53) * d) =
        (1 + 203 / 100 / 2 ^ 53) * (1 - 101 / 100 / 2 ^ 53) * (B * d) := by ring
    have t3 : (1 + 101 / 100 / 2 ^ 53) * (B * d) ≤
        (1 + 203 / 100 / 2 ^ 53 : ℝ) * (1 - 101 / 100 / 2 ^ 53) * (B * d) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_pos hB hd).le
    rw [← en] at t2 t3
    linarith only [t1, t2, t3, a2]
  set r := n' / d'
  norm_num at q1 q2 r1 r2 ⊢
  rw [abs_le]
  constructor <;> linarith only [q1, q2, r1, r2, hB]

end Mathri.Special.Logistic
