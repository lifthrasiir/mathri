/-
Sums, differences and products of approximate binary64 values with absolute errors, and the four functions
that `betaf` calls: the steps of `Mathri.Special.Beta.F32.Bound` and `RowEval`.
-/
module

public import Mathri.F64.EFT
import Mathri.Special.F64.CallD
import Mathlib.Tactic.Linarith

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Beta.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `X` is a finite binary64 within `e` of `x`. -/
def Ap (X : Binary64) (x e : ℝ) : Prop := Fin64 X ∧ |val X - x| ≤ e

theorem big_le {m : ℕ} (h : m ≤ 1023) : (2 : ℝ) ^ m ≤ 2 ^ (1023 : ℤ) := by
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
  exact pow_le_pow_right₀ (by norm_num) h

theorem Ap.mono {X : Binary64} {x e f : ℝ} (h : Ap X x e) (hef : e ≤ f) : Ap X x f :=
  ⟨h.1, h.2.trans hef⟩

/-- One rounding of a `z` within `e` of `x`, `|x| ≤ M`. -/
theorem rn_ap {z x e M : ℝ} (h : |z - x| ≤ e) (hM : |x| ≤ M) :
    |Model.roundAt fmt z - x| ≤ e + 1 / 2 ^ 53 * (M + e) + 1 / 2 ^ 1000 := by
  have h1 := rn64 z
  have h2 := abs_sub_abs_le_abs_sub z x
  have h3 := abs_sub_le (Model.roundAt fmt z) z x
  norm_num at h1 ⊢
  linarith only [h, hM, h1, h2, h3]

theorem fin_ap {z x e M : ℝ} (h : |z - x| ≤ e) (hM : |x| ≤ M) (hb : M + e ≤ 2 ^ 1000) :
    |z| ≤ 2 ^ (1023 : ℤ) := by
  refine le_trans ?_ (big_le (m := 1000) (by norm_num))
  have h2 := abs_sub_abs_le_abs_sub z x
  linarith only [h, h2, hM, hb]

theorem Ap.add {X Y : Binary64} {x y e f M : ℝ} (hX : Ap X x e) (hY : Ap Y y f) (hM : |x + y| ≤ M)
    (hb : M + (e + f) ≤ 2 ^ 1000) :
    Ap (X + Y) (x + y) (e + f + 1 / 2 ^ 53 * (M + (e + f)) + 1 / 2 ^ 1000) := by
  have h : |val X + val Y - (x + y)| ≤ e + f := by
    rw [show val X + val Y - (x + y) = (val X - x) + (val Y - y) by ring]
    exact (abs_add_le _ _).trans (add_le_add hX.2 hY.2)
  have f1 := add_fin hX.1 hY.1 (fin_ap h hM hb)
  exact ⟨f1, by rw [add_val f1]; exact rn_ap h hM⟩

theorem Ap.sub {X Y : Binary64} {x y e f M : ℝ} (hX : Ap X x e) (hY : Ap Y y f) (hM : |x - y| ≤ M)
    (hb : M + (e + f) ≤ 2 ^ 1000) :
    Ap (X - Y) (x - y) (e + f + 1 / 2 ^ 53 * (M + (e + f)) + 1 / 2 ^ 1000) := by
  have h : |val X - val Y - (x - y)| ≤ e + f := by
    rw [show val X - val Y - (x - y) = (val X - x) - (val Y - y) by ring]
    exact (abs_sub _ _).trans (add_le_add hX.2 hY.2)
  have f1 := sub_fin hX.1 hY.1 (fin_ap h hM hb)
  exact ⟨f1, by rw [sub_val f1]; exact rn_ap h hM⟩

theorem Ap.mul {X Y : Binary64} {x y e f A B : ℝ} (hX : Ap X x e) (hY : Ap Y y f) (hA : |x| ≤ A)
    (hB : |y| ≤ B) (hb : A * B + (e * B + A * f + e * f) ≤ 2 ^ 1000) :
    Ap (X * Y) (x * y) ((e * B + A * f + e * f) +
      1 / 2 ^ 53 * (A * B + (e * B + A * f + e * f)) + 1 / 2 ^ 1000) := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans hX.2
  have f0 : 0 ≤ f := (abs_nonneg _).trans hY.2
  have A0 : 0 ≤ A := (abs_nonneg _).trans hA
  have hM : |x * y| ≤ A * B := by rw [abs_mul]; gcongr
  have h : |val X * val Y - x * y| ≤ e * B + A * f + e * f := by
    rw [show val X * val Y - x * y = (val X - x) * y + x * (val Y - y) + (val X - x) * (val Y - y) by ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; gcongr; exact hX.2
    · rw [abs_mul]; gcongr; exact hY.2
    · rw [abs_mul]; gcongr; exacts [hX.2, hY.2]
  have f1 := mul_fin hX.1 hY.1 (fin_ap h hM hb)
  exact ⟨f1, by rw [mul_val f1]; exact rn_ap h hM⟩

/-- A quotient by a finite `Y ≥ 1`. -/
theorem Ap.div {X Y : Binary64} {x e A : ℝ} (hX : Ap X x e) (fY : Fin64 Y) (h1 : 1 ≤ val Y)
    (hA : |x / val Y| ≤ A) (hb : A + e / val Y ≤ 2 ^ 1000) :
    Ap (X / Y) (x / val Y) (e / val Y + 1 / 2 ^ 53 * (A + e / val Y) + 1 / 2 ^ 1000) := by
  have y0 : 0 < val Y := by linarith only [h1]
  have h : |val X / val Y - x / val Y| ≤ e / val Y := by
    rw [← sub_div, abs_div, abs_of_pos y0]
    exact div_le_div_of_nonneg_right hX.2 y0.le
  have f1 := div_fin hX.1 fY y0.ne' (fin_ap h hA hb)
  exact ⟨f1, by rw [div_val fY f1]; exact rn_ap h hA⟩

/-- Within an ulp, coarsely. -/
theorem ulp_rel {y v : ℝ} (h : |y - v| ≤ 2 ^ (0 : ℤ) * ulp v) : |y - v| ≤ 1 / 2 ^ 52 * |v| + 1 / 2 ^ 1000 := by
  rw [zpow_zero, one_mul] at h
  have h1 := ulp64_le v
  have h2 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 1000 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  linarith only [h, h1, h2]

end Mathri.Special.Beta.F32
