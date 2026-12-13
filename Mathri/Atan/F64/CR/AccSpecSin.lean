/-
The angle of the binary64 `asin`/`acos` accurate path (`arcSinTheta`), with `a = |x|`,
`2^-55 ≤ a < 1`: below the word of `RN(1/√2)` it is within `2^-139·arcsin a·F + 8` of
`arcsin a·F`, from it up within `2^-139·arccos a·F + 8` of `arccos a·F`; both angles lie in
`[0, π/4]`.

* `arc_theta_gen`: `arcTheta D X Y` within `2^-139·arctan t₀·F + 8` of `arctan t₀·F` when `Y/X` is
  within `2^-144` relative of `t₀ ∈ (0, 1]` (`arcTheta_spec` and `arc_atan_pert`);
* `arc_sqrt_rel`: `S' = arcSqrt D A / F` within `2^-145` relative of `√(1 - a²)` (`arcSqrt_spec`).
-/
module

import Mathri.Atan.F64.CR.AccSpecSq
public import Mathri.Atan.F64.CR.AccSpecWord
public import Mathri.Atan.F64.CR.AccSqrt
import Mathri.Atan.F64.CR.AccTheta
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `arcTheta` around the angle of a `t₀` near `Y/X`. -/
theorem arc_theta_gen {D : ArcAccData} (hD : ArcAccInst D) {X Y : ℕ} {t t0 : ℝ} (hX : aF ≤ X)
    (hX2 : X < 2 * aF) (hY : 0 < Y) (hYX : Y ≤ X) (ht : (Y : ℝ) / X = t) (ht0 : 0 < t0)
    (ht1 : t0 ≤ 1) (hp : |t - t0| ≤ t0 / 2 ^ 144) :
    |(arcTheta D X Y : ℝ) - arctan t0 * 2 ^ 190| ≤ arctan t0 * 2 ^ 190 / 2 ^ 140 * 2 + 8 := by
  have hs := arcTheta_spec hD hX hX2 hY hYX
  rw [ht, show ((aF : ℕ) : ℝ) = 2 ^ 190 by norm_num] at hs
  have hp' := arc_atan_pert (by rw [← ht]; positivity) ht0 ht1 hp
  have hP : |arctan t * 2 ^ 190 - arctan t0 * 2 ^ 190| ≤ arctan t0 * 2 ^ 190 / 2 ^ 143 := by
    rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 190)]
    have := mul_le_mul_of_nonneg_right hp' (by positivity : (0 : ℝ) ≤ 2 ^ 190)
    linarith only [this]
  have := arc_theta_near hs hP
  linarith only [this]

/-- The square root, in units of `F`. -/
theorem arc_sqrt_rel {D : ArcAccData} (hD : ArcAccInst D) {A : ℕ} {a : ℝ} (hA : (A : ℝ) = a * 2 ^ 190)
    (ha0 : 0 < a) (ha1 : a ≤ 1 - 1 / 2 ^ 53) :
    |(arcSqrt D A : ℝ) / 2 ^ 190 - √(1 - a ^ 2)| ≤ √(1 - a ^ 2) / 2 ^ 145 := by
  have hA0 : 0 < A := by
    have : (0 : ℝ) < A := by rw [hA]; positivity
    exact_mod_cast this
  have hA1 : A + 2 ^ 137 ≤ aF := by
    have : (A : ℝ) + 2 ^ 137 ≤ 2 ^ 190 := by
      rw [hA]; nlinarith [ha1]
    unfold aF; exact_mod_cast this
  have hs := arcSqrt_spec hD hA0 hA1
  have e : √((aF : ℝ) ^ 2 - (A : ℝ) ^ 2) = 2 ^ 190 * √(1 - a ^ 2) := by
    rw [show ((aF : ℕ) : ℝ) = 2 ^ 190 by norm_num, hA,
      show ((2 : ℝ) ^ 190) ^ 2 - (a * 2 ^ 190) ^ 2 = (2 ^ 190) ^ 2 * (1 - a ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [e] at hs
  rw [show (arcSqrt D A : ℝ) / 2 ^ 190 - √(1 - a ^ 2) = ((arcSqrt D A : ℝ) - 2 ^ 190 * √(1 - a ^ 2)) / 2 ^ 190 by
      field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 190), div_le_iff₀ (by positivity)]
  linarith only [hs]

/-- The angle below `RN(1/√2)`: `arcsin a`. -/
theorem arcSinTheta_lo {D : ArcAccData} (hD : ArcAccInst D) {A : ℕ} {a : ℝ}
    (hA : (A : ℝ) = a * 2 ^ 190) (ha0 : 1 / 2 ^ 55 ≤ a) (ha1 : a ≤ 1592262918131443 / 2 ^ 51) :
    |(arcTheta D (2 * arcSqrt D A) (2 * A) : ℝ) - arcsin a * 2 ^ 190| ≤ arcsin a * 2 ^ 190 / 2 ^ 139 + 8 ∧
      0 ≤ arcsin a ∧ arcsin a ≤ π / 4 ∧ (1 / 2 ^ 27 ≤ a → 1 / 2 ^ 28 ≤ arcsin a) := by
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hs := arc_sqrt_rel hD hA hapos (by linarith only [ha1])
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := arc_sq_lo ha0 ha1 rfl hs
  set S := arcSqrt D (A)
  have hasin := Mathri.Real.arcsin_eq_atan_div hapos.le (by linarith only [ha1])
  have hS : (S : ℝ) / 2 ^ 190 * 2 ^ 190 = S := by field_simp
  have hX : aF ≤ 2 * S := by
    have : (2 : ℝ) ^ 190 ≤ 2 * S := by linarith only [hS, h1]
    unfold aF; exact_mod_cast this
  have hX2 : 2 * S < 2 * aF := by
    have : (2 : ℝ) * S < 2 * 2 ^ 190 := by nlinarith only [hS, h2]
    unfold aF; exact_mod_cast this
  have hY : 0 < 2 * A := by
    have : (0 : ℝ) < A := by rw [hA]; positivity
    have : 0 < A := by exact_mod_cast this
    omega
  have hYX : 2 * A ≤ 2 * S := by
    have : (A : ℝ) ≤ S := by rw [hA]; nlinarith only [hS, h3]
    have : A ≤ S := by exact_mod_cast this
    omega
  have ht : ((2 * A : ℕ) : ℝ) / ((2 * S : ℕ) : ℝ) = a / ((S : ℝ) / 2 ^ 190) := by
    push_cast; rw [hA]; field_simp
  have hθ := arc_theta_gen hD hX hX2 hY hYX ht (lt_of_lt_of_le (by positivity) h4) h5 h6
  rw [← hasin] at hθ
  refine ⟨by linarith only [hθ], ?_, ?_, fun h27 => ?_⟩
  · rw [hasin]; exact arctan_nonneg.2 (le_trans hapos.le h4)
  · rw [hasin]; exact Mathri.Real.arctan_le_pi_div_four h5
  · rw [hasin]; exact arc_atan_lb (h27.trans h4)

/-- The angle from `RN(1/√2)` up: `arccos a`. -/
theorem arcSinTheta_hi {D : ArcAccData} (hD : ArcAccInst D) {A : ℕ} {a : ℝ}
    (hA : (A : ℝ) = a * 2 ^ 190) (ha0 : 6369051672525773 / 2 ^ 53 ≤ a) (ha1 : a ≤ 1 - 1 / 2 ^ 53) :
    |(arcTheta D (2 * A) (2 * arcSqrt D A) : ℝ) - arccos a * 2 ^ 190| ≤ arccos a * 2 ^ 190 / 2 ^ 139 + 8 ∧
      1 / 2 ^ 28 ≤ arccos a ∧ arccos a ≤ π / 4 := by
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hs := arc_sqrt_rel hD hA hapos ha1
  obtain ⟨h1, h2, h3, h4, h5⟩ := arc_sq_hi ha0 ha1 rfl hs
  set S := arcSqrt D (A)
  have hacos := Mathri.Real.arccos_eq_atan_div hapos
  have hS : (S : ℝ) / 2 ^ 190 * 2 ^ 190 = S := by field_simp
  have hX : aF ≤ 2 * A := by
    have : (2 : ℝ) ^ 190 ≤ 2 * A := by rw [hA]; nlinarith only [ha0]
    unfold aF; exact_mod_cast this
  have hX2 : 2 * A < 2 * aF := by
    have : (2 : ℝ) * A < 2 * 2 ^ 190 := by rw [hA]; nlinarith only [ha1]
    unfold aF; exact_mod_cast this
  have hY : 0 < 2 * S := by
    have : (0 : ℝ) < S := by nlinarith only [hS, h1]
    have : 0 < S := by exact_mod_cast this
    omega
  have hYX : 2 * S ≤ 2 * A := by
    have : (S : ℝ) ≤ A := by rw [hA]; nlinarith only [hS, h2]
    have : S ≤ A := by exact_mod_cast this
    omega
  have ht : ((2 * S : ℕ) : ℝ) / ((2 * A : ℕ) : ℝ) = (S : ℝ) / 2 ^ 190 / a := by
    push_cast; rw [hA]; field_simp
  have hθ := arc_theta_gen hD hX hX2 hY hYX ht (lt_of_lt_of_le (by positivity) h3) h4 h5
  rw [← hacos] at hθ
  refine ⟨by linarith only [hθ], ?_, ?_⟩
  · rw [hacos]; exact arc_atan_lb h3
  · rw [hacos]; exact Mathri.Real.arctan_le_pi_div_four h4

end Mathri.Atan
