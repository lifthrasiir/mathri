/-
The angle of the binary64 `asin` accurate path (`Mathri.Atan.arcSinTheta`) on `2^-60 ≤ |x|`, five
binades below where `asin_cr` uses it (`Mathri.Atan.arcSinTheta_lo` starts at `2^-55`), for the
accurate path of `asinpi`:

* `norm60`: from `2^-60` up, `x` is normal;
* `arc_sq_lo60`, `arcSinTheta_lo60`: below the word of `RN(1/√2)`, `θ` is within
  `2^-139·arcsin a·F + 8` of `arcsin a·F`, as `Mathri.Atan.arc_sq_lo` and
  `Mathri.Atan.arcSinTheta_lo` with `σ ≤ 1 - 2^-121` in place of `1 - 2^-111`;
* `arcPreSin_of60`: `Mathri.Atan.ArcPreSin` from `2^-60` up.
-/
module

public import Mathri.Atan.F64.CR.AccSpecSin
public import Mathri.Atan.F64.CR.LinDec
import Mathri.Atan.F64.CR.AccSpecErr
import Mathri.Atan.F64.CR.AccSpecSq
import Mathri.Atan.F64.CR.LinPre
import Mathri.Atanpi.F64.AccSpec
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- From `2^-60` up, `x` is normal. -/
theorem norm60 {x : Binary64} (hlo : 1 / 2 ^ 60 ≤ |val x|) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  by_contra h
  have h1 := abs_val_lt_of_word (x := x) (by omega)
  have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 60 := by
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact absurd (h1.trans_le h2) (not_lt.2 hlo)

/-- The square root below `RN(1/√2)`, from `2^-60` up. -/
theorem arc_sq_lo60 {a σ S : ℝ} (ha0 : 1 / 2 ^ 60 ≤ a) (ha : a ≤ 1592262918131443 / 2 ^ 51)
    (hσ : σ = √(1 - a ^ 2)) (hS : |S - σ| ≤ σ / 2 ^ 145) :
    1 / 2 ≤ S ∧ S < 1 ∧ a ≤ S ∧ a ≤ a / σ ∧ a / σ ≤ 1 ∧ |a / S - a / σ| ≤ a / σ / 2 ^ 144 := by
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hσ1 : a + 1 / 2 ^ 54 ≤ σ := by
    rw [hσ]; refine Real.le_sqrt_of_sq_le ?_
    nlinarith [ha, hapos]
  have hσ2 : 7 / 10 ≤ σ := by
    rw [hσ]; refine Real.le_sqrt_of_sq_le ?_
    nlinarith [ha, hapos]
  have hσ3 : σ ≤ 1 - 1 / 2 ^ 121 := by
    rw [hσ, Real.sqrt_le_left (by norm_num)]
    nlinarith [ha0]
  have hσ0 : 0 < σ := by linarith only [hσ2]
  rw [abs_le] at hS
  have hS1 : 1 / 2 ≤ S := by linarith only [hS.1, hσ2]
  have hS0 : 0 < S := by linarith only [hS1]
  have haS : a ≤ S := by linarith only [hS.1, hσ1, hσ3]
  refine ⟨hS1, by linarith only [hS.2, hσ3], haS, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hσ0]; nlinarith [hσ3]
  · rw [div_le_one hσ0]; linarith only [hσ1]
  · have e : a / S - a / σ = a / σ * ((σ - S) / S) := by field_simp
    rw [e, abs_mul, abs_of_pos (div_pos hapos hσ0), div_eq_mul_one_div (a / σ) (2 ^ 144)]
    refine mul_le_mul_of_nonneg_left ?_ (div_pos hapos hσ0).le
    rw [abs_div, abs_of_pos hS0, div_le_iff₀ hS0, abs_le]
    constructor <;> linarith only [hS.1, hS.2, hS1, hσ3]

/-- The angle below `RN(1/√2)`, from `2^-60` up: `arcsin a`. -/
theorem arcSinTheta_lo60 {D : ArcAccData} (hD : ArcAccInst D) {A : ℕ} {a : ℝ}
    (hA : (A : ℝ) = a * 2 ^ 190) (ha0 : 1 / 2 ^ 60 ≤ a) (ha1 : a ≤ 1592262918131443 / 2 ^ 51) :
    |(arcTheta D (2 * arcSqrt D A) (2 * A) : ℝ) - arcsin a * 2 ^ 190| ≤ arcsin a * 2 ^ 190 / 2 ^ 139 + 8 ∧
      a ≤ arcsin a ∧ arcsin a ≤ π / 4 := by
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hs := arc_sqrt_rel hD hA hapos (by linarith only [ha1])
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := arc_sq_lo60 ha0 ha1 rfl hs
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
  refine ⟨by linarith only [hθ], ?_, ?_⟩
  · have := Real.sin_le (arcsin_nonneg.2 hapos.le)
    rwa [sin_arcsin (by linarith only [hapos]) (by linarith only [ha1])] at this
  · rw [hasin]; exact Mathri.Real.arctan_le_pi_div_four h5

/-- **`ArcPreSin` from `2^-60` up**: below `2^-55` by `arc_sq_lo60`, above by
`Mathri.Atan.arcPreSin_of`. -/
theorem arcPreSin_of60 {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 1) : ArcPreSin D (ExecFloat.Binary.toNatBits x) := by
  by_cases h55 : 1 / 2 ^ 55 ≤ |val x|
  · exact arcPreSin_of hD hx h55 hhi
  have hn := norm60 hlo
  obtain ⟨-, hA, -⟩ := arc_word60 hx hlo
  have ha1 := arc_word_lt1 hx hhi hn
  obtain ⟨-, hw2⟩ := arc_word_isq hx
  have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wISq2N := by
    by_contra h
    have := hw2 h
    exact h55 (le_trans (by norm_num) this)
  have hisq : |val x| ≤ 1592262918131443 / 2 ^ 51 := by linarith only [not_le.1 h55]
  have hapos : 0 < |val x| := lt_of_lt_of_le (by norm_num) hlo
  have hs := arc_sqrt_rel hD hA hapos ha1
  obtain ⟨h1, h2, h3, -, -, -⟩ := arc_sq_lo60 hlo hisq rfl hs
  set S := arcSqrt D (arcA (ExecFloat.Binary.toNatBits x))
  have hS : (S : ℝ) / 2 ^ 190 * 2 ^ 190 = S := by field_simp
  refine ⟨?_, ?_⟩
  · have : (arcA (ExecFloat.Binary.toNatBits x) : ℝ) + 2 ^ 137 ≤ 2 ^ 190 := by
      rw [hA]
      have : |val x| * 2 ^ 190 ≤ (1 - 1 / 2 ^ 53) * 2 ^ 190 :=
        mul_le_mul_of_nonneg_right ha1 (by positivity)
      linarith only [this]
    unfold aF; exact_mod_cast this
  unfold arcSinXY
  rw [ite_eq_left hlt]
  refine ⟨?_, ?_, ?_⟩
  · have : (2 : ℝ) ^ 190 ≤ 2 * S := by linarith only [hS, h1]
    unfold aF; exact_mod_cast this
  · have h2' : (S : ℝ) / 2 ^ 190 * 2 ^ 190 < 1 * 2 ^ 190 := mul_lt_mul_of_pos_right h2 (by positivity)
    have : (2 : ℝ) * S < 2 * 2 ^ 190 := by linarith only [hS, h2']
    unfold aF; exact_mod_cast this
  · have h3' : |val x| * 2 ^ 190 ≤ (S : ℝ) / 2 ^ 190 * 2 ^ 190 :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have : (arcA (ExecFloat.Binary.toNatBits x) : ℝ) ≤ S := by rw [hA]; linarith only [hS, h3']
    have : arcA (ExecFloat.Binary.toNatBits x) ≤ S := by exact_mod_cast this
    omega

end Mathri.Atanpi
