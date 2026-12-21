/-
The error of `powf`'s core with FMA (`Mathri.Pow.pgMag`) before its tail: the cases of
`Mathri.Pow.pwCore_specG` with the exponential of `Mathri.Pow.pgE`, within `2^-50·2^t` of `2^t`
instead of `3·2^-53`. The logarithm is any kernel meeting `PwLogSpec` (`Mathri.Pow.pgLog_spec`), so
`t` is as for the FMA-free core, and `E` is within `2^-41·X^Y` of `X^Y`.
-/
module

public import Mathri.Pow.F32.CR.Fma.Exp
public import Mathri.Pow.F32.Kernel

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The three cases of the core with FMA on `X = |x| > 0` and an exponent `|Y| ≤ 2^128`, for any
`log2` kernel satisfying `PwLogSpec` and the core of `exp2f`. -/
theorem pgCore_specG {lg : Binary32 → Binary64} (hL : PwLogSpec lg) {E : E2Words}
    {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5) {ax : BitVec 32}
    (hxf : F32.Fin32 (ofW32 ax))
    (hx0 : 0 < F32.val (ofW32 ax)) {yd : Binary64} (hyf : Fin64 yd)
    (hy : |val yd| ≤ 2 ^ (128 : ℤ)) :
    let X := F32.val (ofW32 ax)
    let t := pwT lg ax yd
    Fin64 t ∧ (val t < -151 → X ^ val yd < 2 ^ (-150 : ℤ)) ∧
      (128 ≤ val t → ovf32 ≤ X ^ val yd) ∧
      (-151 ≤ val t → val t < 128 →
        Fin64 (pgE E t) ∧ |val (pgE E t) - X ^ val yd| ≤ 1 / 2 ^ 41 * X ^ val yd) := by
  intro X t
  obtain ⟨htf, hlo, hhi, -⟩ := pwCore_specG hL hE hxf hx0 hyf hy
  obtain ⟨-, hmid, -, -⟩ := pwT_specG hL hxf hx0 hyf hy
  set ℓ := Real.logb 2 X with hℓd
  set Y := val yd with hYd
  have hXY : X ^ Y = (2 : ℝ) ^ (Y * ℓ) := rpow_eq_two_rpow hx0 Y
  refine ⟨htf, hlo, hhi, fun h1 h2 => ?_⟩
  obtain ⟨hEf, hEb⟩ := pgE_spec hE htf h1 h2
  refine ⟨hEf, ?_⟩
  have hd := hmid h1 h2
  set d := val t - Y * ℓ with hdd
  have h2t : (2 : ℝ) ^ val t = 2 ^ (Y * ℓ) * 2 ^ d := by
    rw [← Mathri.Real.two_rpow_add]; congr 1; ring
  have hs := two_rpow_sub_one_42 hd
  rw [hXY]
  set P := (2 : ℝ) ^ (Y * ℓ) with hPd
  have hP0 : 0 < P := Mathri.Real.two_rpow_pos _
  rw [h2t] at hEb
  have hq1 : |P * 2 ^ d - P| ≤ P * (14 / 10 / 2 ^ 42) := by
    rw [show P * 2 ^ d - P = P * (2 ^ d - 1) by ring, abs_mul, abs_of_pos hP0]
    exact mul_le_mul_of_nonneg_left hs hP0.le
  have hq2 : P * 2 ^ d ≤ P * (1 + 14 / 10 / 2 ^ 42) := by
    have := (abs_le.1 hs).2
    exact mul_le_mul_of_nonneg_left (by linarith only [this]) hP0.le
  have e : val (pgE E t) - P = (val (pgE E t) - P * 2 ^ d) + (P * 2 ^ d - P) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h3 : 1 / 2 ^ 50 * (P * 2 ^ d) ≤ 1 / 2 ^ 50 * (P * (1 + 14 / 10 / 2 ^ 42)) :=
    mul_le_mul_of_nonneg_left hq2 (by positivity)
  nlinarith

end Mathri.Pow
