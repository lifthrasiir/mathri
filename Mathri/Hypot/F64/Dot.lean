/-
`A·M + B·m` in binary64, for finite `M ≥ m ≥ 0` and constants `0 ≤ A, B ≤ 1`: within
`S/2^51 + 2^-1073` of `S = A·M + B·m`, or `+∞` and then `S` is near the largest finite value
(`dot_spec`). The coarse `hypot` kernels are built of such lines.
-/
module

public import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `2η` is the smallest positive binary64. -/
theorem eta_two : η * 2 = 2 ^ (-1074 : ℤ) := by
  rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, ← zpow_add_one₀ two_ne_zero]; norm_num

/-- The error of a line from the errors of its three roundings. -/
private theorem dot_err {a b P1 P2 s L η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η)
    (r1 : |P1 - a| ≤ 1 / 2 ^ 53 * a + η) (r2 : |P2 - b| ≤ 1 / 2 ^ 53 * b + η)
    (hs : s = P1 + P2) (r3 : |L - s| ≤ 1 / 2 ^ 53 * s + η) :
    |L - (a + b)| ≤ (a + b) / 2 ^ 51 + 4 * η := by
  have r1' := abs_le.1 r1
  have r2' := abs_le.1 r2
  have r3' := abs_le.1 r3
  subst hs
  rw [abs_le]; constructor
  · linarith only [r1'.1, r2'.1, r3'.1, r1'.2, r2'.2, ha, hb, hη]
  · linarith only [r1'.2, r2'.2, r3'.2, ha, hb, hη]

set_option maxRecDepth 8000 in
/-- **A line in binary64.** -/
theorem dot_spec {M m A B : Binary64} (fM : Fin64 M) (fm : Fin64 m)
    (hm0 : 0 ≤ val m) (hmM : val m ≤ val M) (fA : Fin64 A) (fB : Fin64 B)
    (hA0 : 0 ≤ val A) (hA1 : val A ≤ 1) (hB0 : 0 ≤ val B) (hB1 : val B ≤ 1) :
    (Fin64 (A * M + B * m) ∧ 0 ≤ val (A * M + B * m) ∧
      |val (A * M + B * m) - (val A * val M + val B * val m)| ≤
        (val A * val M + val B * val m) / 2 ^ 51 + 4 * η) ∨
    (A * M + B * m = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
      (Model.posMaxFinite fmt).toReal <
        (val A * val M + val B * val m) * (1 + 1 / 2 ^ 53) + 2 * η) := by
  have hM0 : 0 ≤ val M := hm0.trans hmM
  have hMP := abs_val_le_max fM
  rw [abs_of_nonneg hM0] at hMP
  have pa : 0 ≤ val A * val M := mul_nonneg hA0 hM0
  have pb : 0 ≤ val B * val m := mul_nonneg hB0 hm0
  have qa : val A * val M ≤ val M := mul_le_of_le_one_left hM0 hA1
  have qb : val B * val m ≤ val M := (mul_le_of_le_one_left hm0 hB1).trans hmM
  have f1 : Fin64 (A * M) := mul_fin_max fA fM (by rw [abs_of_nonneg pa]; exact qa.trans hMP)
  have f2 : Fin64 (B * m) := mul_fin_max fB fm (by rw [abs_of_nonneg pb]; exact qb.trans hMP)
  have v1 := mul_val f1
  have v2 := mul_val f2
  have p1 : 0 ≤ val (A * M) := v1 ▸ roundAt_nonneg pa
  have p2 : 0 ≤ val (B * m) := v2 ▸ roundAt_nonneg pb
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 0 ≤ η := (two_zpow_pos _).le
  have r1 := round_err (val A * val M)
  have r2 := round_err (val B * val m)
  rw [← v1, abs_of_nonneg pa, hu] at r1
  rw [← v2, abs_of_nonneg pb, hu] at r2
  rcases add_ovf f1 f2 (add_nonneg p1 p2) with ⟨f3, v3⟩ | ⟨hi, hgt⟩
  · left
    have r3 := round_err (val (A * M) + val (B * m))
    rw [← v3, abs_of_nonneg (add_nonneg p1 p2), hu] at r3
    exact ⟨f3, v3 ▸ roundAt_nonneg (add_nonneg p1 p2),
      dot_err pa pb hη r1 r2 rfl r3⟩
  · right
    refine ⟨hi, ?_⟩
    have r1' := (abs_le.1 r1).2
    have r2' := (abs_le.1 r2).2
    generalize (Model.posMaxFinite fmt).toReal = P at hgt ⊢
    linarith only [hgt, r1', r2']

end Mathri.Hypot.F64
