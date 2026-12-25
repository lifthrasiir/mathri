/-
The line of `mathri_hypotf_p20_d` in binary64: `A·M + B·m`, for binary32 `M ≥ m ≥ 0` and binary64 constants
`0 ≤ A, B ≤ 2`, is finite, nonnegative, and within `S/2^48 + M/2^90` of `S = A·M + B·m` (`dot_spec`); with
`α` and `β` it is within `(1/25 + 2^-40)·h` of the norm `h` (`ab_core`, from `Mathri.Hypot.ab_real`).
-/
module

public import Mathri.Hypot.F32.Err
public import Mathri.Hypot.F32.Fn
public import Mathri.Hypot.Lines
public import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.Hypot.F32.P20.D

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000 in
/-- `M ≤ 2^128` gives room for `16·M` in binary64. -/
private theorem val_room {M : Binary32} (fM : F32.Fin32 M) (hM0 : 0 ≤ F32.val M) :
    F32.val M * 16 ≤ 2 ^ (1023 : ℤ) := by
  have hM := F32.abs_val_lt M fM
  rw [abs_of_nonneg hM0] at hM
  have e1 : (2 : ℝ) ^ (128 : ℤ) * 16 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 128 + 895 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by
      rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (two_zpow_pos _).le
  generalize (2 : ℝ) ^ (128 : ℤ) = B at hM e1
  generalize (2 : ℝ) ^ (1023 : ℤ) = C at e1 ⊢
  linarith only [hM, e1]

set_option maxRecDepth 8000 in
/-- **A line in binary64.** -/
theorem dot_spec {M m : Binary32} {A B : Binary64} (fM : F32.Fin32 M) (fm : F32.Fin32 m)
    (hm0 : 0 ≤ F32.val m) (hmM : F32.val m ≤ F32.val M) (fα : Fin64 A) (fβ : Fin64 B)
    (hA0 : 0 ≤ val A) (hA2 : val A ≤ 2) (hB0 : 0 ≤ val B) (hB2 : val B ≤ 2) :
    Fin64 (A * extF M + B * extF m) ∧ 0 ≤ val (A * extF M + B * extF m) ∧
      |val (A * extF M + B * extF m) - (val A * F32.val M + val B * F32.val m)| ≤
        (val A * F32.val M + val B * F32.val m) / 2 ^ 48 + F32.val M / 2 ^ 90 := by
  obtain ⟨fA, vA⟩ := ext_spec fM
  obtain ⟨fB, vB⟩ := ext_spec fm
  have hM0 : 0 ≤ F32.val M := hm0.trans hmM
  have hMC := val_room fM hM0
  have pa : 0 ≤ val A * F32.val M := mul_nonneg hA0 hM0
  have pb : 0 ≤ val B * F32.val m := mul_nonneg hB0 hm0
  have qa : val A * F32.val M ≤ 2 * F32.val M := mul_le_mul_of_nonneg_right hA2 hM0
  have qb : val B * F32.val m ≤ 2 * F32.val M :=
    (mul_le_mul_of_nonneg_right hB2 hm0).trans (by linarith only [hmM])
  have f1 : Fin64 (A * extF M) := mul_fin fα fA (by
    rw [vA, abs_of_nonneg pa]
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hMC ⊢; linarith only [hMC, hM0, qa])
  have f2 : Fin64 (B * extF m) := mul_fin fβ fB (by
    rw [vB, abs_of_nonneg pb]
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hMC ⊢; linarith only [hMC, hM0, qb])
  have v1 := mul_val f1
  have v2 := mul_val f2
  rw [vA] at v1
  rw [vB] at v2
  have p1 : 0 ≤ val (A * extF M) := v1 ▸ roundAt_nonneg pa
  have p2 : 0 ≤ val (B * extF m) := v2 ▸ roundAt_nonneg pb
  have r1 := round_err (val A * F32.val M)
  have r2 := round_err (val B * F32.val m)
  rw [← v1, abs_of_nonneg pa] at r1
  rw [← v2, abs_of_nonneg pb] at r2
  rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl, show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl] at r1 r2
  have r1' := abs_le.1 r1
  have r2' := abs_le.1 r2
  have hu1 : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 ^ 50 := by
    rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu0 : (0 : ℝ) ≤ 2 ^ (-53 : ℤ) := (two_zpow_pos _).le
  have hη1 : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 50 := by
    rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη0 : (0 : ℝ) ≤ 2 ^ (-1075 : ℤ) := (two_zpow_pos _).le
  have f3 := add_fin f1 f2 (by
    rw [abs_of_nonneg (add_nonneg p1 p2)]
    have m1 : 2 ^ (-53 : ℤ) * (val A * F32.val M) ≤ val A * F32.val M :=
      mul_le_of_le_one_left pa (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
    have m2 : 2 ^ (-53 : ℤ) * (val B * F32.val m) ≤ val B * F32.val m :=
      mul_le_of_le_one_left pb (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
    have hC1 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hMC hC1 ⊢
    linarith only [r1'.2, r2'.2, m1, m2, hMC, hM0, qa, qb, hη1, hC1, hu1])
  have v3 := add_val f3
  refine ⟨f3, v3 ▸ roundAt_nonneg (add_nonneg p1 p2), ?_⟩
  -- `M = 0`: everything is zero
  by_cases hz : F32.val M = 0
  · have hm' : F32.val m = 0 := le_antisymm (hz ▸ hmM) hm0
    have z0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid onGrid_zero
    rw [hz, mul_zero, z0] at v1
    rw [hm', mul_zero, z0] at v2
    rw [v3, v1, v2, add_zero, z0, hz, hm']
    norm_num
  -- otherwise `M ≥ 2^-149`
  have hMl : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.val M := by
    have := abs_ge_of_ne fM hz; rwa [abs_of_nonneg hM0] at this
  have hE : (2 : ℝ) ^ (-1075 : ℤ) ≤ F32.val M / 2 ^ 90 / 4 := by
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-149 : ℤ) / 2 ^ 90 / 4 := by
      rw [div_div, show (2 : ℝ) ^ 90 * 4 = 2 ^ (92 : ℤ) by norm_num, ← zpow_sub₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by gcongr)
  have r3 := round_err (val (A * extF M) + val (B * extF m))
  rw [← v3, abs_of_nonneg (add_nonneg p1 p2),
    show u = (2 : ℝ) ^ (-53 : ℤ) from rfl, show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl] at r3
  have r3' := abs_le.1 r3
  generalize val (A * extF M) = P1 at *
  generalize val (B * extF m) = P2 at *
  generalize val (A * extF M + B * extF m) = z at *
  generalize (2 : ℝ) ^ (-53 : ℤ) = U at *
  generalize (2 : ℝ) ^ (-1075 : ℤ) = E at *
  have q1 : U * (val A * F32.val M) ≤ val A * F32.val M / 2 ^ 50 := by
    have := mul_le_mul_of_nonneg_right hu1 pa; linarith only [this]
  have q2 : U * (val B * F32.val m) ≤ val B * F32.val m / 2 ^ 50 := by
    have := mul_le_mul_of_nonneg_right hu1 pb; linarith only [this]
  have q3 : U * (P1 + P2) ≤ (P1 + P2) / 2 ^ 50 := by
    have := mul_le_mul_of_nonneg_right hu1 (add_nonneg p1 p2); linarith only [this]
  have hP : val A * F32.val M + val B * F32.val m -
      (val A * F32.val M + val B * F32.val m) / 2 ^ 50 - 2 * E ≤ P1 + P2 := by
    linarith only [r1'.1, r2'.1, q1, q2]
  have hP' : P1 + P2 ≤ val A * F32.val M + val B * F32.val m +
      (val A * F32.val M + val B * F32.val m) / 2 ^ 50 + 2 * E := by
    linarith only [r1'.2, r2'.2, q1, q2]
  have hz1 : (P1 + P2) - (P1 + P2) / 2 ^ 50 - E ≤ z := by linarith only [r3'.1, q3]
  have hz2 : z ≤ (P1 + P2) + (P1 + P2) / 2 ^ 50 + E := by linarith only [r3'.2, q3]
  have hS0 := add_nonneg pa pb
  generalize val A * F32.val M + val B * F32.val m = S at *
  rw [abs_le]; constructor
  · linarith only [hz1, hP, hE, hS0, hη0, p1, p2]
  · linarith only [hz2, hP', hE, hS0, hη0, hη1]

/-- The kernel: `α·max + β·min` of `|x|` and `|y|`, in binary64. -/
def abK (x y : Binary32) : Binary64 :=
  (ExecFloat.Binary.ofNatBits wAlpha : Binary64) *
      extF (if decide (ExecFloat.Binary.abs x < ExecFloat.Binary.abs y) = true
        then ExecFloat.Binary.abs y else ExecFloat.Binary.abs x) +
    (ExecFloat.Binary.ofNatBits wBeta : Binary64) *
      extF (if decide (ExecFloat.Binary.abs x < ExecFloat.Binary.abs y) = true
        then ExecFloat.Binary.abs x else ExecFloat.Binary.abs y)

/-- `hypotf` within `2^20` ulp. -/
def hypotfP20 : Binary32 → Binary32 → Binary32 := hShell fun x y => rndF (abK x y)

/-- The kernel on `M ≥ m ≥ 0`: within `(1/25 + 2^-40)·h`. -/
theorem ab_core {M m : Binary32} (fM : F32.Fin32 M) (fm : F32.Fin32 m) (hm0 : 0 ≤ F32.val m)
    (hmM : F32.val m ≤ F32.val M) :
    Fin64 ((ExecFloat.Binary.ofNatBits wAlpha : Binary64) * extF M +
        (ExecFloat.Binary.ofNatBits wBeta : Binary64) * extF m) ∧
      0 ≤ val ((ExecFloat.Binary.ofNatBits wAlpha : Binary64) * extF M +
        (ExecFloat.Binary.ofNatBits wBeta : Binary64) * extF m) ∧
      |val ((ExecFloat.Binary.ofNatBits wAlpha : Binary64) * extF M +
          (ExecFloat.Binary.ofNatBits wBeta : Binary64) * extF m) -
          Real.sqrt (F32.val M ^ 2 + F32.val m ^ 2)| ≤
        (1 / 25 + 1 / 2 ^ 40) * Real.sqrt (F32.val M ^ 2 + F32.val m ^ 2) := by
  obtain ⟨fα, vα⟩ := of_decodes (w := wAlpha) (q := 62943 / 65536) (by decide +kernel)
  obtain ⟨fβ, vβ⟩ := of_decodes (w := wBeta) (q := 3259 / 8192) (by decide +kernel)
  push_cast at vα vβ
  obtain ⟨f, p, e⟩ := dot_spec fM fm hm0 hmM fα fβ (by rw [vα]; norm_num) (by rw [vα]; norm_num)
    (by rw [vβ]; norm_num) (by rw [vβ]; norm_num)
  refine ⟨f, p, ?_⟩
  rw [vα, vβ] at e
  have hab := abs_le.1 (ab_real hm0 hmM)
  have hMh := le_norm2 (m := F32.val m) (hm0.trans hmM)
  have e' := abs_le.1 e
  generalize Real.sqrt (F32.val M ^ 2 + F32.val m ^ 2) = h at *
  generalize 62943 / 65536 * F32.val M + 3259 / 8192 * F32.val m = S at *
  generalize val ((ExecFloat.Binary.ofNatBits wAlpha : Binary64) * extF M +
    (ExecFloat.Binary.ofNatBits wBeta : Binary64) * extF m) = z at *
  have hh0 : 0 ≤ h := (hm0.trans hmM).trans hMh
  rw [abs_le]; constructor
  · linarith only [e'.1, hab.1, hab.2, hMh, hh0]
  · linarith only [e'.2, hab.2, hMh, hh0]

end Mathri.Hypot.F32.P20.D
