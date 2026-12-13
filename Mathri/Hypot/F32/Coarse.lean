/-
The coarse `hypotf` programs: a binary64 `z` within a relative `ε` of `h = √(x² + y²)`, converted to
binary32, is within `2^p` ulp of `h` when `(1 + ε) + 2^24·ε + 1/2 ≤ 2^p`; and where the conversion
overflows, `h` is near enough to the largest finite value for `+∞` (`coarse_spec`).
-/
module

public import Mathri.Hypot.F32.Fn
public import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (zero32)

set_option maxRecDepth 8000 in
/-- **A coarse kernel.** `kerF` returns, on finite inputs, a nonnegative binary64 within `ε·h` of `h`
(and `+0` at two zeros); converted to binary32 it keeps `HypotSpec32 p`. -/
theorem coarse_spec {kerF : Binary32 → Binary32 → Binary64} {ε : ℝ} {p : ℤ}
    (hk : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y →
      Fin64 (kerF x y) ∧ 0 ≤ val (kerF x y) ∧
        |val (kerF x y) - norm (F32.val x) (F32.val y)| ≤ ε * norm (F32.val x) (F32.val y))
    (hz : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → F32.val x = 0 → F32.val y = 0 →
      rndF (kerF x y) = zero32)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hp : (1 + ε) + 2 ^ 24 * ε + 1 / 2 ≤ 2 ^ p)
    (hov : (1 + ε) * (max32 - 2 ^ p * 2 ^ (104 : ℤ)) < ovf32) :
    HypotSpec32 (hShell fun x y => rndF (kerF x y)) p := by
  refine ⟨fun x y hx hy => ?_, hShell_ends hz⟩
  rw [hShell_fin _ hx hy]
  obtain ⟨fz, z0, hzh⟩ := hk x y hx hy
  have hh0 : 0 ≤ norm (F32.val x) (F32.val y) := Real.sqrt_nonneg _
  generalize kerF x y = z at fz z0 hzh ⊢
  generalize norm (F32.val x) (F32.val y) = h at hh0 hzh ⊢
  have hzh' := abs_le.1 hzh
  have hu := F32.ulp_ge h
  rw [abs_of_nonneg hh0] at hu
  have hp0 : (1 : ℝ) ≤ 2 ^ p := by linarith only [hp, hε0]
  have hT : ovf32 = 340282356779733661637539395458142568448 := by rw [ovf32_def]; norm_num
  by_cases hzl : val z < 340282356779733661637539395458142568448
  · -- finite: within `u·z + η` of `z`, which is within `ε·h` of `h`
    left
    obtain ⟨f1, v1⟩ := rnd_spec_ovf fz z0 hzl
    refine ⟨f1, ?_⟩
    rw [v1]
    have hr := F32.round_err (val z)
    rw [abs_of_nonneg z0] at hr
    obtain ⟨c, hc, huc, -, -⟩ := F32.ulp_spec h
    have hη : (2 : ℝ) ^ (-150 : ℤ) ≤ F32.ulp h / 2 := by
      rw [huc]
      have : (2 : ℝ) ^ (-150 : ℤ) = 2 ^ (-149 : ℤ) / 2 := by
        rw [show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
      rw [this]; gcongr; norm_num
    rw [show F32.u = 2 ^ (-24 : ℤ) from rfl, show F32.η = 2 ^ (-150 : ℤ) from rfl] at hr
    have e24 : (2 : ℝ) ^ (-24 : ℤ) * 2 ^ 24 = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    have hp24 := F32.two_zpow_pos (-24)
    -- `h ≤ 2^24·ulp(h)`
    have hh : h ≤ 2 ^ 24 * F32.ulp h := by nlinarith only [hu, e24, hh0]
    have hul : 0 ≤ F32.ulp h := le_trans (mul_nonneg hp24.le hh0) hu
    have h1 : 2 ^ (-24 : ℤ) * val z ≤ (1 + ε) * F32.ulp h := by
      have : val z ≤ (1 + ε) * h := by linarith only [hzh'.2]
      calc 2 ^ (-24 : ℤ) * val z ≤ 2 ^ (-24 : ℤ) * ((1 + ε) * h) :=
            mul_le_mul_of_nonneg_left this hp24.le
        _ = (1 + ε) * (2 ^ (-24 : ℤ) * h) := by ring
        _ ≤ (1 + ε) * F32.ulp h := mul_le_mul_of_nonneg_left hu (by linarith only [hε0])
    have h2 : ε * h ≤ 2 ^ 24 * ε * F32.ulp h := by
      calc ε * h ≤ ε * (2 ^ 24 * F32.ulp h) := mul_le_mul_of_nonneg_left hh hε0
        _ = 2 ^ 24 * ε * F32.ulp h := by ring
    have h3 : ((1 + ε) + 2 ^ 24 * ε + 1 / 2) * F32.ulp h ≤ 2 ^ p * F32.ulp h :=
      mul_le_mul_of_nonneg_right hp hul
    calc |Model.roundAt F32.fmt (val z) - h|
        ≤ |Model.roundAt F32.fmt (val z) - val z| + |val z - h| := abs_sub_le _ _ _
      _ ≤ (2 ^ (-24 : ℤ) * val z + 2 ^ (-150 : ℤ)) + ε * h := add_le_add hr hzh
      _ ≤ 2 ^ p * F32.ulp h := by
          generalize F32.ulp h = U at h1 h2 h3 hη ⊢
          generalize (2 : ℝ) ^ (-24 : ℤ) = a at h1 ⊢
          generalize (2 : ℝ) ^ (-150 : ℤ) = b at hη ⊢
          generalize (2 : ℝ) ^ p = P at h3 ⊢
          linarith only [h1, h2, h3, hη]
  · -- `+∞`: `h` is at least `T/(1+ε) ≥ 2^127`
    right
    refine ⟨rnd_inf fz (not_lt.1 hzl), ?_⟩
    have hzT := not_lt.1 hzl
    have hzh2 : val z ≤ (1 + ε) * h := by linarith only [hzh'.2]
    have h127 : (2 : ℝ) ^ (127 : ℤ) ≤ h := by
      rw [show (2 : ℝ) ^ (127 : ℤ) = 170141183460469231731687303715884105728 by norm_num]
      nlinarith only [hzT, hzh2, hε0, hε1, hh0]
    have hul := F32.ulp_ge_pow (v := h) (E := 127) (by rwa [abs_of_nonneg hh0])
    rw [show (127 : ℤ) - 23 = 104 by norm_num] at hul
    rw [hT] at hov
    by_contra hc
    have hc' : h ≤ max32 - 2 ^ p * 2 ^ (104 : ℤ) := by
      have := mul_le_mul_of_nonneg_left hul (by linarith only [hp0] : (0 : ℝ) ≤ 2 ^ p)
      linarith only [not_lt.1 hc, this]
    have := mul_le_mul_of_nonneg_left hc' (by linarith only [hε0] : (0 : ℝ) ≤ 1 + ε)
    linarith only [this, hov, hzT, hzh2]

end Mathri.Hypot.F32
