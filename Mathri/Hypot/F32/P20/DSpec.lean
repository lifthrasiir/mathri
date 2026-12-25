/-
`mathri_hypotf_p20_d` within `2^20` ulp (`hypotfP20_spec`): the kernel `abK` picks the larger of `|x|` and
`|y|`, and a binary64 `z` within a relative `ε` of `h = √(x² + y²)`, converted to binary32, is within `2^p` ulp
of `h` when `(1 + ε) + 2^24·ε + 1/2 ≤ 2^p`; where the conversion overflows, `h` is near enough to the largest
finite value for `+∞` (`coarse_spec`).
-/
module

public import Mathri.Hypot.F32.P20.DLine
import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Hypot.F32.P20.D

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

private theorem abK_spec {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    Fin64 (abK x y) ∧ 0 ≤ val (abK x y) ∧
      |val (abK x y) - norm (F32.val x) (F32.val y)| ≤
        (1 / 25 + 1 / 2 ^ 40) * norm (F32.val x) (F32.val y) := by
  have fa := F32.abs_fin hx
  have fb := F32.abs_fin hy
  have va := F32.val_abs hx
  have vb := F32.val_abs hy
  unfold abK norm
  by_cases hc : ExecFloat.Binary.abs x < ExecFloat.Binary.abs y
  · simp only [hc, decide_true, ite_true]
    have hle := ((F32.lt_iff fa fb).1 hc).le
    have := ab_core fb fa (by rw [va]; exact abs_nonneg _) hle
    rwa [va, vb, sq_abs, sq_abs, add_comm (F32.val y ^ 2) (F32.val x ^ 2)] at this
  · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    have hle := not_lt.1 (fun h => hc ((F32.lt_iff fa fb).2 h))
    have := ab_core fa fb (by rw [vb]; exact abs_nonneg _) hle
    rwa [va, vb, sq_abs, sq_abs] at this

set_option maxRecDepth 8000 in
/-- **`hypotf` within `2^20` ulp.** -/
theorem hypotfP20_spec : HypotSpec32 hypotfP20 20 := by
  refine coarse_spec (ε := 1 / 25 + 1 / 2 ^ 40) (fun x y hx hy => abK_spec hx hy) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_
  · intro x y hx hy hx0 hy0
    unfold abK
    rw [abs_zero_word hx hx0, abs_zero_word hy hy0]
    decide
  · rw [max32_def, ovf32_def]; norm_num

end Mathri.Hypot.F32.P20.D
