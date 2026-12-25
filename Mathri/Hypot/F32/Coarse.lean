/-
The coarse `hypot` programs: a binary32 kernel within `ε·h + K·2^-149` of `h = √(x² + y²)`,
or `+∞` where `(1 + ε)·h + K·2^-149` passes the largest finite value, is within `2^p` ulp of `h`
when `2^24·ε + K ≤ 2^p`, and its `+∞` is allowed (`coarse_spec`).
-/
module

public import Mathri.Hypot.F32.Fn
public import Mathri.F32.Ovf

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The largest finite binary32. -/
theorem max32_eq : max32 = (Model.posMaxFinite fmt).toReal := by
  rw [max32_def, posMax_eq, show (104 : ℤ) = ((104 : ℕ) : ℤ) from rfl, zpow_natCast,
    show 128 = 24 + 104 from rfl, pow_add]
  generalize (2 : ℝ) ^ 104 = c
  norm_num; ring

set_option maxRecDepth 8000 in
/-- **A coarse kernel.** -/
theorem coarse_spec {kerF : Binary32 → Binary32 → Binary32} {ε K : ℝ} {p : ℤ}
    (hk : ∀ x y : Binary32, Fin32 x → Fin32 y →
      (Fin32 (kerF x y) ∧ |val (kerF x y) - norm (val x) (val y)| ≤
          ε * norm (val x) (val y) + K * 2 ^ (-149 : ℤ)) ∨
        (kerF x y = inf32 ∧ max32 < (1 + ε) * norm (val x) (val y) + K * 2 ^ (-149 : ℤ)))
    (hz : ∀ x y : Binary32, Fin32 x → Fin32 y → val x = 0 → val y = 0 → kerF x y = zero32)
    (hε0 : 0 ≤ ε) (hK0 : 0 ≤ K) (hp : 2 ^ 24 * ε + K ≤ 2 ^ p) :
    HypotSpec32 (hShell kerF) p := by
  refine ⟨fun x y hx hy => ?_, hShell_ends hz⟩
  rw [hShell_fin _ hx hy]
  have hh0 : 0 ≤ norm (val x) (val y) := Real.sqrt_nonneg _
  have hk' := hk x y hx hy
  generalize kerF x y = z at hk' ⊢
  generalize norm (val x) (val y) = h at hh0 hk' ⊢
  -- `ε·h ≤ 2^24·ε·ulp(h)` and `2^-149 ≤ ulp(h)`
  have hu := ulp_ge h
  rw [abs_of_nonneg hh0] at hu
  obtain ⟨c, hc, huc, -, -⟩ := ulp_spec h
  have hmin : (2 : ℝ) ^ (-149 : ℤ) ≤ ulp h := by
    rw [huc]; exact zpow_le_zpow_right₀ (by norm_num) hc
  have hul : 0 < ulp h := by rw [huc]; exact two_zpow_pos c
  have e53 : (2 : ℝ) ^ (-24 : ℤ) * 2 ^ 24 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  have hh : h ≤ 2 ^ 24 * ulp h := by nlinarith only [hu, e53, hh0]
  have hεh : ε * h ≤ 2 ^ 24 * ε * ulp h := by
    calc ε * h ≤ ε * (2 ^ 24 * ulp h) := mul_le_mul_of_nonneg_left hh hε0
      _ = 2 ^ 24 * ε * ulp h := by ring
  have hpu : (2 ^ 24 * ε + K) * ulp h ≤ 2 ^ p * ulp h := mul_le_mul_of_nonneg_right hp hul.le
  have hKu : K * 2 ^ (-149 : ℤ) ≤ K * ulp h := mul_le_mul_of_nonneg_left hmin hK0
  rcases hk' with ⟨fz, hzh⟩ | ⟨hzi, hm⟩
  · left
    refine ⟨fz, hzh.trans ?_⟩
    generalize ulp h = U at hεh hpu hKu ⊢
    generalize (2 : ℝ) ^ (-149 : ℤ) = a at hKu ⊢
    generalize (2 : ℝ) ^ p = P at hpu ⊢
    linarith only [hεh, hpu, hKu]
  · right
    refine ⟨hzi, ?_⟩
    generalize ulp h = U at hεh hpu hKu ⊢
    generalize (2 : ℝ) ^ (-149 : ℤ) = a at hKu hm ⊢
    generalize (2 : ℝ) ^ p = P at hpu ⊢
    linarith only [hm, hεh, hpu, hKu]

end Mathri.Hypot.F32
