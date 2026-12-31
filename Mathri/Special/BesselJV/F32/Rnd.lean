/-
One rounding to binary32 of a value within `0.99·2^-25·aL f d` of `f`, `aL f d = max(|f| + |d|, 2|d|)`, keeps `CondClose` with `N = 0` (`rnd_al`).

With `u = ulp f`, `K = 2^-24·|d|` the promise is `u + K`, and the error `e` before the rounding at most `(u + K)/2` or `K`. The rounding adds `u/2`, or, where the
value is in the next binade, whose grid is wider, no more than `e` (`rnd_far`): enough in the first case. In the second it adds `2^-24·(|f| + e)` at most.
-/
module

public import Mathri.Promise.Cond
public import Mathri.F64.Cvt
public import Mathri.Special.BesselJV.Refl
import Mathri.F32.Neg
import Mathri.Special.BesselV.F32.Bd
import Mathri.Pow.F32.ClampFns
import Mathri.F32.EFT
import Mathri.F32.RoundUlp
import Mathri.F32.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The rounding of `z` adds at most `ulp v/2` to the distance from `v`, or doubles it. -/
private theorem rnd_far (z v : ℝ) : |Model.roundAt F32.fmt z - v| ≤ |z - v| + max |z - v| (F32.ulp v / 2) := by
  obtain ⟨c, c0, e, hv, -⟩ := F32.ulp_spec v
  rw [e]
  set u : ℝ := 2 ^ c with hu
  have u0 : 0 < u := by positivity
  have hv : |v| < 2 ^ 24 * u := by rw [hu, ← zpow_natCast, ← zpow_add₀ two_ne_zero, add_comm]; exact_mod_cast hv
  obtain ⟨v1, v2⟩ := abs_lt.1 hv
  set k := ⌊v / u⌋ with hk
  have k1 : k * u ≤ v := (le_div_iff₀ u0).1 (Int.floor_le _)
  have k2 : v < (k + 1) * u := (div_lt_iff₀ u0).1 (Int.lt_floor_add_one _)
  have k3 : -2 ^ 24 ≤ k := Int.le_floor.2 (by rw [le_div_iff₀ u0]; push_cast; linarith only [v1])
  have k4 : k < 2 ^ 24 := Int.floor_lt.2 (by rw [div_lt_iff₀ u0]; push_cast; linarith only [v2])
  -- the multiples of `u` around `v` are on the grid
  have G : ∀ n : ℤ, -2 ^ 24 ≤ n → n ≤ 2 ^ 24 → F32.OnGrid (n * u) := fun n h1 h2 => by
    rcases lt_or_ge |n| (2 ^ 24) with h | h
    · exact F32.onGrid_of_int n c h c0
    · have : n = -2 ^ 24 ∨ n = 2 ^ 24 := by rcases le_total 0 n with p | p
                                            · rw [abs_of_nonneg p] at h; omega
                                            · rw [abs_of_nonpos p] at h; omega
      have s : u = 2 ^ (c + 1) / 2 := by rw [zpow_add_one₀ two_ne_zero]; ring
      rcases this with rfl | rfl
      · have := F32.onGrid_of_int (-2 ^ 23) (c + 1) (by norm_num) (by omega)
        rw [s]; convert this using 1; push_cast; ring
      · have := F32.onGrid_of_int (2 ^ 23) (c + 1) (by norm_num) (by omega)
        rw [s]; convert this using 1; push_cast; ring
  have n1 := F32.round_nearest (G k k3 k4.le) z
  have n2 := F32.round_nearest (G (k + 1) (by omega) (by omega)) z
  push_cast at n2
  have t := abs_sub_le (Model.roundAt F32.fmt z) z v
  rcases le_total z (k * u) with h | h
  · rw [abs_of_nonneg (by linarith only [h] : 0 ≤ k * u - z)] at n1
    have : k * u - z ≤ |z - v| := by rw [abs_sub_comm]; exact le_trans (by linarith only [k1]) (le_abs_self _)
    linarith only [t, n1, this, le_max_left |z - v| (u / 2)]
  rcases le_total z ((k + 1) * u) with h' | h'
  · rw [abs_of_nonpos (by linarith only [h] : k * u - z ≤ 0)] at n1
    rw [abs_of_nonneg (by linarith only [h'] : 0 ≤ (k + 1) * u - z)] at n2
    linarith only [t, n1, n2, le_max_right |z - v| (u / 2)]
  · rw [abs_of_nonpos (by linarith only [h'] : (k + 1) * u - z ≤ 0)] at n2
    have : z - (k + 1) * u ≤ |z - v| := le_trans (by linarith only [k2]) (le_abs_self _)
    linarith only [t, n2, this, le_max_left |z - v| (u / 2)]

/-- Half an ulp against the value. -/
private theorem half_ulp (z : ℝ) : |Model.roundAt F32.fmt z - z| ≤ max (1 / 2 ^ 150) (1 / 2 ^ 24 * |z|) := by
  refine (Model.abs_roundAt_sub_le F32.fmt z).trans ?_
  change F32.ulp z / 2 ≤ _
  have h150 : (2 : ℝ) ^ (-126 - 23 : ℤ) = 2 * (1 / 2 ^ 150) := by norm_num
  by_cases h0 : z = 0
  · refine le_trans ?_ (le_max_left _ _)
    have m := Model.ulpAt_mono F32.fmt (x := z) (y := 1 / 2 ^ 130) (by rw [h0, abs_zero]; positivity)
    have := F32.ulp_le_pow (v := 1 / 2 ^ 130) (E := -126) (by positivity) (by rw [abs_of_pos (by positivity)]; norm_num) le_rfl
    rw [h150] at this
    have m : F32.ulp z ≤ F32.ulp (1 / 2 ^ 130) := m
    linarith only [m, this]
  have z0 := abs_pos.2 h0
  rcases lt_or_ge |z| (2 ^ (-126 + 1 : ℤ)) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have := F32.ulp_le_pow h0 h le_rfl
    rw [h150] at this
    linarith only [this]
  · refine le_trans ?_ (le_max_right _ _)
    have a := Int.zpow_log_le_self (b := 2) (by norm_num) z0
    have b := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |z|
    push_cast at a b
    have E : -126 ≤ Int.log 2 |z| := by
      have := h.trans_lt b
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
      omega
    have := F32.ulp_le_pow h0 b E
    rw [zpow_sub₀ two_ne_zero] at this
    have e : (2 : ℝ) ^ (23 : ℤ) = 2 ^ 23 := by norm_num
    rw [e] at this
    have := this.trans (div_le_div_of_nonneg_right a (by positivity))
    linarith only [this]

private theorem al_pos {y : Binary64} {v D : ℝ} (fy : Fin64 y) (h0 : 0 ≤ val y) (D0 : 0 ≤ D)
    (h : |val y - v| ≤ 99 / 100 / 2 ^ 25 * aL v D) : F32.CondClose (rndF y) v D 0 := by
  have u := F32.ulp_ge v
  have e1 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  have u1 : (1 : ℝ) / 2 ^ 149 ≤ F32.ulp v := by
    obtain ⟨c, h, e, -⟩ := F32.ulp_spec v
    rw [e]; exact le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)
  rw [e1] at u
  have cs : |val y - v| ≤ 1 / 2 * (F32.ulp v + 1 / 2 ^ 24 * D) ∨ |val y - v| ≤ 99 / 100 * (1 / 2 ^ 24 * D) := by
    rw [aL, abs_of_nonneg D0] at h
    rcases le_total (|v| + D) (2 * D) with c | c
    · rw [max_eq_right c] at h; right; linarith only [h]
    · rw [max_eq_left c] at h; left; linarith only [h, u, D0, abs_nonneg v]
  unfold F32.CondClose
  rw [zpow_zero, one_mul, e1]
  rcases lt_or_ge (val y) 340282356779733661637539395458142568448 with c | c
  · obtain ⟨f, e⟩ := rnd_spec_ovf fy h0 c
    refine .inl ⟨f, ?_⟩
    rw [e]
    rcases cs with cs | cs
    · refine (rnd_far (val y) v).trans ?_
      have : max |val y - v| (F32.ulp v / 2) ≤ 1 / 2 * (F32.ulp v + 1 / 2 ^ 24 * D) := max_le cs (by linarith only [D0])
      linarith only [this, cs]
    · have a := half_ulp (val y)
      have b := abs_sub_le (Model.roundAt F32.fmt (val y)) (val y) v
      have m : max (1 / 2 ^ 150) (1 / 2 ^ 24 * |val y|) ≤ F32.ulp v + 1 / 2 ^ 24 * |val y - v| := by
        refine max_le ?_ ?_
        · have : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 149 := by norm_num
          linarith only [this, u1, abs_nonneg (val y - v)]
        · linarith only [u, abs_sub_abs_le_abs_sub (val y) v]
      linarith only [a, b, m, cs, D0]
  · refine .inr (.inl ⟨rnd_inf fy c, ?_⟩)
    have a := (abs_le.1 (le_refl |val y - v|)).2
    have k : (2 : ℝ) ^ 128 - 2 ^ 104 < 340282356779733661637539395458142568448 := by norm_num
    have u0 : 0 ≤ F32.ulp v := le_trans (by positivity) u1
    rcases cs with cs | cs <;> linarith only [a, k, c, cs, u0, D0]

/-- **One rounding.** -/
theorem rnd_al {y : Binary64} {v D : ℝ} (fy : Fin64 y) (D0 : 0 ≤ D) (h : |val y - v| ≤ 99 / 100 / 2 ^ 25 * aL v D) : F32.CondClose (rndF y) v D 0 := by
  rcases le_total 0 (val y) with s | s
  · exact al_pos fy s D0 h
  · have t := al_pos (y := -y) (v := -v) (neg_fin fy) (by rw [val_neg fy]; linarith only [s]) D0 (by
      rw [val_neg fy, show -val y - -v = -(val y - v) by ring, abs_neg, aL, abs_neg]; exact h)
    rw [Mathri.F32.rndF_neg fy] at t
    have t := BesselV.F32.cond_neg t
    rwa [neg_neg, show ∀ x : Binary32, - -x = x from fun x => by
      apply ExecFloat.Binary.toModel_inj.1
      rw [ExecFloat.Binary.toModel_neg, ExecFloat.Binary.toModel_neg, Model.neg_neg]] at t

/-- Both below half the smallest subnormal number. -/
theorem cond_small {y : Binary64} {v D : ℝ} (fy : Fin64 y) (D0 : 0 ≤ D) (h1 : |val y| ≤ 1 / 2 ^ 155) (h2 : |v| ≤ 1 / 2 ^ 155) : F32.CondClose (rndF y) v D 0 := by
  obtain ⟨f, e⟩ := rnd_spec fy (h1.trans (by norm_num))
  have u1 : (1 : ℝ) / 2 ^ 149 ≤ F32.ulp v := by
    obtain ⟨c, h, e, -⟩ := F32.ulp_spec v
    rw [e]; exact le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)
  have a : |Model.roundAt F32.fmt (val y) - val y| ≤ 1 / 2 ^ 150 := (half_ulp (val y)).trans (max_le le_rfl (by norm_num [-one_div] at h1 ⊢; linarith only [h1]))
  refine .inl ⟨f, ?_⟩
  rw [e, zpow_zero, one_mul]
  have b := abs_sub_le (Model.roundAt F32.fmt (val y)) (val y) v
  have c := abs_sub (val y) v
  have d : 0 ≤ (2 : ℝ) ^ (-24 : ℤ) * D := mul_nonneg (by positivity) D0
  norm_num at a h1 h2 u1; linarith only [a, b, c, h1, h2, u1, d]

end Mathri.Special.BesselJV.F32
