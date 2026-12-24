/-
`log |Γ(x)|` on every path of the accurate path of `lgamma`: `lgL_spec`.

The inputs are the words of `x`, of `t = x - round x` and of `y = -x`; `x` is the value `wsval wx`
of its word, and the fixed point `wFix wx` truncates it only below `2^-139` (`wFix_spec`). The zero
cells (`zEval`) are a hypothesis (`Mathri.Lgamma.zEval_spec`).
-/
module

public import Mathri.Lgamma.F64.CR.AccLAux
public import Mathri.Lgamma.F64.CR.AccLn
public import Mathri.Lgamma.Spec
import Mathri.Lgamma.F64.CR.AccG
import Mathri.Lgamma.F64.CR.AccStir
import Mathri.Lgamma.F64.CR.AccLow
import Mathri.Lgamma.F64.Convex

@[expose] public section

namespace Mathri.Lgamma

open Set
open Mathri.Erf (dq)

set_option exponentiation.threshold 2000

/-- **`log |Γ|`**: off the poles and `1`, `2`, `lgL` is within `2^-124` of `log |Γ(x)|`, relative.

`ln` is `lnW` on words (`lnW_spec`), `hzero` the relative bound of the zero cells (`zEval_spec`). -/
theorem lgL_spec {ln : ℕ → ℤ}
    (hln : ∀ w : ℕ, 0 < w → w < 0x7ff0000000000000 →
      |(ln w : ℝ) - 2 ^ 192 * Real.log (wval w)| ≤ 4)
    {wx wt wy ρx ρy : ℕ}
    (hzero : ∀ y ∈ F64.CR.AccData.zcells, ∀ v : ℤ, zEval y (wFix wx) = some v →
      |(v : ℝ) - 2 ^ 192 * lgam (wsval wx)| ≤ 2 ^ 192 * |lgam (wsval wx)| / 2 ^ 124)
    (x : ℝ) (hx : x = wsval wx) (hwx : wx % 2 ^ 63 < 0x7ff0000000000000)
    (hreg : ∀ n : ℕ, x ≠ -(n : ℝ)) (hx1 : x ≠ 1) (hx2 : x ≠ 2)
    (ht : x ≤ -1 / 2 → (wFix wt : ℝ) = 2 ^ 192 * (x - round x) ∧ wt % 2 ^ 63 < 0x7ff0000000000000 ∧
      wval (wt % 2 ^ 63) = |x - round x|)
    (hy : x ≤ -32 → wy < 0x7ff0000000000000 ∧ wsval wy = -x)
    (hρx : 32 ≤ x → |((wME wx).2.1 : ℝ) * ρx - 2 ^ 244| ≤ 2 ^ 194)
    (hρy : x ≤ -32 → |((wME wy).2.1 : ℝ) * ρy - 2 ^ 244| ≤ 2 ^ 194) :
    |((lgL ln wx wt wy ρx ρy).2.1 : ℝ) * 2 ^ ((lgL ln wx wt wy ρx ρy).2.2 : ℤ) / 2 ^ 192 -
        lgam x| ≤ |lgam x| / 2 ^ 124 := by
  have hp : (0 : ℝ) < 2 ^ 192 := by positivity
  have hx0 : x ≠ 0 := by simpa using hreg 0
  obtain ⟨hfx, hfxe⟩ := wFix_spec wx
  rw [← hx] at hfx hfxe
  -- the fixed point is exact from `2^-139` on
  have hbig : (1 : ℝ) / 2 ^ 139 ≤ |x| → (wFix wx : ℝ) = 2 ^ 192 * x := hfxe
  -- the value of `|x|`
  have habs : wval (wx % 2 ^ 63) = |x| := by
    have e : wval (wx % 2 ^ 63) = wval wx := by
      unfold wval wME
      dsimp only
      have h1 : wx % 2 ^ 63 % 2 ^ 52 = wx % 2 ^ 52 := Nat.mod_mod_of_dvd _ (by norm_num)
      have h2 : wx % 2 ^ 63 / 2 ^ 52 % 2048 = wx / 2 ^ 52 % 2048 := by
        rw [show (2 : ℕ) ^ 63 = 2 ^ 52 * 2048 by norm_num, Nat.mod_mul_right_div_self,
          Nat.mod_mod]
      rw [h1, h2]
    rw [e, hx, abs_wsval]
  have h0w : 0 < wx % 2 ^ 63 := by
    rcases Nat.eq_zero_or_pos (wx % 2 ^ 63) with h | h
    · rw [h] at habs
      have : wval 0 = 0 := by unfold wval wME; simp
      rw [this] at habs
      exact absurd (abs_eq_zero.1 habs.symm) hx0
    · exact h
  unfold lgL
  dsimp only
  split
  · -- a zero cell
    rename_i v hv
    dsimp only
    obtain ⟨y, hy, h⟩ := List.mem_filterMap.1 (List.mem_of_head? hv)
    have h1 := hzero y hy v h
    rw [← hx] at h1
    have e : (v : ℝ) * 2 ^ ((0 : ℕ) : ℤ) / 2 ^ 192 - lgam x =
        ((v : ℝ) - 2 ^ 192 * lgam x) / 2 ^ 192 := by
      rw [Nat.cast_zero, zpow_zero, mul_one]; field_simp
    rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine h1.trans_eq ?_
    ring
  rename_i hnone
  have hmiss : ∀ y ∈ F64.CR.AccData.zcells, zEval y (wFix wx) = none := by
    have h := List.head?_eq_none_iff.1 hnone
    exact List.filterMap_eq_nil_iff.1 h
  by_cases hs : 32 * 2 ^ 192 ≤ wFix wx
  · -- Stirling
    rw [ite_eq_left hs]
    have hx32 : 32 ≤ x := by
      have h1 : (32 : ℝ) * 2 ^ 192 ≤ (wFix wx : ℝ) := by exact_mod_cast hs
      have h2 := (abs_le.1 hfx).2
      have h3 : (16 : ℝ) ≤ x := by
        by_contra h4
        have h5 := mul_le_mul_of_nonneg_left (not_le.1 h4).le hp.le
        have h6 : (2 : ℝ) ^ 192 * 16 + 1 < 32 * 2 ^ 192 := by norm_num
        linarith only [h1, h2, h5, h6]
      have h7 := hbig (by
        rw [abs_of_nonneg (by linarith only [h3])]
        exact le_trans (by norm_num) h3)
      rw [h7, mul_comm (32 : ℝ)] at h1
      exact le_of_mul_le_mul_left h1 hp
    have x0 : 0 < x := by linarith only [hx32]
    have hsign : (wME wx).1 = false := by
      by_contra h
      rw [hx] at x0
      unfold wsval at x0
      simp only [Bool.not_eq_false] at h
      rw [h] at x0
      simp only [ite_true] at x0
      have := wval_nonneg wx
      linarith only [x0, this]
    have hw63 : wx % 2 ^ 63 = wx := by
      have : ¬ 2 ^ 63 ≤ wx := by simpa [wME] using hsign
      exact Nat.mod_eq_of_lt (by omega)
    have hxv : wval wx = x := by
      rw [hx]; unfold wsval; rw [hsign]; simp
    have hval : ((wME wx).2.1 : ℝ) * 2 ^ (wME wx).2.2 = x := hxv
    have hl := hln wx (by rw [← hw63]; exact h0w) (by rw [← hw63]; exact hwx)
    rw [hxv, ← hval] at hl
    have h := stirV_spec (ly := ln wx) false (wME_M_lt wx) (by rw [hval]; exact hx32) (hρx hx32) hl
    rw [hval] at h
    simp only [Bool.false_eq_true, ite_false, add_zero] at h
    set r := stirV (wME wx).2.1 (wME wx).2.2 ρx (ln wx) false with hr
    dsimp only
    have hLx : lgam x = Real.log (Real.Gamma x) := lgam_pos_eq x0
    rw [← hLx] at h
    have hLge := lgam_ge_self hx32
    have habsL : |lgam x| = lgam x := abs_of_nonneg (by linarith only [hLge, hx32])
    have e : (r.1 : ℝ) * 2 ^ (r.2 : ℤ) / 2 ^ 192 - lgam x =
        ((r.1 : ℝ) * 2 ^ (r.2 : ℤ) - 2 ^ 192 * lgam x) / 2 ^ 192 := by field_simp
    rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine h.trans ?_
    have hr2 : (2 : ℝ) ^ (r.2 : ℤ) ≤ lgam x * 2 ^ 12 := by
      have hr2' : r.2 = if (wME wx).2.2 ≤ 0 then 0 else (wME wx).2.2.toNat := by
        rw [hr]; unfold stirV; dsimp only; split_ifs <;> rfl
      rw [hr2']
      split_ifs with hE
      · have h1 : (1 : ℝ) ≤ lgam x * 2 ^ 12 := by
          have := mul_le_mul hLge (show (1 : ℝ) ≤ 2 ^ 12 by norm_num) zero_le_one
            (by linarith only [hLge, hx32])
          linarith only [this, hx32]
        simpa using h1
      · rw [Int.toNat_of_nonneg (by omega)]
        have hM1 : (1 : ℝ) ≤ ((wME wx).2.1 : ℕ) := by
          rcases Nat.eq_zero_or_pos (wME wx).2.1 with h1 | h1
          · rw [h1, Nat.cast_zero, zero_mul] at hval
            exact absurd hval.symm x0.ne'
          · exact_mod_cast h1
        have h2 := mul_le_mul_of_nonneg_right hM1
          (show (0 : ℝ) ≤ 2 ^ (wME wx).2.2 by positivity)
        rw [one_mul, hval] at h2
        have h3 := mul_le_mul (h2.trans hLge) (show (1 : ℝ) ≤ 2 ^ 12 by norm_num) zero_le_one
          (by linarith only [hLge, hx32])
        rwa [mul_one] at h3
    rw [habsL, show (56 : ℤ) + (r.2 : ℤ) = 56 + r.2 by rfl, zpow_add₀ (by norm_num)]
    have h4 := mul_le_mul_of_nonneg_left hr2 (show (0 : ℝ) ≤ 2 ^ (56 : ℤ) by positivity)
    refine h4.trans_eq ?_
    rw [show (2 : ℝ) ^ (56 : ℤ) = 2 ^ 56 by norm_num]
    rw [show (2 : ℝ) ^ 192 = 2 ^ 124 * 2 ^ 56 * 2 ^ 12 by rw [← pow_add, ← pow_add]]
    field_simp
  rw [ite_eq_right hs]
  by_cases hc : 2 ^ 191 ≤ wFix wx
  · -- a cell
    rw [ite_eq_left hc]
    have h1 : (2 : ℝ) ^ 191 ≤ (wFix wx : ℝ) := by exact_mod_cast hc
    have h2 := (abs_le.1 hfx).2
    have hxq : (1 : ℝ) / 4 ≤ x := by
      by_contra h
      have h3 := mul_le_mul_of_nonneg_left (not_le.1 h).le hp.le
      have h4 : (2 : ℝ) ^ 192 * (1 / 4) + 1 < 2 ^ 191 := by norm_num
      linarith only [h1, h2, h3, h4]
    have hex := hbig (by
      rw [abs_of_nonneg (by linarith only [hxq])]
      exact le_trans (by norm_num) hxq)
    have h5 : 1 / 2 ≤ x := by
      rw [hex, show (2 : ℝ) ^ 191 = 2 ^ 192 * (1 / 2) by norm_num] at h1
      exact le_of_mul_le_mul_left h1 hp
    have h6 : x < 32 := by
      have h7 : wFix wx < 32 * 2 ^ 192 := not_le.1 hs
      have h8 : (wFix wx : ℝ) < 32 * 2 ^ 192 := by exact_mod_cast h7
      rw [hex, mul_comm (32 : ℝ)] at h8
      exact lt_of_mul_lt_mul_left h8 hp.le
    have hnn : (0 : ℤ) ≤ wFix wx := le_trans (by positivity) hc
    have ha : (((wFix wx).toNat : ℕ) : ℝ) = 2 ^ 192 * x := by
      have : (((wFix wx).toNat : ℕ) : ℤ) = wFix wx := Int.toNat_of_nonneg hnn
      rw [← hex]; exact_mod_cast this
    dsimp only
    rw [Nat.cast_zero, zpow_zero, mul_one]
    -- `x` is a binary64 away from `1` and `2`
    have hfar : ∀ c : ℕ, c = 1 ∨ c = 2 → x ≠ c → 1 / 2 ^ 53 ≤ |x - c| := by
      intro c hc hne
      have hM := wME_M_lt wx
      have habsx : wval wx = |x| := by rw [hx, abs_wsval]
      have hwv : ((wME wx).2.1 : ℝ) * 2 ^ (wME wx).2.2 = x := by
        rw [abs_of_pos (by linarith only [h5])] at habsx; exact habsx
      have hE : -53 ≤ (wME wx).2.2 := by
        by_contra h
        have e1 : (2 : ℝ) ^ (wME wx).2.2 ≤ 2 ^ (-54 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have e2 : (((wME wx).2.1 : ℕ) : ℝ) < 2 ^ 53 := by exact_mod_cast hM
        have e3 := mul_le_mul_of_nonneg_left e1
          (Nat.cast_nonneg (wME wx).2.1 : (0 : ℝ) ≤ _)
        have e4 := mul_lt_mul_of_pos_right e2 (show (0 : ℝ) < 2 ^ (-54 : ℤ) by positivity)
        have e5 : (2 : ℝ) ^ 53 * 2 ^ (-54 : ℤ) = 1 / 2 := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
        have e6 := (e3.trans_lt e4).trans_eq e5
        rw [hwv] at e6
        exact absurd h5 (not_le.2 e6)
      set k := ((wME wx).2.2 + 53).toNat with hk
      have hkE : ((k : ℕ) : ℤ) = (wME wx).2.2 + 53 := Int.toNat_of_nonneg (by omega)
      -- `T` stands for `2^53`, opaque so that no step evaluates it
      obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2 ^ 53 := ⟨_, rfl⟩
      have hTr : (T : ℝ) = 2 ^ (53 : ℤ) := by rw [hT]; norm_num
      have hT0 : (0 : ℝ) < T := by rw [hTr]; positivity
      have hTe : (1 : ℝ) / 2 ^ 53 = 1 / T := by rw [hTr]; norm_num
      have hxk : x * T = (((wME wx).2.1 * 2 ^ k : ℕ) : ℝ) := by
        have h2 : (2 : ℝ) ^ (wME wx).2.2 * T = 2 ^ k := by
          rw [hTr, ← zpow_add₀ (by norm_num), ← zpow_natCast, hkE]
        rw [← hwv, mul_assoc, h2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hne' : (((wME wx).2.1 * 2 ^ k : ℕ) : ℤ) - (c * T : ℕ) ≠ 0 := by
        intro h
        have h1 : (((wME wx).2.1 * 2 ^ k : ℕ) : ℝ) = ((c * T : ℕ) : ℝ) := by
          exact_mod_cast (show (((wME wx).2.1 * 2 ^ k : ℕ) : ℤ) = (c * T : ℕ) by omega)
        rw [← hxk, Nat.cast_mul] at h1
        exact hne (mul_right_cancel₀ hT0.ne' h1)
      have h1 := Int.one_le_abs hne'
      have h2 : (1 : ℝ) ≤ |(((wME wx).2.1 * 2 ^ k : ℕ) : ℝ) - ((c * T : ℕ) : ℝ)| := by
        exact_mod_cast h1
      have e : (((wME wx).2.1 * 2 ^ k : ℕ) : ℝ) - ((c * T : ℕ) : ℝ) = (x - c) * T := by
        rw [← hxk, Nat.cast_mul, sub_mul]
      rw [e, abs_mul, abs_of_pos hT0] at h2
      rw [hTe, div_le_iff₀ hT0]
      exact h2
    have f1 := hfar 1 (.inl rfl) (by rwa [Nat.cast_one])
    have f2 := hfar 2 (.inr rfl) (by rwa [Nat.cast_ofNat])
    rw [Nat.cast_one] at f1
    rw [Nat.cast_ofNat] at f2
    exact cell_bound ha h5 h6 f1 f2
  rw [ite_eq_right hc]
  by_cases hsm : -2 ^ 191 < wFix wx
  · -- small
    rw [ite_eq_left hsm]
    have hlt : wFix wx < 2 ^ 191 := not_le.1 hc
    have hxh : |x| < 1 / 2 := by
      have h1 : (wFix wx : ℝ) ≤ 2 ^ 191 - 1 := by
        have : wFix wx ≤ 2 ^ 191 - 1 := by omega
        exact_mod_cast this
      have h2 : -(2 : ℝ) ^ 191 + 1 ≤ (wFix wx : ℝ) := by
        have : -2 ^ 191 + 1 ≤ wFix wx := by omega
        exact_mod_cast this
      obtain ⟨f1, f2⟩ := abs_le.1 hfx
      have e191 : (2 : ℝ) ^ 191 = 2 ^ 192 * (1 / 2) := by norm_num
      rw [abs_lt]
      constructor
      · have h3 : (2 : ℝ) ^ 192 * (-(1 / 2)) ≤ 2 ^ 192 * x := by
          rw [mul_neg, ← e191]; linarith only [f2, h2]
        have h4 := le_of_mul_le_mul_left h3 hp
        rcases eq_or_lt_of_le h4 with h5 | h5
        · have h6 := hbig (by rw [← h5]; norm_num)
          rw [← h5, mul_neg, ← e191] at h6
          exact absurd h6 (ne_of_gt (by linarith only [h2]))
        · linarith only [h5]
      · have h3 : (2 : ℝ) ^ 192 * x ≤ 2 ^ 192 * (1 / 2) := by
          rw [← e191]; linarith only [f1, h1]
        have h4 := le_of_mul_le_mul_left h3 hp
        rcases eq_or_lt_of_le h4 with h5 | h5
        · have h6 := hbig (by rw [h5]; norm_num)
          rw [h5, ← e191] at h6
          exact absurd h6 (ne_of_lt (by linarith only [h1]))
        · exact h5
    obtain ⟨x1, x2⟩ := abs_lt.1 hxh
    have low := lgam_small_lb hxh hx0
    have x10 : (0 : ℝ) < 1 + x := by linarith only [x1]
    have hL : lgam x = Real.log (Real.Gamma (1 + x)) - Real.log |x| := by
      have h3 := Real.Gamma_add_one (s := x) hx0
      have g0 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith only [x1])
      have h4 : |Real.Gamma x| = Real.Gamma (x + 1) / |x| := by
        rw [eq_div_iff (abs_ne_zero.2 hx0), ← abs_of_pos g0, h3, abs_mul, mul_comm]
      rw [lgam, h4, Real.log_div g0.ne' (abs_ne_zero.2 hx0), add_comm]
    have hl := hln (wx % 2 ^ 63) h0w hwx
    rw [habs] at hl
    -- the truncated argument
    set s : ℝ := (wFix wx : ℝ) / 2 ^ 192 with hsd
    have hsx : |s - x| ≤ 1 / 2 ^ 192 := by
      have e : s - x = ((wFix wx : ℝ) - 2 ^ 192 * x) / 2 ^ 192 := by rw [hsd]; field_simp
      rw [e, abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right hfx hp.le
    have hs1 : -1 / 2 < s ∧ s < 1 / 2 := by
      have h1 : (wFix wx : ℝ) < 2 ^ 191 := by exact_mod_cast hlt
      have h2 : -(2 : ℝ) ^ 191 < (wFix wx : ℝ) := by exact_mod_cast hsm
      have e191 : (2 : ℝ) ^ 191 = (1 / 2) * 2 ^ 192 := by norm_num
      constructor
      · rw [hsd, lt_div_iff₀ hp]; linarith only [h2, e191]
      · rw [hsd, div_lt_iff₀ hp]; linarith only [h1, e191]
    have hcast : (((2 : ℤ) ^ 192 + wFix wx).toNat : ℝ) = 2 ^ 192 + wFix wx := by
      have h1 : 0 ≤ (2 : ℤ) ^ 192 + wFix wx := by
        have : -(2 : ℤ) ^ 191 < wFix wx := hsm
        omega
      have h2 : ((((2 : ℤ) ^ 192 + wFix wx).toNat : ℕ) : ℤ) = 2 ^ 192 + wFix wx :=
        Int.toNat_of_nonneg h1
      exact_mod_cast h2
    set a := ((2 : ℤ) ^ 192 + wFix wx).toNat with had
    have ha : (a : ℝ) / 2 ^ 192 = 1 + s := by rw [hcast, hsd]; field_simp
    have hg := gEval_one ha hs1.1.le hs1.2.le
    have hlip : |Real.log (Real.Gamma (1 + s)) - Real.log (Real.Gamma (1 + x))| ≤
        6 / 2 ^ 192 := by
      rcases le_total s x with h | h
      · have h1 := lgam_lip (u := 1 + s) (v := 1 + x) (by linarith only [hs1.1])
          (by linarith only [h]) (by linarith only [x2])
        rw [abs_sub_comm] at h1
        refine h1.trans ?_
        have h2 := (abs_le.1 hsx).1
        rw [show (6 : ℝ) / 2 ^ 192 = 6 * (1 / 2 ^ 192) by ring]
        linarith only [h2]
      · have h1 := lgam_lip (u := 1 + x) (v := 1 + s) (by linarith only [x1])
          (by linarith only [h]) (by linarith only [hs1.2])
        refine h1.trans ?_
        have h2 := (abs_le.1 hsx).2
        rw [show (6 : ℝ) / 2 ^ 192 = 6 * (1 / 2 ^ 192) by ring]
        linarith only [h2]
    dsimp only
    rw [Nat.cast_zero, zpow_zero, mul_one]
    set V : ℤ := gEval a - ln (wx % 2 ^ 63) with hV
    have e : (V : ℝ) / 2 ^ 192 - lgam x = ((V : ℝ) - 2 ^ 192 * lgam x) / 2 ^ 192 := by field_simp
    rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have e2 : (V : ℝ) - 2 ^ 192 * lgam x =
        ((gEval a : ℝ) - 2 ^ 192 * Real.log (Real.Gamma (1 + s))) +
        2 ^ 192 * (Real.log (Real.Gamma (1 + s)) - Real.log (Real.Gamma (1 + x))) -
        ((ln (wx % 2 ^ 63) : ℝ) - 2 ^ 192 * Real.log |x|) := by
      rw [hV, hL, Int.cast_sub]; ring
    have h6 : |2 ^ 192 * (Real.log (Real.Gamma (1 + s)) - Real.log (Real.Gamma (1 + x)))| ≤ 6 := by
      rw [abs_mul, abs_of_pos hp]
      refine (mul_le_mul_of_nonneg_left hlip hp.le).trans_eq ?_
      field_simp
    have htot : |(V : ℝ) - 2 ^ 192 * lgam x| ≤ 2 ^ 43 + 6 + 4 := by
      rw [e2]
      exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hg h6)) hl)
    refine htot.trans ?_
    have h7 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right low (by positivity : (0 : ℝ) ≤ 2 ^ 124)) hp.le
    refine le_trans ?_ h7
    norm_num
  · -- the reflection
    rw [ite_eq_right hsm]
    have hle : wFix wx ≤ -2 ^ 191 := not_lt.1 hsm
    have hxh : x ≤ -1 / 2 := by
      have h1 : (wFix wx : ℝ) ≤ -(2 : ℝ) ^ 191 := by exact_mod_cast hle
      have h2 := (abs_le.1 hfx).1
      have hxq : x ≤ -1 / 4 := by
        by_contra h
        have h3 := mul_le_mul_of_nonneg_left (not_le.1 h).le hp.le
        have h4 : -(2 : ℝ) ^ 191 + 1 < 2 ^ 192 * (-1 / 4) := by norm_num
        linarith only [h1, h2, h3, h4]
      have hex := hbig (by
        rw [abs_of_nonpos (by linarith only [hxq])]
        exact le_trans (by norm_num) (show (1 / 4 : ℝ) ≤ -x by linarith only [hxq]))
      rw [hex, show -(2 : ℝ) ^ 191 = 2 ^ 192 * (-1 / 2) by norm_num] at h1
      exact le_of_mul_le_mul_left h1 hp
    have x0 : x < 0 := by linarith only [hxh]
    have hex : (wFix wx : ℝ) = 2 ^ 192 * x := hbig (by
      rw [abs_of_neg x0]
      exact le_trans (by norm_num) (show (1 / 2 : ℝ) ≤ -x by linarith only [hxh]))
    obtain ⟨htf, htw, htv⟩ := ht hxh
    set t : ℝ := x - round x with htd
    have ht2 : |t| ≤ 1 / 2 := abs_sub_round x
    have ht0 : t ≠ 0 := by
      intro h0
      have h1 : x = (round x : ℝ) := by linarith only [htd, h0]
      have h2 : (round x : ℝ) < 0 := by linarith only [h1, x0]
      have h3 : round x < 0 := by exact_mod_cast h2
      refine hreg (-round x).toNat ?_
      have h4 : (((-round x).toNat : ℕ) : ℤ) = -round x := Int.toNat_of_nonneg (by omega)
      have h5 : (((-round x).toNat : ℕ) : ℝ) = -(round x : ℝ) := by exact_mod_cast h4
      rw [h5, neg_neg]; exact h1
    obtain ⟨t1, t2⟩ := abs_le.1 ht2
    have hL := lgam_refl (x := x) (t := t) (n := round x) x0 (by rw [htd]; ring) ht0 ht2
    have htint : (0 : ℤ) ≤ 2 ^ 192 + wFix wt ∧ (0 : ℤ) ≤ 2 ^ 192 - wFix wt := by
      have h1 : (-(2 : ℝ) ^ 191) ≤ (wFix wt : ℝ) := by
        rw [htf, show -(2 : ℝ) ^ 191 = 2 ^ 192 * (-1 / 2) by norm_num]
        exact mul_le_mul_of_nonneg_left (by linarith only [t1]) hp.le
      have h2 : (wFix wt : ℝ) ≤ 2 ^ 191 := by
        rw [htf, show (2 : ℝ) ^ 191 = 2 ^ 192 * (1 / 2) by norm_num]
        exact mul_le_mul_of_nonneg_left t2 hp.le
      have h3 : -(2 : ℤ) ^ 191 ≤ wFix wt := by exact_mod_cast h1
      have h4 : wFix wt ≤ (2 : ℤ) ^ 191 := by exact_mod_cast h2
      omega
    have c1 : ((((2 : ℤ) ^ 192 + wFix wt).toNat : ℕ) : ℝ) = 2 ^ 192 + wFix wt := by
      have := Int.toNat_of_nonneg htint.1
      exact_mod_cast this
    have c2 : ((((2 : ℤ) ^ 192 - wFix wt).toNat : ℕ) : ℝ) = 2 ^ 192 - wFix wt := by
      have := Int.toNat_of_nonneg htint.2
      exact_mod_cast this
    have g1 := gEval_one (a := ((2 : ℤ) ^ 192 + wFix wt).toNat) (s := t)
      (by rw [c1, htf]; field_simp) (by linarith only [t1]) t2
    have g2 := gEval_one (a := ((2 : ℤ) ^ 192 - wFix wt).toNat) (s := -t)
      (by rw [c2, htf]; field_simp; ring) (by linarith only [t2]) (by linarith only [t1])
    rw [← sub_eq_add_neg] at g2
    have hwt0 : 0 < wt % 2 ^ 63 := by
      rcases Nat.eq_zero_or_pos (wt % 2 ^ 63) with h | h
      · rw [h] at htv
        have : wval 0 = 0 := by unfold wval wME; simp
        rw [this] at htv
        exact absurd (abs_eq_zero.1 htv.symm) ht0
      · exact h
    have hlt := hln (wt % 2 ^ 63) hwt0 htw
    rw [htv] at hlt
    -- `log Γ(1 - x)`
    have hlg : |(((if 32 * 2 ^ 192 ≤ -wFix wx then
        (stirV (wME wy).2.1 (wME wy).2.2 ρy (ln wy) true).1
        else gEval (2 ^ 192 - wFix wx).toNat : ℤ)) : ℝ) -
        2 ^ 192 * Real.log (Real.Gamma (1 - x))| ≤ 2 ^ 56 := by
      split_ifs with h32
      · have hx32 : x ≤ -32 := by
          have h1 : (32 : ℝ) * 2 ^ 192 ≤ -(wFix wx : ℝ) := by exact_mod_cast h32
          rw [hex] at h1
          have h2 : (2 : ℝ) ^ 192 * 32 ≤ 2 ^ 192 * -x := by linarith only [h1]
          have h3 := le_of_mul_le_mul_left h2 hp
          linarith only [h3]
        obtain ⟨hwy, hyv⟩ := hy hx32
        have y0 : 0 < -x := by linarith only [x0]
        have hsign : (wME wy).1 = false := by
          by_contra h
          rw [← hyv] at y0
          unfold wsval at y0
          simp only [Bool.not_eq_false] at h
          rw [h] at y0
          simp only [ite_true] at y0
          have := wval_nonneg wy
          linarith only [y0, this]
        have hwv : wval wy = -x := by
          rw [← hyv]; unfold wsval; rw [hsign]; simp
        have hval : ((wME wy).2.1 : ℝ) * 2 ^ (wME wy).2.2 = -x := hwv
        have hwy0 : 0 < wy := by
          rcases Nat.eq_zero_or_pos wy with h | h
          · rw [h] at hwv
            have : wval 0 = 0 := by unfold wval wME; simp
            rw [this] at hwv
            exact absurd hwv y0.ne
          · exact h
        have hl := hln wy hwy0 hwy
        rw [hwv, ← hval] at hl
        have h := stirV_spec (ly := ln wy) true (wME_M_lt wy)
          (by rw [hval]; linarith only [hx32]) (hρy hx32) hl
        rw [hval] at h
        simp only [ite_true] at h
        -- `y` is not an integer, so its exponent is negative
        have hE : (wME wy).2.2 ≤ 0 := by
          by_contra hE
          have h1 : (wME wy).2.2 = ((wME wy).2.2.toNat : ℤ) := by omega
          have h2 : -x = (((wME wy).2.1 * 2 ^ (wME wy).2.2.toNat : ℕ) : ℝ) := by
            rw [← hval, h1, zpow_natCast]; push_cast; rfl
          refine hreg _ (show x = -(((wME wy).2.1 * 2 ^ (wME wy).2.2.toNat : ℕ) : ℝ) by
            rw [← h2, neg_neg])
        have hr2 : (stirV (wME wy).2.1 (wME wy).2.2 ρy (ln wy) true).2 = 0 := by
          unfold stirV; dsimp only; rw [ite_eq_left hE]
        rw [hr2, Nat.cast_zero, zpow_zero, mul_one, add_zero] at h
        rw [show (1 : ℝ) - x = -x + 1 by ring]
        exact h.trans (by norm_num)
      · have hx32 : -32 < x := by
          have h1 : -(wFix wx) < 32 * 2 ^ 192 := not_le.1 h32
          have h2 : -(wFix wx : ℝ) < 32 * 2 ^ 192 := by exact_mod_cast h1
          rw [hex] at h2
          have h3 : (2 : ℝ) ^ 192 * -x < 2 ^ 192 * 32 := by linarith only [h2]
          have h4 := lt_of_mul_lt_mul_left h3 hp.le
          linarith only [h4]
        have hnn : (0 : ℤ) ≤ 2 ^ 192 - wFix wx := by
          have : wFix wx ≤ -2 ^ 191 := hle
          omega
        have c3 : ((((2 : ℤ) ^ 192 - wFix wx).toNat : ℕ) : ℝ) = 2 ^ 192 * (1 - x) := by
          have h1 := Int.toNat_of_nonneg hnn
          have h2 : ((((2 : ℤ) ^ 192 - wFix wx).toNat : ℕ) : ℝ) = 2 ^ 192 - wFix wx := by
            exact_mod_cast h1
          rw [h2, hex]; ring
        have r1 : 2 ^ 191 ≤ ((2 : ℤ) ^ 192 - wFix wx).toNat := by
          have : (2 : ℤ) ^ 191 ≤ 2 ^ 192 - wFix wx := by
            have : wFix wx ≤ -2 ^ 191 := hle
            omega
          omega
        have r2 : ((2 : ℤ) ^ 192 - wFix wx).toNat < 33 * 2 ^ 192 := by
          have h1 : -(wFix wx) < 32 * 2 ^ 192 := not_le.1 h32
          omega
        have h := gEval_spec r1 r2
        rw [c3, mul_div_cancel_left₀ _ hp.ne'] at h
        exact h.trans (by norm_num)
    have hlow : 1 / 64 ≤ |lgam x| := by
      refine lgam_neg_lb hxh hreg (fun h16 => ?_) (zc_miss hex hmiss)
      have hM := wME_M_lt wx
      have habsx : wval wx = |x| := by rw [hx, abs_wsval]
      have hwv : ((wME wx).2.1 : ℝ) * 2 ^ (wME wx).2.2 = |x| := habsx
      have hE : -48 ≤ (wME wx).2.2 := by
        by_contra hc
        have e1 : (2 : ℝ) ^ (wME wx).2.2 ≤ 2 ^ (-49 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have e2 : (((wME wx).2.1 : ℕ) : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hM.le
        have e3 := mul_le_mul e2 e1 (by positivity) (by positivity)
        have e4 : (2 : ℝ) ^ 53 * 2 ^ (-49 : ℤ) = 16 := by norm_num
        have h1 : |x| = -x := abs_of_neg x0
        have h2 : (16 : ℝ) ≤ |x| := by linarith only [h1, h16]
        have h3 : |x| ≤ 16 := by linarith only [hwv, e3, e4]
        have h4 : x = -16 := by linarith only [h1, h2, h3]
        exact hreg 16 (by rw [h4]; norm_num)
      set k := ((wME wx).2.2 + 48).toNat with hk
      have hkE : ((k : ℕ) : ℤ) = (wME wx).2.2 + 48 := Int.toNat_of_nonneg (by omega)
      refine ⟨-((wME wx).2.1 * 2 ^ k : ℕ), ?_⟩
      have h2 : (2 : ℝ) ^ (wME wx).2.2 = 2 ^ k * 2 ^ (-48 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num), hkE]; congr 1; omega
      have h3 : x = -|x| := by rw [abs_of_neg x0, neg_neg]
      rw [h3, ← hwv, h2]
      push_cast
      ring
    set lg : ℤ := if 32 * 2 ^ 192 ≤ -wFix wx then
        (stirV (wME wy).2.1 (wME wy).2.2 ρy (ln wy) true).1
        else gEval (2 ^ 192 - wFix wx).toNat with hlgd
    dsimp only
    rw [Nat.cast_zero, zpow_zero, mul_one]
    set V : ℤ := gEval (2 ^ 192 + wFix wt).toNat + gEval (2 ^ 192 - wFix wt).toNat -
      ln (wt % 2 ^ 63) - lg with hV
    have e : (V : ℝ) / 2 ^ 192 - lgam x = ((V : ℝ) - 2 ^ 192 * lgam x) / 2 ^ 192 := by field_simp
    rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have e2 : (V : ℝ) - 2 ^ 192 * lgam x =
        ((gEval (2 ^ 192 + wFix wt).toNat : ℝ) - 2 ^ 192 * Real.log (Real.Gamma (1 + t))) +
        ((gEval (2 ^ 192 - wFix wt).toNat : ℝ) - 2 ^ 192 * Real.log (Real.Gamma (1 - t))) -
        ((ln (wt % 2 ^ 63) : ℝ) - 2 ^ 192 * Real.log |t|) -
        ((lg : ℝ) - 2 ^ 192 * Real.log (Real.Gamma (1 - x))) := by
      rw [hV, hL]; push_cast; ring
    have htot : |(V : ℝ) - 2 ^ 192 * lgam x| ≤ 2 ^ 43 + 2 ^ 43 + 4 + 2 ^ 56 := by
      rw [e2]
      exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add g1 g2)) hlt)) hlg)
    refine htot.trans ?_
    have h7 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hlow (by positivity : (0 : ℝ) ≤ 2 ^ 124)) hp.le
    refine le_trans ?_ h7
    norm_num

end Mathri.Lgamma
