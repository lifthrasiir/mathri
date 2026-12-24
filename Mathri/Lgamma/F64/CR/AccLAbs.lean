/-
An absolute bound for `lgL` where `tgamma` takes it, `|x| < 2^53`: the exponent is `0` and the
value is within `2^-130` of `log |Γ(x)|` (`lgL_abs_spec`). `lgL_spec` (`AccL`) is relative,
which is weaker where `|log |Γ(x)||` is large. The paths' own bounds are absolute but in the
zero cells, where `|log |Γ(x)|| ≤ 1/8` (`zEval_abs`).
-/
module

public import Mathri.Lgamma.F64.CR.AccLAux
public import Mathri.Lgamma.F64.CR.AccLn
public import Mathri.Lgamma.Spec
import Mathri.Lgamma.F64.CR.AccCert
import Mathri.Lgamma.F64.CR.AccG
import Mathri.Lgamma.F64.CR.AccHor
import Mathri.Lgamma.F64.CR.AccStir
import Mathri.Lgamma.F64.CR.LinArith
import Mathri.Real.ListPoly

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real

set_option exponentiation.threshold 2000

/-- The data of the zero cells: `ρ ≤ 2^192`, at most `100` coefficients, no `x` below `2^-139`
in any cell, and values below `1/16`. -/
private theorem zcells_data :
    (F64.CR.AccData.zcells.all fun y =>
      decide (0 ≤ y.getD 2 0) && decide (y.getD 2 0 ≤ 2 ^ 192) &&
      decide ((y.drop 4).length ≤ 100) &&
      decide (y.getD 2 0 + 2 ^ 54 * 2 ^ (y.getD 0 0).toNat < |y.getD 1 0|) &&
      decide ((y.getD 3 0).natAbs + mbnd (y.drop 4) < 2 ^ 188)) = true := by
  decide +kernel

private theorem hErr_one (n : ℕ) : hErr 1 n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [hErr]
    | 1 => simp [hErr]
    | n + 2 =>
      have h := ih (n + 1) (by omega)
      simp only [hErr]
      push_cast at h ⊢
      linarith only [h]

/-- The zero cells, absolute: within `2^-130`. -/
private theorem zEval_abs
    {wx : ℕ} : ∀ y ∈ F64.CR.AccData.zcells, ∀ v : ℤ, zEval y (wFix wx) = some v →
      |(v : ℝ) - 2 ^ 192 * lgam (wsval wx)| ≤ 2 ^ 62 := by
  intro y hy v hv
  have hp : (0 : ℝ) < 2 ^ 192 := by positivity
  have hd := zcells_data
  rw [List.all_eq_true] at hd
  have hd' := hd y hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
  obtain ⟨⟨⟨⟨hr0, hr1⟩, hlen⟩, hfar⟩, hsmall⟩ := hd'
  set s := (y.getD 0 0).toNat with hsd
  set x := wsval wx with hxd
  unfold zEval at hv
  dsimp only at hv
  rw [← hsd] at hv
  set u : ℤ := wFix wx * 2 ^ s - y.getD 1 0 with hud
  have hv' : ¬ (y.getD 2 0 < |u|) ∧ y.getD 3 0 + fmul u (fhor u (y.drop 4)) = v := by
    by_cases h : y.getD 2 0 < |u|
    · rw [ite_eq_left h] at hv; exact absurd hv (by simp)
    · rw [ite_eq_right h] at hv; exact ⟨h, Option.some.inj hv⟩
  obtain ⟨hin, hval⟩ := hv'
  have hin' : |u| ≤ y.getD 2 0 := not_lt.1 hin
  -- the fixed point is exact
  obtain ⟨hf1, hfe⟩ := wFix_spec wx
  rw [← hxd] at hf1 hfe
  have hxbig : (1 : ℝ) / 2 ^ 139 ≤ |x| := by
    by_contra hc
    have h1 : |(wFix wx : ℝ)| ≤ 2 ^ 54 := by
      have h2 : |2 ^ 192 * x| ≤ 2 ^ 53 := by
        rw [abs_mul, abs_of_pos hp]
        refine (mul_le_mul_of_nonneg_left (not_le.1 hc).le hp.le).trans_eq ?_
        norm_num
      have h3 := abs_sub_abs_le_abs_sub (wFix wx : ℝ) (2 ^ 192 * x)
      have h4 : (2 : ℝ) ^ 53 + 1 ≤ 2 ^ 54 := by norm_num
      linarith only [h2, h3, hf1, h4]
    have h5 : |wFix wx| ≤ 2 ^ 54 := by exact_mod_cast h1
    have h6 : |wFix wx * 2 ^ s| ≤ 2 ^ 54 * 2 ^ s := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ s)]
      exact mul_le_mul_of_nonneg_right h5 (by positivity)
    have h7 := abs_sub_abs_le_abs_sub (y.getD 1 0) (wFix wx * 2 ^ s)
    rw [abs_sub_comm, ← hud] at h7
    omega
  have hex := hfe hxbig
  have hur : (u : ℝ) / 2 ^ 192 = x * 2 ^ s - (y.getD 1 0 : ℝ) / 2 ^ 192 := by
    rw [hud, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hex]
    field_simp
  have hR1 : |(u : ℝ) / 2 ^ 192| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_one hp]
    have : |u| ≤ 2 ^ 192 := hin'.trans hr1
    exact_mod_cast this
  obtain ⟨g, hg⟩ := F64.CR.AccCert.zcells_spec y hy
  have hu : |x * 2 ^ s - (y.getD 1 0 : ℝ) / 2 ^ 192| ≤ (y.getD 2 0 : ℝ) / 2 ^ 192 := by
    rw [← hur, abs_div, abs_of_pos hp]
    refine div_le_div_of_nonneg_right ?_ hp.le
    exact_mod_cast hin'
  obtain ⟨hmag, hlat⟩ := hg x hu
  -- `x` is on the lattice
  have hk : ∃ k : ℤ, x = k / 2 ^ g := by
    have hM : (wME wx).2.1 < 2 ^ 53 := by
      unfold wME
      dsimp only
      have : wx % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by positivity)
      split_ifs <;> omega
    have habs : |x| = (wME wx).2.1 * 2 ^ (wME wx).2.2 := by
      rw [hxd]; unfold wsval wval
      split_ifs <;> simp [abs_of_nonneg]
    have he : 0 ≤ (wME wx).2.2 + g := by
      by_contra hc
      have h1 : (2 : ℝ) ^ (wME wx).2.2 * 2 ^ g ≤ 1 / 2 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
        refine (zpow_le_zpow_right₀ (by norm_num) (show (wME wx).2.2 + g ≤ -1 by omega)).trans ?_
        norm_num
      have h2 : (((wME wx).2.1 : ℕ) : ℝ) < 2 ^ 53 := by exact_mod_cast hM
      have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (wME wx).2.1 : (0 : ℝ) ≤ _)
      rw [habs, mul_assoc] at hmag
      have h4 : (2 : ℝ) ^ 53 = 2 * 2 ^ 52 := by norm_num
      linarith only [hmag, h2, h3, h4]
    set j := ((wME wx).2.2 + g).toNat with hj
    have hjc : ((j : ℕ) : ℤ) = (wME wx).2.2 + g := Int.toNat_of_nonneg he
    have h5 : |x| * 2 ^ g = (((wME wx).2.1 * 2 ^ j : ℕ) : ℝ) := by
      have h6 : (2 : ℝ) ^ (wME wx).2.2 * 2 ^ g = 2 ^ j := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_natCast, hjc]
      rw [habs, mul_assoc, h6]; push_cast; ring
    have hg0 : (0 : ℝ) < 2 ^ g := by positivity
    rcases abs_cases x with ⟨h7, -⟩ | ⟨h7, -⟩
    · refine ⟨((wME wx).2.1 * 2 ^ j : ℕ), ?_⟩
      rw [eq_div_iff hg0.ne', ← h7, h5, Int.cast_natCast]
    · refine ⟨-((wME wx).2.1 * 2 ^ j : ℕ), ?_⟩
      rw [eq_div_iff hg0.ne', Int.cast_neg, Int.cast_natCast, ← h5, h7, neg_mul, neg_neg]
  obtain ⟨k, hk⟩ := hk
  obtain ⟨hpoly, hlow⟩ := hlat k hk
  -- Horner's error
  have hH := fhor_err (R := 1) hR1 (y.drop 4)
  have hHn : hErr 1 (y.drop 4).length ≤ 100 :=
    (hErr_one _).trans (by exact_mod_cast hlen)
  set H := fhor u (y.drop 4) with hHd
  set t : ℝ := (u : ℝ) / 2 ^ 192 with htd
  set Q := pv (fixP (y.drop 4)) t with hQ
  have hfm := abs_fmul_sub_le u H
  have hP : pv ((y.getD 3 0 :: y.drop 4).map fun a : ℤ => (a : ℚ) / 2 ^ 192) t =
      (y.getD 3 0 : ℝ) / 2 ^ 192 + t * Q := by
    have e : (y.drop 4).map (fun a : ℤ => (a : ℚ) / 2 ^ 192) = fixP (y.drop 4) := by
      have h : ∀ l : List ℤ, (l.map fun a : ℤ => (a : ℚ) / 2 ^ 192) = fixP l := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih => simpa [fixP] using ih
      exact h _
    rw [List.map_cons, pv_cons, e, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
      Rat.cast_ofNat]
  rw [← hur] at hpoly
  have hsum : |(v : ℝ) - 2 ^ 192 * pv ((y.getD 3 0 :: y.drop 4).map fun a : ℤ =>
      (a : ℚ) / 2 ^ 192) t| ≤ 101 := by
    rw [hP]
    have e : (v : ℝ) - 2 ^ 192 * ((y.getD 3 0 : ℝ) / 2 ^ 192 + t * Q) =
        ((fmul u H : ℝ) - (u : ℝ) * H / 2 ^ 192) + t * ((H : ℝ) - 2 ^ 192 * Q) := by
      rw [← hval, Int.cast_add, htd]; field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have i1 := mul_le_mul hR1 (hH.trans hHn) (abs_nonneg _) zero_le_one
    exact (add_le_add hfm i1).trans (by norm_num)
  have htot : |(v : ℝ) - 2 ^ 192 * lgam x| ≤ 101 + 2 ^ 192 * (1 / 2 ^ 130 * |lgam x|) := by
    have h1 := abs_sub_le (v : ℝ) (2 ^ 192 * pv ((y.getD 3 0 :: y.drop 4).map fun a : ℤ =>
      (a : ℚ) / 2 ^ 192) t) (2 ^ 192 * lgam x)
    have h2 : |2 ^ 192 * pv ((y.getD 3 0 :: y.drop 4).map fun a : ℤ => (a : ℚ) / 2 ^ 192) t -
        2 ^ 192 * lgam x| ≤ 2 ^ 192 * (1 / 2 ^ 130 * |lgam x|) := by
      rw [← mul_sub, abs_mul, abs_of_pos hp, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hpoly hp.le
    exact h1.trans (add_le_add hsum h2)
  -- the value is small, hence so is the logarithm
  have hv188 : |(v : ℝ)| ≤ 2 ^ 188 := by
    have h1 : u.natAbs ≤ 2 ^ 192 := by
      have : |u| ≤ 2 ^ 192 := hin'.trans hr1
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    have h2 := (fmul_abs_le (h := H) h1).trans (fhor_abs_le h1 (y.drop 4))
    have h3 : v.natAbs ≤ 2 ^ 188 := by
      rw [← hval]
      exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add_left h2 _).trans hsmall.le)
    have h4 : |v| ≤ 2 ^ 188 := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast h3
    exact_mod_cast h4
  have e4 : (2 : ℝ) ^ 192 * (1 / 2 ^ 130 * |lgam x|) = 2 ^ 62 * |lgam x| := by
    rw [← mul_assoc]; norm_num
  rw [e4] at htot
  have hL : |lgam x| ≤ 1 / 8 := by
    have h1 := abs_sub_abs_le_abs_sub (2 ^ 192 * lgam x) (v : ℝ)
    rw [abs_sub_comm (2 ^ 192 * lgam x), abs_mul, abs_of_pos hp] at h1
    have h2 : ((2 : ℝ) ^ 192 - 2 ^ 62) * |lgam x| ≤ 2 ^ 188 + 101 := by
      linarith only [h1, htot, hv188]
    have h3 : (2 : ℝ) ^ 188 + 101 ≤ ((2 : ℝ) ^ 192 - 2 ^ 62) * (1 / 8) := by norm_num
    exact le_of_mul_le_mul_left (h2.trans h3) (by norm_num)
  refine htot.trans ?_
  have h5 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 ^ 62)
  have h6 : (101 : ℝ) + 2 ^ 62 * (1 / 8) ≤ 2 ^ 62 := by norm_num
  linarith only [h5, h6]

/-- **`log |Γ|`, absolute**: off the poles, for `|x| < 2^53`, the exponent of `lgL` is `0` and its
value within `2^-130` of `log |Γ(x)|`. -/
theorem lgL_abs_spec {ln : ℕ → ℤ}
    (hln : ∀ w : ℕ, 0 < w → w < 0x7ff0000000000000 →
      |(ln w : ℝ) - 2 ^ 192 * Real.log (wval w)| ≤ 4)
    {wx wt wy ρx ρy : ℕ}
    (x : ℝ) (hx : x = wsval wx) (hwx : wx % 2 ^ 63 < 0x7ff0000000000000)
    (hreg : ∀ n : ℕ, x ≠ -(n : ℝ)) (h53 : |x| < 2 ^ 53)
    (ht : x ≤ -1 / 2 → (wFix wt : ℝ) = 2 ^ 192 * (x - round x) ∧ wt % 2 ^ 63 < 0x7ff0000000000000 ∧
      wval (wt % 2 ^ 63) = |x - round x|)
    (hy : x ≤ -32 → wy < 0x7ff0000000000000 ∧ wsval wy = -x)
    (hρx : 32 ≤ x → |((wME wx).2.1 : ℝ) * ρx - 2 ^ 244| ≤ 2 ^ 194)
    (hρy : x ≤ -32 → |((wME wy).2.1 : ℝ) * ρy - 2 ^ 244| ≤ 2 ^ 194) :
    (lgL ln wx wt wy ρx ρy).2.2 = 0 ∧
      |((lgL ln wx wt wy ρx ρy).2.1 : ℝ) / 2 ^ 192 - lgam x| ≤ 1 / 2 ^ 130 := by
  have hp : (0 : ℝ) < 2 ^ 192 := by positivity
  -- in units of `2^-192`
  have fin : ∀ V : ℤ, |(V : ℝ) - 2 ^ 192 * lgam x| ≤ 2 ^ 62 →
      |(V : ℝ) / 2 ^ 192 - lgam x| ≤ 1 / 2 ^ 130 := by
    intro V hV
    have e : (V : ℝ) / 2 ^ 192 - lgam x = ((V : ℝ) - 2 ^ 192 * lgam x) / 2 ^ 192 := by field_simp
    rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact hV.trans (by norm_num)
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
    refine ⟨rfl, fin v ?_⟩
    obtain ⟨y, hy, h⟩ := List.mem_filterMap.1 (List.mem_of_head? hv)
    rw [hx]
    exact zEval_abs y hy v h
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
    have hE : (wME wx).2.2 ≤ 0 := by
      by_contra hE
      have hw1 : 2 ^ 52 ≤ (wME wx).2.1 := by
        by_contra hM
        have h1 : (wME wx).2.2 = -1074 := by
          unfold wME at hM ⊢
          dsimp only at hM ⊢
          split_ifs at hM
          · omega
          · omega
        omega
      have h2 : (2 : ℝ) ^ 52 ≤ ((wME wx).2.1 : ℕ) := by exact_mod_cast hw1
      have h3 : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (wME wx).2.2 :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h4 := mul_le_mul h2 h3 (by positivity) (Nat.cast_nonneg _)
      rw [hval, zpow_one, ← pow_succ] at h4
      rw [abs_of_pos x0] at h53
      exact absurd h53 (not_lt.2 h4)
    have hr2 : (stirV (wME wx).2.1 (wME wx).2.2 ρx (ln wx) false).2 = 0 := by
      unfold stirV; dsimp only; rw [ite_eq_left hE]
    rw [hr2, Nat.cast_zero, zpow_zero, mul_one, add_zero] at h
    have hLx : lgam x = Real.log (Real.Gamma x) := lgam_pos_eq x0
    rw [← hLx] at h
    exact ⟨hr2, fin _ (h.trans (by norm_num))⟩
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
    refine ⟨rfl, fin _ ?_⟩
    have r2 : (wFix wx).toNat < 33 * 2 ^ 192 := by
      have h7 : wFix wx < 32 * 2 ^ 192 := not_le.1 hs
      omega
    have r1 : 2 ^ 191 ≤ (wFix wx).toNat := by omega
    have h := gEval_spec r1 r2
    rw [ha, mul_div_cancel_left₀ _ hp.ne', ← lgam_pos_eq (by linarith only [h5])] at h
    exact h.trans (by norm_num)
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
    refine ⟨rfl, fin _ ?_⟩
    set V : ℤ := gEval a - ln (wx % 2 ^ 63) with hV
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
    exact htot.trans (by norm_num)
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
    set lg : ℤ := if 32 * 2 ^ 192 ≤ -wFix wx then
        (stirV (wME wy).2.1 (wME wy).2.2 ρy (ln wy) true).1
        else gEval (2 ^ 192 - wFix wx).toNat with hlgd
    dsimp only
    refine ⟨rfl, fin _ ?_⟩
    set V : ℤ := gEval (2 ^ 192 + wFix wt).toNat + gEval (2 ^ 192 - wFix wt).toNat -
      ln (wt % 2 ^ 63) - lg with hV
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
    exact htot.trans (by norm_num)

end Mathri.Lgamma
