/-
The zero-cell path of the accurate path of `lgamma`: `zEval_spec` gives `lgL_spec` its hypothesis on
the zero cells, from the certificates of the cells' polynomials (`AccCert.zcells_spec`).
-/
module

public import Mathri.Lgamma.F64.CR.AccL
public import Mathri.Real.ListPoly
import Mathri.Lgamma.F64.CR.AccCert
import Mathri.Lgamma.F64.CR.AccHor

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real

set_option exponentiation.threshold 2000

/-- The data facts of the zero cells used by the Horner bound: `ρ ≤ 2^192`, at most `100`
coefficients, and no `x` below `2^-139` in any cell. -/
private theorem zcells_data :
    (F64.CR.AccData.zcells.all fun y =>
      decide (0 ≤ y.getD 2 0) && decide (y.getD 2 0 ≤ 2 ^ 192) &&
      decide ((y.drop 4).length ≤ 100) &&
      decide (y.getD 2 0 + 2 ^ 54 * 2 ^ (y.getD 0 0).toNat < |y.getD 1 0|)) = true := by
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

/-- **The zero cells**: a word `wx` in a zero cell evaluates to `log |Γ|` within `2^-124`,
relative, and `|log |Γ||` is at least `2^-60` there. -/
theorem zEval_spec_low
    {wx : ℕ} : ∀ y ∈ F64.CR.AccData.zcells, ∀ v : ℤ, zEval y (wFix wx) = some v →
      |(v : ℝ) - 2 ^ 192 * lgam (wsval wx)| ≤ 2 ^ 192 * |lgam (wsval wx)| / 2 ^ 124 ∧
        1 / 2 ^ 60 ≤ |lgam (wsval wx)| := by
  intro y hy v hv
  have hp : (0 : ℝ) < 2 ^ 192 := by positivity
  have hd := zcells_data
  rw [List.all_eq_true] at hd
  have hd' := hd y hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
  obtain ⟨⟨⟨hr0, hr1⟩, hlen⟩, hfar⟩ := hd'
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
  refine ⟨?_, hlow⟩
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
  refine htot.trans ?_
  have h3 : (101 : ℝ) ≤ 2 ^ 67 * |lgam x| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 2 ^ 67))
    norm_num
  have h4 : (2 : ℝ) ^ 192 * (1 / 2 ^ 130 * |lgam x|) = 2 ^ 62 * |lgam x| := by
    rw [← mul_assoc]; norm_num
  have h5 : (2 : ℝ) ^ 192 * |lgam x| / 2 ^ 124 = 2 ^ 68 * |lgam x| := by
    rw [show (2 : ℝ) ^ 192 = 2 ^ 68 * 2 ^ 124 by rw [← pow_add]]
    field_simp
  have h6 := abs_nonneg (lgam x)
  rw [h4, h5, show (2 : ℝ) ^ 68 = 2 ^ 67 + 2 ^ 67 by norm_num, add_mul]
  exact add_le_add h3 (mul_le_mul_of_nonneg_right (by norm_num) h6)

/-- The zero cells' bound alone, `lgL_spec`'s hypothesis. -/
theorem zEval_spec
    {wx : ℕ} : ∀ y ∈ F64.CR.AccData.zcells, ∀ v : ℤ, zEval y (wFix wx) = some v →
      |(v : ℝ) - 2 ^ 192 * lgam (wsval wx)| ≤ 2 ^ 192 * |lgam (wsval wx)| / 2 ^ 124 :=
  fun y hy v hv => (zEval_spec_low y hy v hv).1

end Mathri.Lgamma
