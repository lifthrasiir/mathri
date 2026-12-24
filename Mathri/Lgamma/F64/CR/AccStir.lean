/-
Stirling's value of the accurate path of `lgamma`: `stirV_spec`, from the parts in `AccSer.lean`.
-/
module

public import Mathri.Lgamma.F64.CR.Acc
import Mathri.Lgamma.F64.CR.AccSer
import Mathri.Lgamma.F64.CR.AccConsts

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real

set_option exponentiation.threshold 2000

/-- The size of Stirling's `B`. -/
private theorem stir_Bt_le (plus : Bool) {y lam C Er : ℝ} (hlogy0 : 0 ≤ Real.log y)
    (hlam : lam = 2 ^ 192 * Real.log y) (hC1 : |C| ≤ 1) (hEr1 : |Er| ≤ 1) :
    |(if plus then -(lam / 2) else lam / 2) -
        (2 ^ 192 * (Real.log (2 * Real.pi) / 2) + 2 ^ 192 * C + 2 ^ 192 * Er)| ≤
      2 ^ 192 * (Real.log y + 4) := by
  have h2π : |Real.log (2 * Real.pi) / 2| ≤ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * Real.pi / 4 by positivity)
    have h2 : Real.log (2 * Real.pi / 4) = Real.log (2 * Real.pi) - Real.log 4 :=
      Real.log_div (by positivity) (by norm_num)
    have h3 : Real.log 4 ≤ 2 := by
      have e : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith only [this, e]
    have h4 : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by linarith only [Real.pi_gt_three])
    have h5 := Real.pi_le_four
    rw [abs_of_nonneg (by linarith only [h4])]
    linarith only [h1, h2, h3, h5]
  have h1 : |(if plus then -(lam / 2) else lam / 2)| ≤ 2 ^ 192 * Real.log y := by
    have h2 : |lam / 2| ≤ 2 ^ 192 * Real.log y := by
      rw [hlam, abs_of_nonneg (by positivity)]
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ 192) hlogy0
      linarith only [this]
    split_ifs
    · rwa [abs_neg]
    · exact h2
  have h3 : |2 ^ 192 * (Real.log (2 * Real.pi) / 2) + 2 ^ 192 * C + 2 ^ 192 * Er| ≤
      2 ^ 192 * 4 := by
    rw [← mul_add, ← mul_add, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    linarith only [h2π, hC1, hEr1]
  rw [mul_add]
  exact (abs_sub _ _).trans (add_le_add h1 h3)

/-! ## Stirling's value -/

/-- **Stirling**: for `y = M·2^E ≥ 32`, `M·ρ₀` within `2^194` of `2^244` and `ly` within `4` of
`log y·2^192`, `stirV` is `log Γ(y)` (or `log Γ(1 + y)` with `plus`) within `2^(56 + E')` units of
`2^(E' - 192)`, `E'` its exponent. -/
theorem stirV_spec {M : ℕ} {E : ℤ} {ρ₀ : ℕ} {ly : ℤ} (plus : Bool) (hM : M < 2 ^ 53)
    (hy : (32 : ℝ) ≤ M * 2 ^ E) (hρ : |(M : ℝ) * ρ₀ - 2 ^ 244| ≤ 2 ^ 194)
    (hl : |(ly : ℝ) - 2 ^ 192 * Real.log (M * 2 ^ E)| ≤ 4) :
    |((stirV M E ρ₀ ly plus).1 : ℝ) * 2 ^ ((stirV M E ρ₀ ly plus).2 : ℤ) -
        2 ^ 192 * Real.log (Real.Gamma (M * 2 ^ E + if plus then 1 else 0))| ≤
      2 ^ (56 + (stirV M E ρ₀ ly plus).2 : ℤ) := by
  set y : ℝ := M * 2 ^ E with hyd
  have hM0 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [hyd, h] at hy; norm_num at hy
    · exact h
  have hy0 : (0 : ℝ) < y := by linarith only [hy]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hMlt : (M : ℝ) < 2 ^ 53 := by exact_mod_cast hM
  have hE47 : -47 ≤ E := by
    by_contra hc
    have h1 : (2 : ℝ) ^ E ≤ 2 ^ (-48 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 := mul_le_mul hMlt.le h1 (by positivity) (by positivity)
    have h3 : (2 : ℝ) ^ 53 * 2 ^ (-48 : ℤ) = 32 := by norm_num
    have h4 : y < 32 := by
      have h5 : y < 2 ^ 53 * 2 ^ E := mul_lt_mul_of_pos_right hMlt (by positivity)
      have h6 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ 53)
      linarith only [h3, h5, h6]
    exact absurd hy (not_le.2 h4)
  -- Newton
  set t : ℝ := 2 ^ 244 / (M : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have hρ0 : |(ρ₀ : ℝ) - t| ≤ t / 2 ^ 50 := by
    have e : (ρ₀ : ℝ) - t = ((M : ℝ) * ρ₀ - 2 ^ 244) / M := by rw [ht]; field_simp
    rw [e, abs_div, abs_of_pos hM', ht, div_right_comm]
    refine div_le_div_of_nonneg_right (hρ.trans_eq ?_) hM'.le
    rw [show (2 : ℝ) ^ 244 = 2 ^ 194 * 2 ^ 50 by rw [← pow_add]]
    exact (mul_div_cancel_right₀ _ (by positivity)).symm
  have hρ2 := newt2_spec hM0 hM ht hρ0
  set ρ := newt M (newt M ρ₀) with hρd
  -- `r ≈ 2^192/y`
  set r : ℤ := if E + 52 < 256 then ((ρ / 2 ^ (E + 52).toNat : ℕ) : ℤ) else 0 with hrd
  have hr : |(r : ℝ) - 2 ^ 192 / y| ≤ 2 := stir_r_le hM0 hyd hy ht hρ2 hE47
  have hS := abs_stir_sub_le hy hr
  have hrem := stir_rem_le hy
  -- `B`
  set S := fmul r (fhor (fmul r r) F64.CR.AccData.stir) with hSd
  set half := ly.tdiv 2 with hhalf
  set B : ℤ := (if plus then -half else half) - (hl2piW + S) with hBd
  set lam : ℝ := 2 ^ 192 * Real.log y with hlam
  set C : ℝ := stirCorrK 19 y with hCd
  set Er : ℝ := stirEK 19 y with hErd
  set Bt : ℝ := (if plus then -(lam / 2) else lam / 2) -
    (2 ^ 192 * (Real.log (2 * Real.pi) / 2) + 2 ^ 192 * C + 2 ^ 192 * Er) with hBt
  have hhalfe : |(half : ℝ) - lam / 2| ≤ 3 := by
    have h1 := Int.tmod_add_mul_tdiv ly 2
    have h2 : |ly.tmod 2| ≤ 1 := by
      have : (ly.tmod 2).natAbs < 2 := by
        rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by norm_num)
      rw [Int.abs_eq_natAbs]; omega
    have h3 : |((ly.tmod 2 : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h2
    have h4 : ((ly.tmod 2 : ℤ) : ℝ) + 2 * (half : ℝ) = ly := by exact_mod_cast h1
    have e : (half : ℝ) - lam / 2 = ((ly : ℝ) - lam) / 2 - ((ly.tmod 2 : ℤ) : ℝ) / 2 := by
      rw [← h4]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_two]
    have h5 : |(ly : ℝ) - lam| ≤ 4 := hl
    linarith only [h5, h3]
  have hBB : |(B : ℝ) - Bt| ≤ 2 ^ 53 := by
    have h1 := hl2piW_err
    have h2 : |2 ^ 192 * Er| ≤ 2 ^ 52 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192)]
      refine (mul_le_mul_of_nonneg_left hrem (by positivity)).trans_eq ?_
      norm_num
    have h3 : |((if plus then -half else half : ℤ) : ℝ) - (if plus then -(lam / 2) else lam / 2)| ≤
        3 := by
      split_ifs
      · rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]; exact hhalfe
      · exact hhalfe
    have e : (B : ℝ) - Bt = (((if plus then -half else half : ℤ) : ℝ) -
        (if plus then -(lam / 2) else lam / 2)) -
        (((hl2piW : ℝ) - 2 ^ 192 * (Real.log (2 * Real.pi) / 2)) + ((S : ℝ) - 2 ^ 192 * C)) +
        2 ^ 192 * Er := by
      rw [hBd, hBt, Int.cast_sub, Int.cast_add]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add le_rfl (abs_add_le _ _)) le_rfl).trans ?_
    have h4 : (3 : ℝ) + (2 ^ 10 + 16) + 2 ^ 52 ≤ 2 ^ 53 := by norm_num
    exact (add_le_add (add_le_add h3 (add_le_add h1 hS)) h2).trans h4
  -- the true value
  have hT : 2 ^ 192 * Real.log (Real.Gamma (y + if plus then 1 else 0)) =
      y * (lam - 2 ^ 192) - Bt := by
    have hG : Real.log (Real.Gamma y) = stirMain y + C + Er := by
      rw [hCd, hErd]; unfold stirEK; ring
    have hmain : stirMain y = (y - 1 / 2) * Real.log y - y + Real.log (2 * Real.pi) / 2 := rfl
    rw [hmain] at hG
    have hGp : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy0
    have h1 : Real.log (Real.Gamma (y + if plus then 1 else 0)) =
        Real.log (Real.Gamma y) + if plus then Real.log y else 0 := by
      split_ifs
      · rw [Real.Gamma_add_one hy0.ne', Real.log_mul hy0.ne' hGp.ne', add_comm]
      · rw [add_zero, add_zero]
    rw [h1, hG, hBt, hlam]
    split_ifs <;> ring
  -- the two exponents
  have hMy : |y * (ly : ℝ) - y * lam| ≤ 4 * y := by
    rw [← mul_sub, abs_mul, abs_of_pos hy0, mul_comm 4]
    exact mul_le_mul_of_nonneg_left hl hy0.le
  have hyE : y ≤ 2 ^ 53 * 2 ^ E := mul_le_mul_of_nonneg_right hMlt.le (by positivity)
  have hres : stirV M E ρ₀ ly plus =
      if E ≤ 0 then ((((M : ℤ) * (ly - 2 ^ 192)) * 2 ^ (192 + E).toNat).tdiv (2 ^ 192) - B, 0)
      else (((M : ℤ) * (ly - 2 ^ 192)) -
        (B * (if E ≤ 192 then 2 ^ (192 - E).toNat else 0)).tdiv (2 ^ 192), E.toNat) := rfl
  have htd : ∀ a : ℤ, |((a.tdiv (2 ^ 192) : ℤ) : ℝ) - a / 2 ^ 192| ≤ 1 := by
    intro a
    have := abs_fmul_sub_le a 1
    rw [Int.cast_one, mul_one] at this
    unfold fmul at this
    rwa [mul_one] at this
  have hMAe : (((M : ℤ) * (ly - 2 ^ 192) : ℤ) : ℝ) = M * ((ly : ℝ) - 2 ^ 192) := by
    push_cast; ring
  rw [hres, hT]
  by_cases hE : E ≤ 0
  · rw [ite_eq_left hE]
    dsimp only
    set W : ℤ := (((M : ℤ) * (ly - 2 ^ 192)) * 2 ^ (192 + E).toNat).tdiv (2 ^ 192) with hW
    have h1 := htd (((M : ℤ) * (ly - 2 ^ 192)) * 2 ^ (192 + E).toNat)
    rw [← hW] at h1
    have h2 : ((((M : ℤ) * (ly - 2 ^ 192)) * 2 ^ (192 + E).toNat : ℤ) : ℝ) / 2 ^ 192 =
        y * ((ly : ℝ) - 2 ^ 192) := by
      have h3 : (2 : ℝ) ^ (192 + E).toNat = 2 ^ 192 * 2 ^ E := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ (by norm_num)]; norm_num
      rw [Int.cast_mul, hMAe, Int.cast_pow, Int.cast_ofNat, h3, hyd]
      field_simp
    rw [h2] at h1
    have hy53 : y ≤ 2 ^ 53 := by
      have h4 : (2 : ℝ) ^ E ≤ 1 := by
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hE
        rwa [zpow_zero] at this
      refine hyE.trans ?_
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 ^ 53)
      rwa [mul_one] at this
    have e : ((W - B : ℤ) : ℝ) * 2 ^ ((0 : ℕ) : ℤ) - (y * (lam - 2 ^ 192) - Bt) =
        ((W : ℝ) - y * ((ly : ℝ) - 2 ^ 192)) + (y * (ly : ℝ) - y * lam) - ((B : ℝ) - Bt) := by
      rw [Int.cast_sub, Nat.cast_zero, zpow_zero, mul_one]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    have h5 : (1 : ℝ) + 4 * 2 ^ 53 + 2 ^ 53 ≤ 2 ^ (56 + ((0 : ℕ) : ℤ)) := by norm_num
    refine le_trans ?_ h5
    exact add_le_add (add_le_add h1 (hMy.trans (by linarith only [hy53]))) hBB
  · rw [ite_eq_right hE]
    dsimp only
    have hEn : ((E.toNat : ℕ) : ℤ) = E := Int.toNat_of_nonneg (by omega)
    rw [hEn]
    have h2E : (1 : ℝ) ≤ 2 ^ E := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (0 : ℤ) ≤ E by omega)
      rwa [zpow_zero] at this
    have h56 : (2 : ℝ) ^ (56 + E) = 2 ^ 56 * 2 ^ E := by
      rw [zpow_add₀ (by norm_num)]; norm_num
    set Z : ℤ := (B * (if E ≤ 192 then 2 ^ (192 - E).toNat else 0)).tdiv (2 ^ 192) with hZ
    have e : (((M : ℤ) * (ly - 2 ^ 192) - Z : ℤ) : ℝ) * 2 ^ E - (y * (lam - 2 ^ 192) - Bt) =
        (y * (ly : ℝ) - y * lam) - ((Z : ℝ) * 2 ^ E - Bt) := by
      rw [Int.cast_sub, hMAe, hyd]; ring
    rw [e, h56]
    refine (abs_sub _ _).trans ?_
    have h4 : |y * (ly : ℝ) - y * lam| ≤ 2 ^ 55 * 2 ^ E := by
      refine hMy.trans ?_
      have : (2 : ℝ) ^ 55 = 4 * 2 ^ 53 := by norm_num
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_left hyE (by norm_num)
    have h5 : |(Z : ℝ) * 2 ^ E - Bt| ≤ 2 ^ 54 * 2 ^ E := by
      by_cases h192 : E ≤ 192
      · have h6 := htd (B * (if E ≤ 192 then 2 ^ (192 - E).toNat else 0))
        rw [← hZ, ite_eq_left h192] at h6
        have h7 : ((B * 2 ^ (192 - E).toNat : ℤ) : ℝ) / 2 ^ 192 = (B : ℝ) / 2 ^ E := by
          have h8 : (2 : ℝ) ^ (192 - E).toNat = 2 ^ 192 / 2 ^ E := by
            rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ (by norm_num)]; norm_num
          rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, h8]
          field_simp
        rw [h7] at h6
        have h9 : |(Z : ℝ) * 2 ^ E - B| ≤ 2 ^ E := by
          have h10 : (Z : ℝ) * 2 ^ E - B = ((Z : ℝ) - B / 2 ^ E) * 2 ^ E := by field_simp
          rw [h10, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ E)]
          have := mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ 2 ^ E)
          rwa [one_mul] at this
        have h11 := abs_sub_le ((Z : ℝ) * 2 ^ E) (B : ℝ) Bt
        have h12 : (2 : ℝ) ^ E + 2 ^ 53 ≤ 2 ^ 54 * 2 ^ E := by
          have := mul_le_mul_of_nonneg_left h2E (by positivity : (0 : ℝ) ≤ 2 ^ 53)
          have h13 : (2 : ℝ) ^ 54 = 2 * 2 ^ 53 := by norm_num
          have h14 : (1 : ℝ) ≤ 2 ^ 53 := by norm_num
          have h15 := mul_le_mul_of_nonneg_right h14 (by positivity : (0 : ℝ) ≤ 2 ^ E)
          rw [mul_one] at this
          rw [one_mul] at h15
          rw [h13]
          linarith only [this, h15]
        exact h11.trans ((add_le_add h9 hBB).trans h12)
      · have hZ0 : Z = 0 := by
          rw [hZ, ite_eq_right h192, mul_zero, Int.zero_tdiv]
        rw [hZ0, Int.cast_zero, zero_mul, zero_sub, abs_neg]
        set k := (E - 192).toNat with hk
        have hkE : ((k : ℕ) : ℤ) = E - 192 := Int.toNat_of_nonneg (by omega)
        have h2k : (2 : ℝ) ^ E = 2 ^ 192 * 2 ^ k := by
          have : E = 192 + (k : ℤ) := by omega
          rw [this, zpow_add₀ (by norm_num), zpow_natCast]; norm_num
        have hlogy : Real.log y ≤ 53 + E := by
          have h1 := Real.log_le_log hy0 hyE
          have h2 : Real.log ((2 : ℝ) ^ 53 * 2 ^ E) = (53 + E) * Real.log 2 := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_zpow]
            push_cast; ring
          have h3 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith only [this]
          have h4 : (0 : ℝ) ≤ 53 + E := by
            have : (0 : ℝ) ≤ E := by exact_mod_cast (show (0 : ℤ) ≤ E by omega)
            linarith only [this]
          have h5 := mul_le_mul_of_nonneg_left h3 h4
          linarith only [h1, h2, h5]
        have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith only [hy])
        have hC1 : |C| ≤ 1 := abs_stirCorr_le hy
        have hEr1 : |Er| ≤ 1 := hrem.trans (by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
        have hBtb : |Bt| ≤ 2 ^ 192 * (Real.log y + 4) :=
          stir_Bt_le plus hlogy0 hlam hC1 hEr1
        have hfin : Real.log y + 4 ≤ 2 ^ 54 * 2 ^ k := by
          have hkk : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
          have hEk : (E : ℝ) = 192 + k := by
            have : E = 192 + (k : ℤ) := by omega
            exact_mod_cast this
          have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          have h2 := mul_le_mul_of_nonneg_right
            (show (1000 : ℝ) ≤ 2 ^ 54 by norm_num) (by positivity : (0 : ℝ) ≤ 2 ^ k)
          linarith only [hlogy, hEk, hkk, h1, h2]
        refine hBtb.trans ?_
        rw [h2k]
        refine (mul_le_mul_of_nonneg_left hfin (by positivity)).trans_eq ?_
        ring
    have h16 : (2 : ℝ) ^ 55 * 2 ^ E + 2 ^ 54 * 2 ^ E ≤ 2 ^ 56 * 2 ^ E := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact (add_le_add h4 h5).trans h16

end Mathri.Lgamma
