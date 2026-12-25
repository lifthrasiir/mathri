/-
The cheaper `X`, `T` of the middle tiers (`Mathri.Log1p.lpOnePlusQ`): with `X = RN(1 + x)`,

    T = x - (X - 1)

is `1 + x - X` up to `x = 2^51`, where `X - 1` is a binary64. Beyond, `X - 1` rounds, `T` may be `2^-52·X`,
and `X + T` misses `1 + x` by `2^-53` of itself, which is nothing against `log(1 + x) > 30` (`lpArgQ`).
-/
module

public import Mathri.Log1p.F64.DDSpec
import Mathri.Log1p.F64.CR.FastArg
import Mathri.Log1p.Real
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.Log.F64.CR.FastDDErr
import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `X - 1` is a binary64 for `1 ≤ X < 2^53`. -/
private theorem onGrid_pred {X : ℝ} (hX : OnGrid X) (h1 : 1 ≤ X) (h2 : X < 2 ^ 53) : OnGrid (X - 1) := by
  obtain ⟨E, e1, e2⟩ := exists_mem_Ico_zpow (by linarith only [h1] : 0 < X) (one_lt_two : (1 : ℝ) < 2)
  have hE0 : 0 ≤ E := by
    by_contra hc
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : E + 1 ≤ 0)
    rw [zpow_zero] at this; linarith only [this, e2, h1]
  have hE : E ≤ 52 := by
    by_contra hc
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (53 : ℕ) ≤ E)
    rw [zpow_natCast] at this; linarith only [this, e1, h2]
  obtain ⟨n, hn⟩ := exists_int_of_le hX E (by rw [abs_of_pos (by linarith only [h1])]; exact e1)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = 52 - E := ⟨(52 - E).toNat, by omega⟩
  have p0 : (0 : ℝ) < 2 ^ (E - 52) := by positivity
  have e : X - 1 = ((n - 2 ^ m : ℤ) : ℝ) * 2 ^ (E - 52) := by
    have : (2 : ℝ) ^ m * 2 ^ (E - 52) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), hm, show 52 - E + (E - 52) = 0 by ring, zpow_zero]
    push_cast; rw [sub_mul, this, ← hn]
  rw [e]
  refine onGrid_of_int_le _ _ ?_ (by omega)
  have h3 : |((n - 2 ^ m : ℤ) : ℝ)| * 2 ^ (E - 52) ≤ 2 ^ 53 * 2 ^ (E - 52) := by
    rw [← abs_of_pos p0, ← abs_mul, abs_of_pos p0, ← e, abs_of_nonneg (by linarith only [h1])]
    have : (2 : ℝ) ^ 53 * 2 ^ (E - 52) = 2 ^ (E + 1) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    rw [this]; linarith only [e2]
  have h4 := le_of_mul_le_mul_right h3 p0
  exact_mod_cast h4

/-- `log a` and `log b` for `a` near a large `b`. -/
private theorem log_near {a b : ℝ} (hb : 2 ^ 50 ≤ b) (h : |a - b| ≤ 21 / 20 / 2 ^ 53 * b) :
    |Real.log b - Real.log a| ≤ 11 / 10 / 2 ^ 53 ∧ 30 ≤ Real.log b := by
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hd : |(a - b) / b| ≤ 21 / 20 / 2 ^ 53 := by rw [abs_div, abs_of_pos hb0, div_le_iff₀ hb0]; exact h
  have hq : 0 < 1 + (a - b) / b := by linarith only [(abs_le.1 hd).1]
  have e : Real.log a = Real.log b + Real.log (1 + (a - b) / b) := by
    rw [← Real.log_mul hb0.ne' hq.ne']; congr 1; field_simp; ring
  have h1 := log1p_lin (x := (a - b) / b) (by linarith only [hd])
  have h2 := abs_sub_abs_le_abs_sub (Real.log (1 + (a - b) / b)) ((a - b) / b)
  have h3 : ((a - b) / b) ^ 2 ≤ 2 / 2 ^ 106 := by
    rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg _) hd 2; linarith only [this]
  refine ⟨?_, ?_⟩
  · rw [e, sub_add_cancel_left, abs_neg]; linarith only [h1, h2, h3, hd]
  · have := Real.log_le_log (by positivity) hb
    rw [Real.log_pow] at this
    have l2 := Real.log_two_gt_d9
    push_cast at this; linarith only [this, l2]

/-- **`X` and `T` of a middle tier**, as its kernel asks for them. -/
theorem lpArgQ {lo : BitVec 64} {x : Binary64} (hl0 : 0x3e50000000000000 ≤ lo.toNat)
    (hl1 : lo.toNat < 0x7fa0000000000000) (hd : lpDom lo x) :
    Fin64 (lpOnePlusQ x).1 ∧ Fin64 (lpOnePlusQ x).2 ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ val (lpOnePlusQ x).1 ∧
      val (lpOnePlusQ x).1 ≤ 2 ^ (1020 : ℤ) ∧
      |val (lpOnePlusQ x).2| ≤ (203 / 100 : ℝ) / 2 ^ 53 * val (lpOnePlusQ x).1 ∧
      1 / 2 ^ 27 ≤ |Real.log (val (lpOnePlusQ x).1 + val (lpOnePlusQ x).2)| ∧
      (|val (lpOnePlusQ x).2| ≤ (101 / 100 : ℝ) / 2 ^ 53 * val (lpOnePlusQ x).1 ∧
          Real.log (1 + val x) = Real.log (val (lpOnePlusQ x).1 + val (lpOnePlusQ x).2) ∨
        30 ≤ |Real.log (val (lpOnePlusQ x).1 + val (lpOnePlusQ x).2)| ∧
          |Real.log (1 + val x) - Real.log (val (lpOnePlusQ x).1 + val (lpOnePlusQ x).2)| ≤
            11 / 10 / 2 ^ 53) := by
  obtain ⟨fx, h26, h19, h1, -⟩ := lpDom_spec hl0 hl1 hd
  obtain ⟨fX, fT, k1, k2, k3, hXT⟩ := lpArg hl0 hl1 hd
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨h27, -⟩ := lp_ell fx (lp_ge_m1 fx h1) h26
  have e1 : (lpOnePlusQ x).1 = (lpOnePlus x).1 := rfl
  have e2 : (lpOnePlusQ x).2 = x - ((lpOnePlus x).1 - d64 wOne64) := rfl
  have vX : val (lpOnePlus x).1 = Model.roundAt fmt (1 + val x) := by
    rw [show (lpOnePlus x).1 = d64 wOne64 + x from rfl, add_val fX, v1]
  rw [e1, e2]
  have gT := onGrid_val fT
  generalize val (lpOnePlus x).2 = t at *
  set X := (lpOnePlus x).1
  have gX := onGrid_val fX
  have h23 : (2 : ℝ) ^ (1020 : ℤ) * 8 = 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1020 + 3 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have h20 : (2 : ℝ) ^ (1019 : ℤ) * 2 = 2 ^ (1020 : ℤ) := by
    rw [show (1020 : ℤ) = 1019 + 1 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have hM : (1 : ℝ) ≤ 2 ^ (1019 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  generalize (2 : ℝ) ^ (1019 : ℤ) = M9 at h19 h20 hM
  generalize (2 : ℝ) ^ (1020 : ℤ) = M at h23 h20 k2 ⊢
  have hX0 : 0 < val X := lt_of_lt_of_le (by positivity) k1
  have fD : Fin64 (X - d64 wOne64) := sub_fin fX f1 (by
    rw [v1, ← h23, abs_le]; constructor <;> linarith only [k2, hX0, h20, hM])
  have vD := sub_val fD
  rw [v1] at vD
  obtain ⟨b1, b2⟩ := abs_lt.1 h19
  rcases le_total (val x) (2 ^ 51) with hx | hx
  · -- `X - 1` is a binary64
    have gD : OnGrid (val X - 1) := by
      rcases le_total (val x) 1 with h | h
      · have k := add_err_onGrid onGrid_one (onGrid_val fx)
        have := f2s_first_onGrid .nearest (s := 1) (t := val x) onGrid_one (onGrid_val fx)
          (by rw [abs_one, abs_le]; constructor <;> linarith only [h, h1])
          (by rw [abs_one]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
        have g : OnGrid (1 - val X) := by rw [vX]; exact this
        have := onGrid_neg g
        rwa [neg_sub] at this
      · refine onGrid_pred gX ?_ ?_
        · rw [vX]; exact rn_ge onGrid_one (by linarith only [h])
        · have := (abs_le.1 k3).1; linarith only [this, hXT, hx]
    rw [roundAt_of_onGrid gD] at vD
    have eT : val x - val (X - d64 wOne64) = t := by rw [vD]; linarith only [hXT]
    have fT' : Fin64 (x - (X - d64 wOne64)) := sub_fin fx fD (by
      rw [eT, ← h23]; refine k3.trans ?_; linarith only [k2, hX0, h20, hM])
    have vT : val (x - (X - d64 wOne64)) = t := by rw [sub_exact fT' (by rw [eT]; exact gT), eT]
    rw [vT, hXT]
    exact ⟨fX, fT', k1, k2, k3.trans (mul_le_mul_of_nonneg_right (by norm_num) hX0.le), h27, .inl ⟨k3, rfl⟩⟩
  · have eD := rn_err (val X - 1)
    rw [← vD] at eD
    have hX1 := abs_le.1 k3
    have h0 : 0 ≤ val X - 1 := by linarith only [hX1.2, hXT, hx]
    rw [abs_of_nonneg h0] at eD
    have eD' := abs_le.1 eD
    have fT' : Fin64 (x - (X - d64 wOne64)) := sub_fin fx fD (by
      rw [← h23, abs_le]; constructor <;> linarith only [eD'.1, eD'.2, k2, hX0, h20, hM, b1, b2])
    have vT := sub_val fT'
    have b3 : |val x - val (X - d64 wOne64)| ≤ 202 / 100 / 2 ^ 53 * val X := by
      rw [abs_le]; constructor <;> linarith only [eD'.1, eD'.2, hX1.1, hX1.2, hXT, hx]
    have eT := rn_err (val x - val (X - d64 wOne64))
    rw [← vT] at eT
    have eT' := abs_le.1 (eT.trans (add_le_add_left (div_le_div_of_nonneg_right b3 (by norm_num)) _))
    have b3' := abs_le.1 b3
    obtain ⟨n1, n2⟩ := log_near (a := 1 + val x) (b := val X + val (x - (X - d64 wOne64)))
      (by linarith only [eT'.1, eD'.2, hx, hX1.1, hXT, hX1.2])
      (by rw [abs_le]; constructor <;> linarith only [eT'.1, eT'.2, eD'.1, eD'.2, hx, hX1.1, hXT, hX1.2])
    refine ⟨fX, fT', k1, k2, ?_, ?_, .inr ⟨?_, ?_⟩⟩
    · rw [abs_le]; constructor <;> linarith only [eT'.1, eT'.2, b3'.1, b3'.2, hx, hX1.1, hX1.2, hXT]
    · rw [abs_of_nonneg (by linarith only [n2])]; linarith only [n2]
    · rw [abs_of_nonneg (by linarith only [n2])]; exact n2
    · rw [abs_sub_comm]; exact n1

end Mathri.Log1p
