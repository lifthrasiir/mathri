/-
The last steps of the binary64 `softmax2`: the quotient of two double-doubles, rounded once
(`quo_spec`), and its product by a power of two, faithful in the subnormal range too
(`scale_round`).
-/
module

public import Mathri.Softmax2.F64.P0.Fn
import Mathri.F64.Exact
import Mathri.F64.Err
public import Mathri.F64.EFT
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Softmax2.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem t120 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem big {z : ℝ} (h : |z| ≤ 2 ^ 10) : |z| ≤ 2 ^ 1000 :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- One rounded quotient by `1 ≤ s`. -/
private theorem op_div {a s : Binary64} (fa : Fin64 a) (fs : Fin64 s) (h1 : 1 ≤ val s)
    (ha : |val a| ≤ 2 ^ 10) :
    Fin64 (a / s) ∧ |val a / val s| ≤ |val a| ∧
      |val (a / s) - val a / val s| ≤ 1 / 2 ^ 53 * |val a| + 1 / 2 ^ 1000 := by
  have s0 : 0 < val s := by linarith only [h1]
  have h : |val a / val s| ≤ |val a| := by
    rw [abs_div, abs_of_pos s0]; exact div_le_self (abs_nonneg _) h1
  have f := div_fin fa fs s0.ne' (big64 (h.trans (ha.trans (by norm_num))))
  refine ⟨f, h, ?_⟩
  have e := rerr (val a / val s)
  rw [← div_val fs f] at e
  linarith only [e, h]

/-- **The quotient** is one rounding of `(nh + nl)/(s + sl)` within `2^-80`. -/
theorem quo_spec {nh nl s sl : Binary64} (f1 : Fin64 nh) (f2 : Fin64 nl) (f3 : Fin64 s)
    (f4 : Fin64 sl) (h1 : 1 / 2 ≤ val nh) (h1' : val nh ≤ 2) (h2 : |val nl| ≤ 1 / 2 ^ 48)
    (h3 : 1 ≤ val s) (h3' : val s ≤ 21 / 10) (h4 : |val sl| ≤ 1 / 2 ^ 46) :
    Fin64 (quo nh nl s sl) ∧ ∃ z : ℝ, val (quo nh nl s sl) = Model.roundAt fmt z ∧
      |z - (val nh + val nl) / (val s + val sl)| ≤ 1 / 2 ^ 80 := by
  have s0 : 0 < val s := by linarith only [h3]
  have an : |val nh| = val nh := abs_of_pos (by linarith only [h1])
  obtain ⟨fq, -, eq⟩ := op_div f1 f3 h3 (by rw [an]; linarith only [h1'])
  have hq1 : val nh / val s ≤ 2 := by
    rw [div_le_iff₀ s0]; linarith only [h1', h3]
  have hq2 : 1 / 5 ≤ val nh / val s := by
    rw [le_div_iff₀ s0]; linarith only [h1, h3']
  rw [an] at eq
  have t := t120
  obtain ⟨a1, a2⟩ := abs_le.1 eq
  have q1 : val (nh / s) ≤ 3 := by linarith only [a2, hq1, h1', t]
  have q0 : 1 / 6 ≤ val (nh / s) := by linarith only [a1, hq2, h1', t]
  have qa : |val (nh / s)| = val (nh / s) := abs_of_pos (by linarith only [q0])
  have hρ : val nh - val (nh / s) * val s = -((val (nh / s) - val nh / val s) * val s) := by
    field_simp; ring
  have hρ1 : |val nh - val (nh / s) * val s| ≤ 1 / 2 ^ 50 := by
    rw [hρ, abs_neg, abs_mul, abs_of_pos s0]
    have := mul_le_mul eq h3' s0.le (by linarith only [h1, (by positivity : (0 : ℝ) < 1 / 2 ^ 1000)])
    linarith only [this, h1', t]
  have lo : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 8 := by
    rw [show (1 : ℝ) / 8 = 2 ^ (-3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hi : (4 : ℝ) ≤ 2 ^ (500 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hi' : (8 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨r1, r2⟩ := abs_le.1 hρ1
  obtain ⟨fr, vr⟩ := resN_spec true fq f3 f1 (by rw [qa]; exact lo.trans (by linarith only [q0]))
    (by rw [qa]; exact le_trans (by linarith only [q1]) hi)
    (by rw [abs_of_pos s0]; exact lo.trans (by linarith only [h3]))
    (by rw [abs_of_pos s0]; exact le_trans (by linarith only [h3']) hi)
    (by refine le_trans (b := 8) ?_ hi'
        rw [abs_le]; constructor <;> linarith only [r1, r2, h1, h1'])
    (by linarith only [t, h1, (by norm_num : (1 : ℝ) / 2 ^ 120 ≤ 1 / 4)])
    (by rw [abs_le]; constructor <;> linarith only [r1, r2, h1])
  have er := rerr (val nh - val (nh / s) * val s)
  rw [← vr] at er
  have hw : |val (nh / s) * val sl| ≤ 3 / 2 ^ 46 := by
    rw [abs_mul, qa]
    have := mul_le_mul q1 h4 (abs_nonneg _) (by norm_num)
    linarith only [this]
  obtain ⟨fw, -, ew⟩ := op_mul fq f4 (big (hw.trans (by norm_num)))
  unfold quo
  dsimp only
  set q := nh / s
  set r := resN true q s nh
  obtain ⟨b1, b2⟩ := abs_le.1 ew
  obtain ⟨b3, b4⟩ := abs_le.1 hw
  obtain ⟨b5, b6⟩ := abs_le.1 h2
  obtain ⟨b7, b8⟩ := abs_le.1 er
  have hv : |val nl - val (q * sl)| ≤ 4 / 2 ^ 46 := by
    rw [abs_le]; constructor <;> linarith only [b1, b2, b3, b4, b5, b6, hw, t]
  obtain ⟨fv, -, ev⟩ := op_sub f2 fw (big (hv.trans (by norm_num)))
  obtain ⟨b9, b10⟩ := abs_le.1 ev
  obtain ⟨b11, b12⟩ := abs_le.1 hv
  have hu : |val r + val (nl - q * sl)| ≤ 5 / 2 ^ 46 := by
    rw [abs_le]; constructor <;> linarith only [b7, b8, b9, b10, b11, b12, hv, r1, r2, hρ1, t]
  obtain ⟨fu, -, eu⟩ := op_add fr fv (big (hu.trans (by norm_num)))
  obtain ⟨b13, b14⟩ := abs_le.1 eu
  obtain ⟨b15, b16⟩ := abs_le.1 hu
  have hu' : |val (r + (nl - q * sl))| ≤ 6 / 2 ^ 46 := by
    rw [abs_le]; constructor <;> linarith only [b13, b14, b15, b16, hu, t]
  obtain ⟨fc, hc1, ec⟩ := op_div fu f3 h3 (hu'.trans (by norm_num))
  -- the exact correction
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = val nh + val nl - val q * (val s + val sl) := ⟨_, rfl⟩
  have τ1 : |val (r + (nl - q * sl)) - τ| ≤ 1 / 2 ^ 90 := by
    rw [hτ, abs_le]
    constructor <;> linarith only [b13, b14, hu, b9, b10, hv, b7, b8, hρ1, b1, b2, hw, t]
  have τ2 : |τ| ≤ 7 / 2 ^ 46 := by
    have := abs_sub_abs_le_abs_sub τ (val (r + (nl - q * sl)))
    rw [abs_sub_comm] at this
    linarith only [this, τ1, hu']
  obtain ⟨g1, g2⟩ := abs_le.1 h4
  have hS : 0 < val s + val sl := by linarith only [g1, h3]
  have hS1 : 1 / 2 ≤ val s + val sl := by linarith only [g1, h3]
  have e1 : (val nh + val nl) / (val s + val sl) = val q + τ / (val s + val sl) := by
    rw [hτ]; field_simp; ring
  have e2 : |τ / val s - τ / (val s + val sl)| ≤ 1 / 2 ^ 85 := by
    have e : τ / val s - τ / (val s + val sl) = τ * val sl / (val s * (val s + val sl)) := by
      field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos (mul_pos s0 hS), div_le_iff₀ (mul_pos s0 hS)]
    have k1 := mul_le_mul τ2 h4 (abs_nonneg _) (by positivity)
    have k2 : 1 / 2 ≤ val s * (val s + val sl) := by
      have := mul_le_mul h3 hS1 (by norm_num) s0.le
      linarith only [this]
    linarith only [k1, k2]
  have e3 : |val (r + (nl - q * sl)) / val s - τ / val s| ≤ 1 / 2 ^ 90 := by
    rw [← sub_div, abs_div, abs_of_pos s0]
    exact (div_le_self (abs_nonneg _) h3).trans τ1
  have hz : |val q + val ((r + (nl - q * sl)) / s) - (val nh + val nl) / (val s + val sl)| ≤
      1 / 2 ^ 80 := by
    rw [e1]
    obtain ⟨k1, k2⟩ := abs_le.1 e2
    obtain ⟨k3, k4⟩ := abs_le.1 e3
    obtain ⟨k5, k6⟩ := abs_le.1 ec
    rw [abs_le]; constructor <;> linarith only [k1, k2, k3, k4, k5, k6, hu', t]
  have hsum : |val q + val ((r + (nl - q * sl)) / s)| ≤ 2 ^ 10 := by
    have k1 := abs_add_le (val q) (val ((r + (nl - q * sl)) / s))
    have k2 := abs_sub_abs_le_abs_sub (val ((r + (nl - q * sl)) / s))
      (val (r + (nl - q * sl)) / val s)
    rw [qa] at k1
    linarith only [k1, k2, ec, hc1, hu', q1, t]
  obtain ⟨f, v, -⟩ := op_add fq fc (big hsum)
  exact ⟨f, _, v, hz⟩

/-- **A rounded quotient times `2^k`**, rounded again where it is subnormal, is within one ulp. -/
theorem scale_round {σ z : ℝ} {k : ℤ} (hk : k ≤ 5) (h1 : 1 / 5 ≤ σ) (h2 : |z - σ| ≤ 1 / 2 ^ 58) :
    |Model.roundAt fmt (Model.roundAt fmt z * 2 ^ k) - σ * 2 ^ k| ≤ ulp (σ * 2 ^ k) := by
  have p := two_zpow_pos k
  have σ0 : 0 < σ := by linarith only [h1]
  have hu := ulp_ge σ
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos σ0] at hu
  have hR := faithful (h2.trans (by linarith only [hu, h1]))
  have hz : 19 / 100 ≤ z := by
    have := (abs_le.1 h2).1; linarith only [this, h1]
  have hR0 : 1 / 8 ≤ Model.roundAt fmt z := by
    have g : OnGrid (1 / 8) := by have := onGrid_pow 3 (by norm_num); norm_num at this; exact this
    exact rn_ge g (by linarith only [hz])
  have gR := onGrid_roundAt z
  set R := Model.roundAt fmt z
  have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 8 := by
    rw [show (1 : ℝ) / 8 = 2 ^ (-3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hs0 : 0 < σ * 2 ^ k := mul_pos σ0 p
  have hRk : |R * 2 ^ k - σ * 2 ^ k| ≤ ulp σ * 2 ^ k := by
    rw [← sub_mul, abs_mul, abs_of_pos p]; exact mul_le_mul_of_nonneg_right hR p.le
  -- the least ulp
  have umin : (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp (σ * 2 ^ k) := by
    obtain ⟨c, hc, hu', -, -⟩ := ulp_spec (σ * 2 ^ k)
    rw [hu']; exact zpow_le_zpow_right₀ (by norm_num) hc
  have e74 : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
    rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  -- below the normal range the first error is at most half the least ulp
  have small : σ * 2 ^ k < 2 ^ (-1022 : ℤ) → |R * 2 ^ k - σ * 2 ^ k| ≤ 2 ^ (-1075 : ℤ) := by
    intro h
    have h3 : |σ| < 2 ^ (-1022 - k) := by
      rw [abs_of_pos σ0, zpow_sub₀ (by norm_num), lt_div_iff₀ p]; exact h
    have hk1 : k ≤ -1 := by
      by_contra hc
      have h4 : (1 : ℝ) ≤ 2 ^ k := one_le_zpow₀ (by norm_num) (by omega)
      have h5 := mul_le_mul_of_nonneg_left h4 σ0.le
      linarith only [h.trans_le n1, h1, h5]
    have := ulp_le_of_lt σ0.ne' (by omega) h3
    refine hRk.trans ((mul_le_mul_of_nonneg_right this p.le).trans (le_of_eq ?_))
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  by_cases hN : (2 : ℝ) ^ (-1022 : ℤ) ≤ R * 2 ^ k
  · have e : Model.roundAt fmt (R * 2 ^ k) = R * 2 ^ k := by
      rw [roundAt_mul_two_zpow k (by rw [abs_of_pos (by linarith only [hR0])]; exact n1.trans hR0)
        (by rw [abs_of_pos (mul_pos (by linarith only [hR0]) p)]; exact hN), roundAt_of_onGrid gR]
    rw [e]
    by_cases hS : (2 : ℝ) ^ (-1022 : ℤ) ≤ σ * 2 ^ k
    · rw [ulp_mul_two_zpow k (by rw [abs_of_pos σ0]; exact n1.trans (by linarith only [h1]))
        (by rw [abs_of_pos hs0]; exact hS)]
      exact hRk
    · have := small (not_le.1 hS)
      have p75 := two_zpow_pos (-1075)
      linarith only [this, umin, e74, p75]
  · refine faithful ?_
    by_cases hS : (2 : ℝ) ^ (-1022 : ℤ) ≤ σ * 2 ^ k
    · -- `R` fell just below the power of two `P`, so `z` is near it
      obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ (-1022 - k) := ⟨_, rfl⟩
      have hPk : P * 2 ^ k = 2 ^ (-1022 : ℤ) := by
        rw [hP, ← zpow_add₀ (by norm_num)]; congr 1; ring
      have gP : OnGrid P := by
        have := onGrid_of_int 1 (-1022 - k) (by norm_num) (by omega)
        rwa [Int.cast_one, one_mul, ← hP] at this
      have hRP : R < P := by
        by_contra hc
        exact hN (hPk ▸ mul_le_mul_of_nonneg_right (not_lt.1 hc) p.le)
      have hσP : P ≤ σ := by
        by_contra hc
        have := mul_lt_mul_of_pos_right (not_le.1 hc) p
        rw [hPk] at this; exact absurd hS (not_le.2 this)
      have hzP : z < P := by
        by_contra hc
        exact absurd (rn_ge gP (not_lt.1 hc)) (not_le.2 hRP)
      have hn := round_nearest gP z
      rw [abs_of_pos (by linarith only [hzP] : 0 < P - z)] at hn
      have h3 : |R - σ| ≤ 2 / 2 ^ 58 := by
        have := abs_sub_le R z σ
        have h4 := (abs_le.1 h2).1
        linarith only [this, hn, h2, h4, hσP]
      rw [← sub_mul, abs_mul, abs_of_pos p]
      have h5 : (2 : ℝ) ^ k ≤ 8 * 2 ^ (-1022 : ℤ) := by
        rw [← hPk]
        have := mul_le_mul_of_nonneg_right (hR0.trans hRP.le) p.le
        linarith only [this]
      have e22 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 53 * 2 ^ (-1075 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      have h6 := mul_le_mul h3 h5 p.le (by positivity)
      have p75 := two_zpow_pos (-1075)
      rw [e22] at h6
      generalize (2 : ℝ) ^ (-1075 : ℤ) = η' at *
      linarith only [h6, umin, e74, p75]
    · have := small (not_le.1 hS)
      linarith only [this, umin, e74]

end Mathri.Softmax2.F64
