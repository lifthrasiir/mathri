/-
The margin of the binary32 `tan` TMD axiom against the lanes' margin `tfK`: for `x` in the binade
`E` and `|tan x|` in the output binade `Eo`, `tanfB x ≤ |tan x|·tfK E Eo/2^60` (`tanfB_le`).
-/
module

public import Mathri.Tan.F32.CR.TMDRound
public import Mathri.F32.SinCover
public import Mathri.Tan.F32.CR.TMD

@[expose] public section

open Real

namespace Mathri.F32

open Mathri.LaneGeo

/-- `1/|cos x| ≤ 1 + |tan x|`. -/
private theorem inv_abs_cos_le {x : ℝ} (h : cos x ≠ 0) : 1 / |cos x| ≤ 1 + |tan x| := by
  have hc : 0 < |cos x| := abs_pos.2 h
  have e := inv_one_add_tan_sq h
  have e' : cos x ^ 2 * (1 + tan x ^ 2) = 1 := by
    rw [← e]; field_simp
  rw [div_le_iff₀ hc]
  have hT := abs_nonneg (tan x)
  have hX : 0 ≤ |cos x| * (1 + |tan x|) := by positivity
  have hsq : 1 ≤ (|cos x| * (1 + |tan x|)) ^ 2 := by
    rw [mul_pow, sq_abs]
    have : 1 + tan x ^ 2 ≤ (1 + |tan x|) ^ 2 := by nlinarith only [sq_abs (tan x), hT]
    calc (1 : ℝ) = cos x ^ 2 * (1 + tan x ^ 2) := e'.symm
      _ ≤ cos x ^ 2 * (1 + |tan x|) ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
  have h1 : 1 ≤ |cos x| * (1 + |tan x|) := by nlinarith only [hsq, hX]
  linarith only [h1, mul_comm (|cos x|) (1 + |tan x|)]

/-- `h(x) ≤ 2^lh` over the binade `E`. -/
private theorem tanfH_le {E J : ℕ} (hJ : J < 2 ^ 23) :
    Mathri.TMD.tanfH (xOf E J) ≤ (2 : ℝ) ^ (if E ≤ 146 then (E : ℤ) - 206 else -90) := by
  unfold Mathri.TMD.tanfH
  have h1 := le_xOf E J
  have h2 := xOf_lt E J hJ
  split_ifs with hx hE hE
  · rw [div_le_iff₀ (by positivity), ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    exact h2.le.trans (le_of_eq (by congr 1; push_cast; ring))
  · exfalso
    have : (2 : ℝ) ^ (20 : ℤ) ≤ 2 ^ ((E : ℤ) - 127) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ (20 : ℤ) = 2 ^ 20 := by norm_num
    linarith only [h1, hx, this, ‹(2 : ℝ) ^ (20 : ℤ) ≤ 2 ^ ((E : ℤ) - 127)›]
  · exfalso
    have : (2 : ℝ) ^ ((E : ℤ) - 126) ≤ 2 ^ (20 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ (20 : ℤ) = 2 ^ 20 := by norm_num
    linarith only [h2, hx, this, ‹(2 : ℝ) ^ ((E : ℤ) - 126) ≤ 2 ^ (20 : ℤ)›]
  · rw [show (-90 : ℤ) = -((90 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]

/-- `(1 + T)^2 ≤ T·2^(m+2)` for `T` in `[2^e, 2^(e+3))`, `m = max(-e, e+3)`. -/
private theorem sq_one_add_le {T : ℝ} {e : ℤ} (h1 : (2 : ℝ) ^ e ≤ T) (h2 : T < 2 ^ (e + 3)) :
    (1 + T) ^ 2 ≤ T * 2 ^ (max (-e) (e + 3) + 2) := by
  have hT : 0 < T := lt_of_lt_of_le (zpow_pos (by norm_num) e) h1
  have hm : (4 : ℝ) = 2 ^ (2 : ℤ) := by norm_num
  rw [zpow_add₀ (by norm_num), ← hm]
  rcases le_or_gt 1 T with h | h
  · -- `(1+T)² ≤ 4T² < 4T·2^(e+3)`
    have a : (1 + T) ^ 2 ≤ 4 * T ^ 2 := by nlinarith only [h]
    have b : T ≤ 2 ^ max (-e) (e + 3) := h2.le.trans (zpow_le_zpow_right₀ (by norm_num) (le_max_right _ _))
    nlinarith only [a, b, hT]
  · -- `(1+T)² ≤ 4 ≤ 4T·2^(-e)`
    have a : (1 + T) ^ 2 ≤ 4 := by nlinarith only [h, hT]
    have b : 1 ≤ T * 2 ^ max (-e) (e + 3) := by
      have c : (2 : ℝ) ^ (-e) ≤ 2 ^ max (-e) (e + 3) := zpow_le_zpow_right₀ (by norm_num) (le_max_left _ _)
      have d : T * 2 ^ (-e) ≥ 1 := by
        rw [zpow_neg, ge_iff_le, le_mul_inv_iff₀ (zpow_pos (by norm_num) e), one_mul]; exact h1
      nlinarith only [c, d, hT]
    nlinarith only [a, b]

/-- **The margin of the axiom** against `tfK`. -/
theorem tanfB_le {E Eo J : ℕ} (hJ : J < 2 ^ 23)
    (hV1 : (2 : ℝ) ^ ((Eo : ℤ) - 151) ≤ |tan (xOf E J)|)
    (hV2 : |tan (xOf E J)| < 2 ^ ((Eo : ℤ) - 148)) :
    Mathri.TMD.tanfB (xOf E J) ≤ |tan (xOf E J)| * (tfK E Eo / 2 ^ 60) := by
  set x := xOf E J
  set T := |tan x|
  have hT : 0 < T := lt_of_lt_of_le (zpow_pos (by norm_num) _) hV1
  have hcos : cos x ≠ 0 := by
    intro hc
    have : tan x = 0 := by rw [tan_eq_sin_div_cos, hc, div_zero]
    simp only [T, this, abs_zero] at hT; exact lt_irrefl 0 hT
  set lh : ℤ := if E ≤ 146 then (E : ℤ) - 206 else -90
  set m : ℤ := max (-((Eo : ℤ) - 151)) ((Eo : ℤ) - 151 + 3)
  have hh := tanfH_le (E := E) hJ
  have hh0 : 0 ≤ Mathri.TMD.tanfH x := by
    unfold Mathri.TMD.tanfH; split_ifs
    · exact div_nonneg (le_trans (by positivity) (le_xOf E J)) (by positivity)
    · positivity
  have hsq := sq_one_add_le (e := (Eo : ℤ) - 151) hV1 (by rw [show (Eo : ℤ) - 151 + 3 = Eo - 148 by ring]; exact hV2)
  -- the second term: `2h(1+T)/|cos| ≤ 2h(1+T)² ≤ T·2^(lh+m+3)`
  have t2 : 2 * (Mathri.TMD.tanfH x * (1 + T) / |cos x|) ≤ T * 2 ^ (lh + m + 3) := by
    have a : (1 + T) / |cos x| ≤ (1 + T) ^ 2 := by
      rw [div_eq_mul_one_div, sq]
      exact mul_le_mul_of_nonneg_left (inv_abs_cos_le hcos) (by positivity)
    have e : (2 : ℝ) ^ (lh + m + 3) = 2 * 2 ^ lh * 2 ^ (m + 2) := by
      rw [show lh + m + 3 = 1 + lh + (m + 2) by ring, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num),
        zpow_one]
    rw [e, mul_div_assoc]
    calc 2 * (Mathri.TMD.tanfH x * ((1 + T) / |cos x|)) ≤ 2 * (2 ^ lh * (T * 2 ^ (m + 2))) := by
          gcongr
          exact a.trans hsq
      _ = T * (2 * 2 ^ lh * 2 ^ (m + 2)) := by ring
  -- `2^(lh+m+3) ≤ (tfK - 4096)/2^60`
  have hK : (2 : ℝ) ^ (lh + m + 3) ≤ ((tfK E Eo : ℕ) - 4096 : ℝ) / 2 ^ 60 := by
    have ek : (tfK E Eo : ℝ) - 4096 =
        if 63 + lh + max (151 - (Eo : ℤ)) ((Eo : ℤ) - 148) < 0 then 1
        else (2 : ℝ) ^ (63 + lh + max (151 - (Eo : ℤ)) ((Eo : ℤ) - 148)).toNat := by
      unfold tfK
      simp only [lh]
      split_ifs <;> push_cast <;> ring
    have em : m = max (151 - (Eo : ℤ)) ((Eo : ℤ) - 148) := by simp only [m]; congr 1 <;> ring
    rw [ek, ← em]
    have e60 : (2 : ℝ) ^ (lh + m + 3) = 2 ^ (63 + lh + m) / 2 ^ 60 := by
      rw [eq_div_iff (by positivity), ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    rw [e60]
    split_ifs with hn
    · gcongr
      exact (zpow_le_zpow_right₀ (by norm_num) hn.le).trans (by norm_num)
    · have : (2 : ℝ) ^ ((63 + lh + m).toNat) = 2 ^ (63 + lh + m) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      rw [this]
  show 1 / 2 ^ 48 * T + 2 * (Mathri.TMD.tanfH x * (1 + T) / |cos x|) ≤ T * (tfK E Eo / 2 ^ 60)
  have e1 : (tfK E Eo : ℝ) / 2 ^ 60 = 1 / 2 ^ 48 + ((tfK E Eo : ℝ) - 4096) / 2 ^ 60 := by ring
  rw [e1]
  have hd := mul_add T (1 / 2 ^ 48) (((tfK E Eo : ℝ) - 4096) / 2 ^ 60)
  have := mul_le_mul_of_nonneg_left hK hT.le
  linarith only [t2, this, hd]

end Mathri.F32
