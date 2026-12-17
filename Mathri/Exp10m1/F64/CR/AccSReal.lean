/-
The error of the accurate path of the correctly rounded binary64 `exp10m1` on `|x| < 1/32`
(`Mathri.Exp10m1.asW`), on the word `w` of `x·2^512`: with `Zr = M·log 10·2^(E - 1459)`
(`= 2^128·|x|·log 10`) at most `0.0725·2^128`, `T` lies in `[2^128, 2^130)` and
`N·2^(E + 514 + b - 2176)` lies within `2^-124·y` below `y = |e^(±Zr/2^128) - 1|` (`asN_spec`).

`Z` is within one unit and `2^-127` below `Zr` (`asZ_mem`); `U` within one unit below `Z²/2^128`;
Horner's schemes within four units below `2^128·he9(u)` and `2^128·ho9(u)` (`hor_bound`), so
`F` lies within five units below `2^128·(1 + s·he9(s) ± z·ho9(s))`, `s = z²`, and at least one
unit below it for `x < 0`, where the series lies above `|10^x - 1|` (`asF_pos`, `asF_neg`).
-/
module

public import Mathri.Exp10m1.F64.CR.AccS
public import Mathri.Exp10m1.F64.CR.AccSSer
import Mathri.Exp10.F64.CR.AccRed
import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Exp10m1

open Finset Mathri.Exp2
open Mathri.Atan (arcE arcM)

set_option exponentiation.threshold 2000

/-- `2^128·|x|·log 10`, from the word `w` of `x·2^512`. -/
noncomputable def zr (w : ℕ) : ℝ := (arcM w : ℝ) * Real.log 10 * 2 ^ ((arcE w : ℤ) - 1459)

theorem ndiv_mem (m n : ℕ) (hn : 0 < n) : ((m / n : ℕ) : ℝ) ≤ (m : ℝ) / n ∧ (m : ℝ) / n - 1 ≤ ((m / n : ℕ) : ℝ) := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have h1 : (m : ℝ) = n * (m / n : ℕ) + (m % n : ℕ) := by exact_mod_cast (Nat.div_add_mod m n).symm
  have h2 : ((m % n : ℕ) : ℝ) < n := by exact_mod_cast Nat.mod_lt m hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sub_le_iff_le_add, div_le_iff₀ hn', h1]
  nlinarith only [h2]

theorem asLN_mem : (asLN : ℝ) ≤ Real.log 10 * 2 ^ 126 ∧ Real.log 10 * 2 ^ 126 ≤ (asLN : ℝ) + 1 := by
  obtain ⟨l1, l2⟩ := Mathri.Exp10.ln10_mem256
  have e1 : (asLN : ℝ) * 2 ^ 130 ≤ Mathri.Exp10.ln10N256 := by
    unfold asLN Mathri.Exp10.ln10N256; norm_num
  have e2 : (Mathri.Exp10.ln10N256 : ℝ) + 16 ≤ ((asLN : ℝ) + 1) * 2 ^ 130 := by
    unfold asLN Mathri.Exp10.ln10N256; norm_num
  rw [div_le_iff₀ (by positivity)] at l1
  rw [le_div_iff₀ (by positivity)] at l2
  constructor <;> nlinarith only [l1, l2, e1, e2]

theorem ln10_mem' : 2.302 < Real.log 10 ∧ Real.log 10 < 2.303 := by
  obtain ⟨a, b⟩ := Mathri.Exp10.ln10_mem
  have h1 : (2.302 : ℝ) < (Mathri.Exp10.ln10Lo : ℝ) := by unfold Mathri.Exp10.ln10Lo; push_cast; norm_num
  have h2 : (Mathri.Exp10.ln10Hi : ℝ) < 2.303 := by unfold Mathri.Exp10.ln10Hi; push_cast; norm_num
  constructor <;> linarith

private theorem zp (a b : ℤ) : (2 : ℝ) ^ a = 2 ^ b * 2 ^ (a - b) := by
  rw [← zpow_add₀ two_ne_zero]; congr 1; ring

/-- **`Z`**: within one unit and `2^-127` below `Zr`. -/
theorem asZ_mem {w : ℕ} (hE2 : arcE w ≤ 1529) :
    (asZ w : ℝ) ≤ zr w ∧ zr w - 1 - zr w / 2 ^ 127 ≤ asZ w := by
  obtain ⟨n1, n2⟩ := asLN_mem
  obtain ⟨g1, g2⟩ := ln10_mem'
  have hM0 : (0 : ℝ) ≤ arcM w := Nat.cast_nonneg _
  have hM1 : (arcM w : ℝ) < 2 ^ 53 := by exact_mod_cast Mathri.Atan.arcM_lt w
  set Q : ℝ := (arcM w : ℝ) * asLN * 2 ^ ((arcE w : ℤ) - 1585) with hQd
  have hp : (0 : ℝ) < 2 ^ ((arcE w : ℤ) - 1585) := by positivity
  have hzr : zr w = (arcM w : ℝ) * (Real.log 10 * 2 ^ 126) * 2 ^ ((arcE w : ℤ) - 1585) := by
    unfold zr; rw [zp ((arcE w : ℤ) - 1459) 126]; push_cast; ring_nf
  have hQ1 : Q ≤ zr w := by
    rw [hzr, hQd]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n1 hM0) hp.le
  have hQ2 : zr w - zr w / 2 ^ 127 ≤ Q := by
    have h1 : zr w - Q ≤ (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1585) := by
      rw [hzr, hQd]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [n2] :
        Real.log 10 * 2 ^ 126 - asLN ≤ 1) hM0) hp.le
      nlinarith only [this]
    have h2 : (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1585) ≤ zr w / 2 ^ 127 := by
      rw [hzr, le_div_iff₀ (by positivity)]
      have : (2 : ℝ) ^ 127 ≤ Real.log 10 * 2 ^ 126 := by nlinarith only [g1]
      have h0 : 0 ≤ (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1585) := by positivity
      nlinarith only [this, h0]
    linarith only [h1, h2]
  by_cases hE : 1393 ≤ arcE w
  · obtain ⟨d1, d2⟩ := ndiv_mem (arcM w * asLN * 2 ^ (arcE w - 1393)) (2 ^ 192) (by positivity)
    have e : ((arcM w * asLN * 2 ^ (arcE w - 1393) : ℕ) : ℝ) / ((2 ^ 192 : ℕ) : ℝ) = Q := by
      rw [hQd, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      rw [zp ((arcE w : ℤ) - 1585) ((arcE w : ℤ) - 1393), ← zpow_natCast (2 : ℝ) (arcE w - 1393)]
      rw [show (((arcE w - 1393 : ℕ) : ℤ)) = (arcE w : ℤ) - 1393 by omega]
      rw [show (arcE w : ℤ) - 1585 - ((arcE w : ℤ) - 1393) = -192 by ring]
      field_simp
    rw [e] at d1 d2
    unfold asZ
    constructor <;> linarith only [d1, d2, hQ1, hQ2]
  · have hz0 : asZ w = 0 := by
      unfold asZ
      rw [show arcE w - 1393 = 0 by omega, pow_zero, mul_one]
      exact Nat.div_eq_of_lt ((asP_lt w).trans (by norm_num))
    rw [hz0]
    have hs : (2 : ℝ) ^ ((arcE w : ℤ) - 1459) ≤ 2 ^ (-67 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hzr1 : zr w ≤ 1 := by
      unfold zr
      have h1 : (arcM w : ℝ) * Real.log 10 ≤ 2 ^ 53 * 2.303 := by nlinarith only [hM1, g2, hM0, g1]
      have h2 : (0 : ℝ) ≤ 2 ^ ((arcE w : ℤ) - 1459) := by positivity
      calc (arcM w : ℝ) * Real.log 10 * 2 ^ ((arcE w : ℤ) - 1459) ≤ 2 ^ 53 * 2.303 * 2 ^ (-67 : ℤ) :=
            mul_le_mul h1 hs h2 (by positivity)
        _ ≤ 1 := by norm_num
    have hzr0 : 0 ≤ zr w := by unfold zr; have := g1; positivity
    push_cast
    constructor <;> nlinarith only [hzr1, hzr0]

/-- The coefficients of `He` are at most a unit below `2^128/(2i+3)!`. -/
theorem asCe_coef : ∀ i < asCe.length, (asCe.getD i 0 : ℝ) ≤ (2 : ℝ) ^ 128 / ((2 * (0 + i) + 3).factorial : ℝ) ∧
    (2 : ℝ) ^ 128 / ((2 * (0 + i) + 3).factorial : ℝ) ≤ (asCe.getD i 0 : ℝ) + 2 := by
  intro i hi
  simp only [asCe, List.length_cons, List.length_nil] at hi
  interval_cases i <;> simp only [asCe, List.getD_cons_zero, List.getD_cons_succ, zero_add] <;>
    norm_num [Nat.factorial]

theorem asCo_coef : ∀ i < asCo.length, (asCo.getD i 0 : ℝ) ≤ (2 : ℝ) ^ 128 / ((2 * (0 + i) + 2).factorial : ℝ) ∧
    (2 : ℝ) ^ 128 / ((2 * (0 + i) + 2).factorial : ℝ) ≤ (asCo.getD i 0 : ℝ) + 2 := by
  intro i hi
  simp only [asCo, List.length_cons, List.length_nil] at hi
  interval_cases i <;> simp only [asCo, List.getD_cons_zero, List.getD_cons_succ, zero_add] <;>
    norm_num [Nat.factorial]

/-- Horner's schemes against `he9` and `ho9`. -/
theorem asHor_mem {U : ℕ} (hU : U < 2 ^ 122) :
    ((a64Hor U asCe : ℕ) : ℝ) / 2 ^ 128 ≤ he9 ((U : ℝ) / 2 ^ 128) ∧
      he9 ((U : ℝ) / 2 ^ 128) - 4 / 2 ^ 128 ≤ ((a64Hor U asCe : ℕ) : ℝ) / 2 ^ 128 ∧
      ((a64Hor U asCo : ℕ) : ℝ) / 2 ^ 128 ≤ ho9 ((U : ℝ) / 2 ^ 128) ∧
      ho9 ((U : ℝ) / 2 ^ 128) - 4 / 2 ^ 128 ≤ ((a64Hor U asCo : ℕ) : ℝ) / 2 ^ 128 := by
  have hU' : (U : ℝ) / 2 ^ 128 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : (U : ℝ) ≤ 2 ^ 122 := by exact_mod_cast hU.le
    linarith only [this]
  obtain ⟨e1, e2⟩ := hor_bound hU' (fun j => (2 : ℝ) ^ 128 / ((2 * j + 3).factorial : ℝ)) asCe 0 asCe_coef
  obtain ⟨o1, o2⟩ := hor_bound hU' (fun j => (2 : ℝ) ^ 128 / ((2 * j + 2).factorial : ℝ)) asCo 0 asCo_coef
  have le : ∑ i ∈ range asCe.length, (fun j => (2 : ℝ) ^ 128 / ((2 * j + 3).factorial : ℝ)) (0 + i) *
      ((U : ℝ) / 2 ^ 128) ^ i = 2 ^ 128 * he9 ((U : ℝ) / 2 ^ 128) := by
    unfold he9; rw [mul_sum]; exact sum_congr rfl fun i _ => by simp only [zero_add]; ring
  have lo : ∑ i ∈ range asCo.length, (fun j => (2 : ℝ) ^ 128 / ((2 * j + 2).factorial : ℝ)) (0 + i) *
      ((U : ℝ) / 2 ^ 128) ^ i = 2 ^ 128 * ho9 ((U : ℝ) / 2 ^ 128) := by
    unfold ho9; rw [mul_sum]; exact sum_congr rfl fun i _ => by simp only [zero_add]; ring
  rw [le] at e1 e2
  rw [lo] at o1 o2
  have h : (0 : ℝ) < 2 ^ 128 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ h]; linarith only [e1]
  · rw [le_div_iff₀ h]; linarith only [e2]
  · rw [div_le_iff₀ h]; linarith only [o1]
  · rw [le_div_iff₀ h]; linarith only [o2]

end Mathri.Exp10m1
