/-
Halving and doubling in binary64, and `H = erfcx(C·a)/2` (`Mathri.Special.LogNdtr.halfM`) within
`6.75·2^-52` of `erfcx(a/√2)/2`, on any `erfcx` within `2^-50` (`Mathri.Special.Erfcx.RelX`): 4 units of `2^-52`
from `erfcx` and 2.7 from its argument.
-/
module

public import Mathri.Special.LogNdtr.F64.Fn
public import Mathri.Special.Erfcx.F64.Nonneg
import Mathri.Special.LogNdtr.F64.Real
import Mathri.Special.LogNdtr.F32.P0.Const
import Mathri.Special.Erfcx.F64.Asym
import Mathri.Special.Erfcx.F64.Rel
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.Special.LogNdtr

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- Halving is exact above the subnormal numbers. -/
theorem half_exact {a : Binary64} (fa : Fin64 a) (h : 1 / 2 ^ 1000 ≤ |val a|) :
    Fin64 (mul64M .nearest a (f64w wHalf)) ∧ val (mul64M .nearest a (f64w wHalf)) = val a / 2 := by
  obtain ⟨hf, hv⟩ := cHalf
  obtain ⟨m, e, he, hm, hee⟩ := onGrid_val fa
  have he2 : -1073 ≤ e := by
    by_contra hn
    have e1 : e = -1074 := by omega
    rw [he, e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-1074 : ℤ))] at h
    have hm' : |(m : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hm.le
    have h2 := mul_le_mul_of_nonneg_right hm' (by positivity : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ))
    have h3 : (2 : ℝ) ^ 53 * 2 ^ (-1074 : ℤ) < 1 / 2 ^ 1000 := by
      rw [zpow_neg, show (2 : ℝ) ^ (1074 : ℤ) = 2 ^ 1074 by norm_cast]; norm_num
    exact absurd ((h.trans h2).trans_lt h3) (lt_irrefl _)
  have hmax := abs_val_le_max fa
  have hg : OnGrid (val a * val (f64w wHalf)) := by
    have e2 : val a * val (f64w wHalf) = (m : ℝ) * 2 ^ (e - 1) := by
      rw [hv, he, zpow_sub₀ (by norm_num), zpow_one]; ring
    rw [e2]; exact onGrid_of_int m (e - 1) hm (by omega)
  obtain ⟨f, v⟩ := mulM_exact .nearest fa hf (by
    rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [posMax_eq, show (2 : ℝ) ^ (971 : ℤ) = 2 ^ 971 by norm_cast] at hmax
    rw [h1023]
    have : (9007199254740991 * 2 ^ 971 : ℝ) * (1 / 2) ≤ 2 ^ 1023 := by norm_num
    linarith only [hmax, this]) hg
  exact ⟨f, by rw [v, hv]; ring⟩

/-- Doubling is exact. -/
theorem double_exact {a : Binary64} (fa : Fin64 a) (h : |val a| ≤ 2 ^ 1000) :
    Fin64 (add64M .nearest a a) ∧ val (add64M .nearest a a) = 2 * val a := by
  obtain ⟨m, e, he, hm, hee⟩ := onGrid_val fa
  have e2 : val a + val a = (m : ℝ) * 2 ^ (e + 1) := by
    rw [he, zpow_add₀ (by norm_num), zpow_one]; ring
  obtain ⟨f, v⟩ := addM_spec .nearest fa fa (by
    rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), h1023]
    have : (2 : ℝ) * 2 ^ 1000 ≤ 2 ^ 1023 := by norm_num
    linarith only [h, this])
  refine ⟨f, ?_⟩
  rw [v, roundAtM_of_onGrid .nearest (e2 ▸ onGrid_of_int m (e + 1) hm (by omega)), two_mul]

theorem sqrt2_bounds : 0 < √2 ∧ 1 / 2 ≤ 1 / √2 ∧ 1 / √2 ≤ 1 := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine ⟨h2, one_div_le_one_div_of_le h2 h3, ?_⟩
  rw [div_le_one h2, Real.one_le_sqrt]; norm_num

/-- **`H`.** -/
theorem halfM_spec {X : Binary64 → Binary64} (hX : Erfcx.RelX X) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ^ 60 ≤ val a) (h1 : val a ≤ 2 ^ 513) :
    Fin64 (halfM X a) ∧
      |val (halfM X a) - erfcx (val a / √2) / 2| ≤ 27 / 4 / 2 ^ 52 * (erfcx (val a / √2) / 2) ∧
      1 / 2 ^ 517 ≤ erfcx (val a / √2) / 2 ∧ erfcx (val a / √2) / 2 ≤ 1 / 2 := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  obtain ⟨s0, s1, s2⟩ := sqrt2_bounds
  obtain ⟨cf, ce⟩ := cC
  have hTd : val a / √2 = val a * (1 / √2) := by ring
  set T := val a / √2 with hT
  have hTlo : 1 / 2 ^ 61 ≤ T := by
    rw [hTd]; have := mul_le_mul h0 s1 (by norm_num) ha0.le
    exact le_trans (by norm_num) this
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hTlo
  have hT1 : T ≤ 2 ^ 513 := by
    rw [hTd]; have := mul_le_mul h1 s2 (by positivity) (by positivity)
    linarith only [this]
  have hc2 : |val (f64w wC)| ≤ 2 := by
    obtain ⟨c1, c2⟩ := abs_le.1 ce
    norm_num at c1 c2
    norm_num at s1 s2
    rw [abs_le]; constructor <;> linarith only [c1, c2, s1, s2]
  obtain ⟨tf, te⟩ := Erfcx.mulN fa cf (by
    rw [abs_mul, abs_of_pos ha0]
    refine le_trans (mul_le_mul h1 hc2 (abs_nonneg _) (by positivity)) (le_trans ?_ big_le_posMax)
    rw [h1023]; norm_num)
  have hr := Erfcx.mul_rel ha0 (by positivity : 0 < 1 / √2) le_rfl (by positivity) (by positivity)
    (by norm_num) (show |val a - val a| ≤ 0 * val a by simp) ce te
    (by rw [← hTd]; exact le_trans (by norm_num) hTlo)
  rw [← hTd] at hr
  unfold halfM
  set t := mul64M .nearest a (f64w wC)
  set ε : ℝ := 0 + 1 / 2 ^ 53 + 1 / 2 ^ 53 + 1 / 2 ^ 70 with hε
  have hε1 : ε ≤ 1 / 2 ^ 40 := by rw [hε]; norm_num
  have hr2 : |val t - T| ≤ 1 / 2 ^ 40 * T := hr.trans (mul_le_mul_of_nonneg_right hε1 hT0.le)
  obtain ⟨r1, r2⟩ := abs_le.1 hr2
  have ht0 : 0 ≤ val t := by norm_num at r1; linarith only [r1, hT0]
  have ht1 : val t ≤ 2 ^ 600 := by
    have : (2 : ℝ) ^ 513 * 2 ≤ 2 ^ 600 := by norm_num
    norm_num at r2 hT1 this ⊢; linarith only [r2, hT1, this, hT0]
  obtain ⟨Xf, Xe⟩ := hX t tf ht0 ht1
  have harg := erfcx_arg hT0 (by rw [hε]; positivity) hε1 hr
  have hE0 := erfcx_pos T
  set G := erfcx T
  have hXG : |val (X t) - G| ≤ 27 / 4 / 2 ^ 52 * G := by
    have k1 := abs_sub_le (val (X t)) (erfcx (val t)) G
    have k2 := (abs_le.1 harg).2
    rw [hε] at harg k2
    norm_num at Xe harg k2 ⊢
    linarith only [k1, k2, Xe, harg, hE0]
  have hG1 : 1 / 2 ^ 516 ≤ G := by
    rcases le_total T 1 with h | h
    · refine le_trans (by norm_num) (erfcx_one_ge.trans
        (erfcx_antitone (Set.mem_Ici.2 hT0.le) (Set.mem_Ici.2 zero_le_one) h))
    · refine le_trans ?_ (Erfcx.erfcx_ge_inv8 h)
      calc (1 : ℝ) / 2 ^ 516 = 1 / 8 / 2 ^ 513 := by norm_num
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hT0 hT1
  have hXlo : 1 / 2 ^ 1000 ≤ |val (X t)| := by
    have := (abs_le.1 hXG).1
    refine le_trans ?_ (le_abs_self _)
    have h3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 * (1 / 2 ^ 516) := by norm_num
    norm_num at this hG1 h3 ⊢
    linarith only [this, hG1, h3, hE0]
  obtain ⟨hf, hv⟩ := half_exact Xf hXlo
  refine ⟨hf, ?_, ?_, ?_⟩
  · rw [hv, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hXG]
  · have : (1 : ℝ) / 2 ^ 517 = 1 / 2 ^ 516 / 2 := by norm_num
    rw [this]; linarith only [hG1]
  · linarith only [erfcx_le_one hT0.le]

end Mathri.Special.LogNdtr
