/-
The tiny exponents of the binary64 `powm1` of the directed modes (`tinyM_close`): `y·log a` as a double-double, with `y` scaled by 2^600,
faithful, and scaled back where the result is normal (`unscale`).
-/
module

public import Mathri.Special.Powm1.F64.AnyFn
public import Mathri.Pow.F64.AnyMode.Exp
import Mathri.Special.Powm1.F64.AnyPaths
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Powm1.F64.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.AnyMode
open Mathri.Log (wLnH wLnL)
open Mathri.Expm1 (wMOne)

set_option exponentiation.threshold 2000

/-- A faithful value scaled back by `2^-600`, where the result is normal. -/
theorem unscale (m : Mode) {z : Binary64} {v : ℝ} (fz : Fin64 z) (ez : |val z - v * 2 ^ (600 : ℤ)| ≤ ulp (v * 2 ^ (600 : ℤ)))
    (v0 : (2 : ℝ) ^ (-1022 : ℤ) * (1 + 1 / 2 ^ 42) ≤ |v|) (v1 : |v| ≤ 1) :
    Fin64 (ExecFloat.Binary.mul z (d64 wDn) m) ∧ |val (ExecFloat.Binary.mul z (d64 wDn) m) - v| ≤ ulp v := by
  obtain ⟨fD, vD⟩ : Fin64 (d64 wDn) ∧ val (d64 wDn) = 2 ^ (-600 : ℤ) := by
    obtain ⟨f, v⟩ := of_decodes (w := wDn) (q := 2 ^ (-600 : ℤ)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have P0 : (0 : ℝ) < 2 ^ (600 : ℤ) := two_zpow_pos _
  have back : ∀ w : ℝ, w * 2 ^ (600 : ℤ) * 2 ^ (-600 : ℤ) = w := fun w => by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), show (600 : ℤ) + -600 = 0 by norm_num, zpow_zero, mul_one]
  have v1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := le_trans (le_mul_of_one_le_right (two_zpow_pos _).le (by norm_num)) v0
  set V := v * 2 ^ (600 : ℤ) with hVd
  have aV : |V| = |v| * 2 ^ (600 : ℤ) := by rw [hVd, abs_mul, abs_of_pos P0]
  have Vlow : (2 : ℝ) ^ (-422 : ℤ) ≤ |V| := by
    rw [aV, show (-422 : ℤ) = -1022 + 600 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_right v1022 P0.le
  have hV0 : V ≠ 0 := by
    intro h; rw [h, abs_zero] at Vlow; exact absurd Vlow (not_le.2 (two_zpow_pos _))
  have uV : ulp V ≤ |V| * (1 / 2 ^ 50) := by
    obtain ⟨E, b1, b2⟩ := exists_binade hV0
    have hE : -1021 ≤ E + 1 := by
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (lt_of_le_of_lt Vlow b2)
      omega
    refine (ulp_le_of_lt hV0 hE b2).trans ?_
    rw [show E + 1 - 53 = E + (-52) by ring, zpow_add₀ (by norm_num)]
    refine (mul_le_mul_of_nonneg_right b1 (two_zpow_pos _).le).trans ?_
    exact mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _)
  have Z := abs_le.1 (abs_abs_sub_abs_le_abs_sub (val z) V)
  have zlo : |V| * (1 - 1 / 2 ^ 50) ≤ |val z| := by linarith only [Z.1, ez, uV]
  have zhi : |val z| ≤ |V| * 2 := by linarith only [Z.2, ez, uV, abs_nonneg V]
  have sc : ∀ w : ℝ, |w * 2 ^ (-600 : ℤ)| = |w| * 2 ^ (-600 : ℤ) := fun w => by
    rw [abs_mul, abs_of_pos (two_zpow_pos _)]
  have Vb : |V| * 2 ^ (-600 : ℤ) = |v| := by rw [← sc, hVd, back]
  have zs : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val z * 2 ^ (-600 : ℤ)| := by
    rw [sc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right zlo (two_zpow_pos (-600)).le)
    rw [show |V| * (1 - 1 / 2 ^ 50) * 2 ^ (-600 : ℤ) = |V| * 2 ^ (-600 : ℤ) * (1 - 1 / 2 ^ 50) by ring, Vb]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right v0 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 50))
    rw [mul_assoc]
    exact le_mul_of_one_le_right (two_zpow_pos _).le (by norm_num)
  have V1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |V| := le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) Vlow
  have za : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val z| := by
    refine le_trans ?_ (le_trans (mul_le_mul Vlow (show (1 : ℝ) / 2 ≤ 1 - 1 / 2 ^ 50 by norm_num) (by norm_num)
      (abs_nonneg _)) zlo)
    rw [show (2 : ℝ) ^ (-422 : ℤ) * (1 / 2) = 2 ^ (-423 : ℤ) by
      rw [show (-423 : ℤ) = -422 + -1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hr := roundAtM_mul_two_zpow m (-600) (v := val z) za zs
  rw [roundAtM_of_onGrid m (onGrid_val fz)] at hr
  have zb : |val z * 2 ^ (-600 : ℤ)| ≤ 2 ^ (1023 : ℤ) := by
    rw [sc]
    refine (mul_le_mul_of_nonneg_right zhi (two_zpow_pos (-600)).le).trans ?_
    rw [show |V| * 2 * 2 ^ (-600 : ℤ) = |V| * 2 ^ (-600 : ℤ) * 2 by ring, Vb]
    refine le_trans (by linarith only [v1] : |v| * 2 ≤ 2 ^ (1 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fo, vo⟩ := mulM_spec m fz fD (by rw [vD]; exact zb)
  rw [vD, hr] at vo
  refine ⟨fo, ?_⟩
  have su := ulp_mul_two_zpow (v := V) (-600) V1022 (by rw [sc, Vb]; exact v1022)
  rw [hVd, back, ← hVd] at su
  rw [vo, su]
  conv_lhs => rw [show v = V * 2 ^ (-600 : ℤ) by rw [hVd, back], ← sub_mul, sc]
  exact mul_le_mul_of_nonneg_right ez (two_zpow_pos _).le

/-- **A tiny exponent**: the product with the natural logarithm. -/
theorem tinyM_close {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {L r : ℝ} {y sh lo m2 : Binary64}
    (H : LogOK true L r sh lo m2) (fy : Fin64 y) (h0 : (2 : ℝ) ^ (-1021 : ℤ) ≤ |val y * val sh|)
    (h1 : |val y * val sh| ≤ 1 / 2 ^ 56) :
    Fin64 (tinyM m y sh lo) ∧ |val (tinyM m y sh lo) - ((2 : ℝ) ^ (val y * L) - 1)| ≤ ulp ((2 : ℝ) ^ (val y * L) - 1) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  obtain ⟨q1, q2⟩ := log_rel H
  have s1 := H.s1
  have s2 := H.s2
  have S0 : 0 < |val sh| := lt_of_lt_of_le (by positivity) s1
  obtain ⟨fg, fd, e1, e2, e3⟩ := ln_mul m H.fsh H.flo
    (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) s1)
    (s2.trans (le_trans (by norm_num : (1101 : ℝ) ≤ 2 ^ 11) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    (by linarith only [q1, S0])
  obtain ⟨fU, vU⟩ : Fin64 (d64 wUp) ∧ val (d64 wUp) = 2 ^ (600 : ℤ) := by
    obtain ⟨f, v⟩ := of_decodes (w := wUp) (q := 2 ^ (600 : ℤ)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have P0 : (0 : ℝ) < 2 ^ (600 : ℤ) := two_zpow_pos _
  have P1 : (2 : ℝ) ^ (600 : ℤ) = 2 ^ 600 := by norm_num
  have y62 : |val y| ≤ 2 ^ 6 := by
    have := mul_le_mul_of_nonneg_left s1 (abs_nonneg (val y))
    rw [← abs_mul] at this
    have k := this.trans h1
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at k
    have : (2 : ℝ) ^ 62 = 2 ^ 6 * 2 ^ 56 := by norm_num
    rw [this] at k
    exact le_of_mul_le_mul_right k (by positivity)
  unfold tinyM
  dsimp only
  set g := ExecFloat.Binary.mul sh (d64 wLnH) m
  set d := ExecFloat.Binary.add (ExecFloat.Binary.fma sh (d64 wLnH) (-g) m)
    (ExecFloat.Binary.fma sh (d64 wLnL) (ExecFloat.Binary.mul lo (d64 wLnH) m) m) m
  obtain ⟨fY, vY⟩ := mulM_exact m fy fU (by
      rw [vU, abs_mul, abs_of_pos P0, P1]
      refine (mul_le_mul_of_nonneg_right y62 (by positivity)).trans ?_
      rw [← pow_add]
      exact (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans big1023) (by
      obtain ⟨M, e, hv, hM, he⟩ := onGrid_val fy
      refine ⟨M, e + 600, ?_, hM, by omega⟩
      rw [vU, hv, zpow_add₀ (by norm_num), mul_assoc])
  rw [vU] at vY
  set Y := ExecFloat.Binary.mul y (d64 wUp) m
  set T := |val Y * val sh| with hT
  have eT : T = |val y * val sh| * 2 ^ (600 : ℤ) := by
    rw [hT, vY, show val y * 2 ^ (600 : ℤ) * val sh = val y * val sh * 2 ^ (600 : ℤ) by ring, abs_mul, abs_of_pos P0]
  have eT' : T = |val Y| * |val sh| := abs_mul _ _
  have Tlo : 1 / 2 ^ 421 ≤ T := by
    rw [eT, show (1 : ℝ) / 2 ^ 421 = 2 ^ (-1021 : ℤ) * 2 ^ (600 : ℤ) by
      rw [← zpow_add₀ (by norm_num)]; norm_num]
    exact mul_le_mul_of_nonneg_right h0 P0.le
  have T0 : 0 < T := lt_of_lt_of_le (by positivity) Tlo
  have Thi : T ≤ 2 ^ 600 := by
    rw [eT, P1]
    exact mul_le_of_le_one_left (by positivity) (h1.trans (by norm_num))
  have big : 4 * T ≤ 2 ^ 1000 := by
    refine (mul_le_mul_of_nonneg_left Thi (by norm_num)).trans ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have tiny : (1 : ℝ) / 2 ^ 1073 ≤ T / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right Tlo (by positivity))
    rw [div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have up : ∀ {z c : ℝ}, |z| ≤ |val sh| * c → |val Y * z| ≤ T * c := fun h => by
    rw [abs_mul, eT', mul_assoc]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have G := abs_le.1 (abs_abs_sub_abs_le_abs_sub (val g) (val sh * Real.log 2))
  have aL : |val sh * Real.log 2| = |val sh| * Real.log 2 := by
    rw [abs_mul, abs_of_pos (by linarith only [l1] : 0 < Real.log 2)]
  rw [aL] at G
  have L1 := mul_le_mul_of_nonneg_left l1.le S0.le
  have L2 := mul_le_mul_of_nonneg_left l2.le S0.le
  have gl : |val sh| * (693 / 1000) ≤ |val g| := by linarith only [G.1, e1, L1, S0]
  have gh : |val g| ≤ |val sh| * (694 / 1000) := by linarith only [G.2, e1, L2, S0]
  have Yg := up gh
  have Ygl : T * (693 / 1000) ≤ |val Y * val g| := by
    rw [abs_mul, eT', mul_assoc]; exact mul_le_mul_of_nonneg_left gl (abs_nonneg _)
  have Yd := up e2
  obtain ⟨fp, ep⟩ := mulE m fY fg (by linarith only [Yg, big, T0])
  have Y0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val Y| := by
    have : T ≤ |val Y| * 2 ^ 11 := by
      rw [eT']; exact mul_le_mul_of_nonneg_left (s2.trans (by norm_num)) (abs_nonneg _)
    have k := Tlo.trans this
    have : (1 : ℝ) / 2 ^ 421 = 1 / 2 ^ 432 * 2 ^ 11 := by
      rw [show (432 : ℕ) = 421 + 11 from rfl, pow_add]; field_simp
    rw [this] at k
    refine le_trans ?_ (le_of_mul_le_mul_right k (by positivity))
    rw [show (1 : ℝ) / 2 ^ 432 = 2 ^ (-432 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val g| := by
    refine le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-484 : ℤ) ≤ -64)) ?_) gl
    have := mul_le_mul_of_nonneg_right s1 (by norm_num : (0 : ℝ) ≤ 693 / 1000)
    exact le_trans (by norm_num) this
  obtain ⟨fe, ve⟩ := fmaX m fY fg Y0 g0 (by linarith only [Yg, big, T0])
  set p := ExecFloat.Binary.mul Y g m
  set e := ExecFloat.Binary.fma Y g (-p) m
  have be : |val e| ≤ T * (695 / 1000 / 2 ^ 52) := by
    rw [ve, abs_sub_comm]
    linarith only [ep, Yg, tiny, T0]
  have b1 : |val Y * val d + val e| ≤ T * (591 / 100000) := by
    refine (abs_add_le _ _).trans ?_
    linarith only [Yd, be, T0]
  obtain ⟨fq, eq⟩ := fmaE' m fY fd fe (by linarith only [b1, big, T0])
  set q := ExecFloat.Binary.fma Y d e m
  have b2 := abs_le_of_sub eq
  -- the value
  set X := val y * L with hX
  set τ := X * Real.log 2 with hτ
  have eV : (2 : ℝ) ^ X = Real.exp τ := by rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have Lh : |L| ≤ |val sh| * (1009 / 1000) := by
    have a := abs_add_le (val sh + val lo) (-(val sh + val lo - L))
    rw [abs_neg, show val sh + val lo + -(val sh + val lo - L) = L by ring] at a
    have b := abs_add_le (val sh) (val lo)
    linarith only [a, b, q1, q2, S0]
  have t56 : |τ| ≤ 70 / 100 / 2 ^ 56 := by
    rw [hτ, hX, abs_mul, abs_mul, abs_of_pos (by linarith only [l1] : 0 < Real.log 2)]
    have a := mul_le_mul_of_nonneg_left Lh (abs_nonneg (val y))
    have b : |val y| * (|val sh| * (1009 / 1000)) ≤ 1 / 2 ^ 56 * (1009 / 1000) := by
      rw [← mul_assoc, ← abs_mul]; exact mul_le_mul_of_nonneg_right h1 (by norm_num)
    have := mul_le_mul (a.trans b) l2.le (by linarith only [l1]) (by positivity)
    linarith only [this]
  have E := Real.abs_exp_sub_one_sub_id_le (x := τ) (t56.trans (by norm_num))
  rw [← sq_abs] at E
  have sq1 : |τ| ^ 2 ≤ |τ| * (70 / 100 / 2 ^ 56) := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_left t56 (abs_nonneg _)
  have up' : ∀ {z c : ℝ}, |z| ≤ |val sh| * c → |val y * z * 2 ^ (600 : ℤ)| ≤ T * c := fun {z c} h => by
    rw [show val y * z * 2 ^ (600 : ℤ) = val Y * z by rw [vY]; ring]; exact up h
  have aτ : |τ| * 2 ^ (600 : ℤ) ≤ T * (700 / 1000) := by
    have : |L * Real.log 2| ≤ |val sh| * (700 / 1000) := by
      rw [abs_mul, abs_of_pos (by linarith only [l1] : 0 < Real.log 2)]
      have := mul_le_mul Lh l2.le (by linarith only [l1]) (by positivity)
      linarith only [this, S0]
    have k := up' this
    rwa [show val y * (L * Real.log 2) * 2 ^ (600 : ℤ) = τ * 2 ^ (600 : ℤ) by rw [hτ, hX]; ring, abs_mul,
      abs_of_pos P0] at k
  set V := (Real.exp τ - 1) * 2 ^ (600 : ℤ) with hVd
  have e1V : |V - τ * 2 ^ (600 : ℤ)| ≤ T * (49 / 100 / 2 ^ 56) := by
    rw [hVd, ← sub_mul, abs_mul, abs_of_pos P0]
    have := mul_le_mul_of_nonneg_right (E.trans sq1) P0.le
    linarith only [this, aτ]
  have dg : |val g + val d - L * Real.log 2| ≤ |val sh| * (88 / 100 / 2 ^ 56) := by
    have id : val g + val d - L * Real.log 2 =
        (val g + val d - (val sh + val lo) * Real.log 2) + (val sh + val lo - L) * Real.log 2 := by ring
    rw [id]
    refine (abs_add_le _ _).trans ?_
    have a : |(val sh + val lo - L) * Real.log 2| ≤ |val sh| * (54 / 100 / 2 ^ 56) * (6931472 / 10000000) := by
      rw [abs_mul, abs_of_pos (by linarith only [l1] : 0 < Real.log 2)]
      exact mul_le_mul q2 (by linarith only [l2]) (by linarith only [l1]) (by positivity)
    linarith only [a, e3, S0]
  have dY := up dg
  rw [mul_sub] at dY
  have hL' : val Y * (L * Real.log 2) = τ * 2 ^ (600 : ℤ) := by rw [vY, hτ, hX]; ring
  rw [hL'] at dY
  have err : |val p + val q - V| ≤ T * (147 / 100 / 2 ^ 56) := by
    have id : val p + val q - V = (val q - (val Y * val d + val e)) +
        (val Y * (val g + val d) - τ * 2 ^ (600 : ℤ)) - (V - τ * 2 ^ (600 : ℤ)) := by rw [ve]; ring
    rw [id]
    have a1 := abs_sub ((val q - (val Y * val d + val e)) + (val Y * (val g + val d) - τ * 2 ^ (600 : ℤ)))
      (V - τ * 2 ^ (600 : ℤ))
    have a2 := abs_add_le (val q - (val Y * val d + val e)) (val Y * (val g + val d) - τ * 2 ^ (600 : ℤ))
    have e4 := eq.trans (show _ ≤ T * (95 / 1000 / 2 ^ 56) by linarith only [b1, tiny, T0])
    refine a1.trans ((add_le_add (a2.trans (add_le_add e4 dY)) e1V).trans ?_)
    linarith only [T0]
  have aq : |val q| ≤ T * (592 / 100000) := by linarith only [b2, b1, tiny, T0]
  have Pd := abs_le.1 (abs_abs_sub_abs_le_abs_sub (val p) (val Y * val g))
  have plo : T * (692 / 1000) ≤ |val p| := by linarith only [Pd.1, ep, Ygl, Yg, tiny, T0]
  have phi : |val p| ≤ T * (695 / 1000) := by linarith only [Pd.2, ep, Yg, tiny, T0]
  have Vlo : T * (686 / 1000) ≤ |V| := by
    have a := abs_sub_abs_le_abs_sub (val p) (val p - V)
    rw [sub_sub_cancel] at a
    have b := abs_add_le (val p + val q - V) (-val q)
    rw [abs_neg, show val p + val q - V + -val q = val p - V by ring] at b
    linarith only [a, b, aq, err, plo, T0]
  have low : (2 : ℝ) ^ (-1000 : ℤ) ≤ T * (1 / 2) := by
    have := mul_le_mul_of_nonneg_right Tlo (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine le_trans ?_ this
    rw [show (1 : ℝ) / 2 ^ 421 * (1 / 2) = 2 ^ (-422 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have high : T ≤ 2 ^ (1000 : ℤ) := by
    rw [show (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 by norm_num]
    linarith only [big, T0]
  obtain ⟨fz, ez⟩ := fixDD_faithful hm fp fq (low.trans (by linarith only [plo, T0]))
    (le_trans (by linarith only [phi, T0]) high) (by linarith only [aq, plo, T0]) (v := V)
    (low.trans (by linarith only [Vlo, T0])) (by linarith only [err, Vlo, T0])
  rw [eV]
  have aV : |V| = |Real.exp τ - 1| * 2 ^ (600 : ℤ) := by rw [hVd, abs_mul, abs_of_pos P0]
  refine unscale m fz ez ?_ ?_
  · refine le_of_mul_le_mul_right ?_ P0
    rw [← aV]
    refine le_trans ?_ Vlo
    rw [eT]
    have := mul_le_mul_of_nonneg_right h0 (mul_nonneg P0.le (by norm_num : (0 : ℝ) ≤ 686 / 1000))
    refine le_trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (by norm_num :
      (1 + 1 / 2 ^ 42) / 2 ≤ (686 : ℝ) / 1000) (mul_pos (two_zpow_pos (-1021)) P0).le)) (le_trans (le_of_eq (mul_assoc _ _ _)) (le_of_le_of_eq this ?_))
    · rw [show (-1021 : ℤ) = -1022 + 1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
    · ring
  · have := abs_le_of_sub E
    exact this.trans (by linarith only [sq1, t56, abs_nonneg τ])

end Mathri.Special.Powm1.F64.Any
