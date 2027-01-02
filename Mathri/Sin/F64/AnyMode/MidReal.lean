/-
The error of the second kernel in any rounding mode (`Mathri.Sin.F64.AnyMode.Mid`), on real numbers. With the table's
`SH + SL ≈ S = sin a` and `CH + CL ≈ C = cos a`, the reduced argument `H + L` and `X = H²`, it computes

    S·cos H - S·H·L + C·(sin H + L·(1 - X/2))

which is `sin(a + H + L)` to second order in `L` (`mid_turn`). The leading parts `SH`, `CH·H` and `-SH·X/2` are summed
without error (`mid_lo1`, `mid_lo2`), so that what is left is an ulp or two of the cubic term `C·(sin H - H)`, about
`2^-15` of the result (`mid_sum`). `σ` is the size of the result: every bound is a multiple of it.
-/
module

public import Mathri.Sin.F64.CR.QuickReal
import Mathri.Sin.F32.P0.Faithful
import Mathri.Real.SinTaylor
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 Mathri.Real

/-- One rounding in any mode, through a bound of the exact result. -/
theorem mid_rnd {x z M : ℝ} (h : |x - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 200) (hz : |z| ≤ M) :
    |x - z| ≤ 1 / 4503599627370496 * M + 1 / 2 ^ 200 ∧ |x| ≤ (1 + 1 / 4503599627370496) * M + 1 / 2 ^ 200 := by
  have := abs_le_of_sub h
  constructor <;> linarith only [this, h, hz]

/-- One `a·b + c` in any mode, with FMA or without. -/
theorem mid_ma {x y c M N : ℝ} (h : |x - (y + c)| ≤ 1 / 4503599627370496 * |y + c| +
    1001 / 1000 * (1 / 4503599627370496) * |y| + 1 / 2 ^ 200) (hy : |y| ≤ M) (hc : |c| ≤ N) :
    |x - (y + c)| ≤ 1 / 4503599627370496 * (2001 / 1000 * M + N) + 1 / 2 ^ 200 ∧
      |x| ≤ (1 + 1 / 2 ^ 50) * (M + N) + 1 / 2 ^ 200 := by
  have a := abs_le_of_sub h
  have b := abs_add_le y c
  have n0 := (abs_nonneg _).trans hc
  have m0 := (abs_nonneg _).trans hy
  constructor <;> linarith only [a, b, h, hy, hc, n0, m0]

/-- **The turn by `L`.** -/
theorem mid_turn {S C H L X σ r : ℝ} (hC : |C| ≤ 1) (hX : X = H * H) (hσ : 0 ≤ σ) (hS : |S| ≤ 2011 / 1000 * σ)
    (hH : |H| ≤ 1011 / 1000 * σ) (hH1 : |H| ≤ 123 / 10000) (hL : |L| ≤ 1 / 2 ^ 54) (hLσ : |L| ≤ 1 / 2 ^ 15 * σ)
    (hr : |r| ≤ 102 / 100 * σ) (hLr : |L| ≤ 4 * (1 / 4503599627370496) * |r| + 1 / 2 ^ 74) :
    |S * Real.cos H - S * (H * L) + C * (Real.sin H + L * (1 - X / 2)) -
      (S * Real.cos (H + L) + C * Real.sin (H + L))| ≤ 1 / 2 ^ 72 * σ := by
  have hL0 := abs_nonneg L
  have hH0 := abs_nonneg H
  have hcL := abs_cos_sub_one_le L
  have hsL := abs_sin_sub_self_le L
  have hsH := abs_sin_sub_self_le H
  have hcH : |Real.cos H - 1 + X / 2| ≤ |H| ^ 4 / 24 := by
    have h := Mathri.Real.abs_cos_sub_taylor_le H 3
    rw [show 3 + 1 = 2 * 1 + 2 by norm_num, Mathri.Real.cos_taylor_even] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h
    rw [show Real.cos H - 1 + X / 2 = Real.cos H - (1 + -(1 / 2 * H ^ 2)) by rw [hX]; ring]
    exact h
  have L2 : L ^ 2 ≤ 1 / 2 ^ 54 * |L| := by rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hL hL0
  have L3 : |L| ^ 3 ≤ 1 / 2 ^ 108 * |L| := by
    have : |L| ^ 2 ≤ (1 / 2 ^ 54) ^ 2 := pow_le_pow_left₀ hL0 hL 2
    have := mul_le_mul_of_nonneg_right this hL0
    calc |L| ^ 3 = |L| ^ 2 * |L| := by ring
      _ ≤ _ := this.trans (by norm_num)
  have H3 : |H| ^ 3 ≤ 1 / 500000 := (pow_le_pow_left₀ hH0 hH1 3).trans (by norm_num)
  have H4 : |H| ^ 4 ≤ 1 / 500000 * |H| := by
    have := mul_le_mul_of_nonneg_right H3 hH0
    calc |H| ^ 4 = |H| ^ 3 * |H| := by ring
      _ ≤ _ := this
  have e : S * Real.cos H - S * (H * L) + C * (Real.sin H + L * (1 - X / 2)) -
      (S * Real.cos (H + L) + C * Real.sin (H + L)) =
      -(S * (Real.cos H * (Real.cos L - 1))) + S * (Real.sin H * (Real.sin L - L)) + S * (L * (Real.sin H - H)) +
        -(C * (L * (Real.cos H - 1 + X / 2))) + -(C * (Real.sin H * (Real.cos L - 1))) +
        -(C * (Real.cos H * (Real.sin L - L))) := by
    rw [Real.cos_add, Real.sin_add]; ring
  have c1 := Real.abs_cos_le_one H
  have s1 : |Real.sin H| ≤ |H| := Real.abs_sin_le_abs
  have t1 : |S * (Real.cos H * (Real.cos L - 1))| ≤ 2011 / 1000 * σ * (1 * (1 / 2 ^ 109)) :=
    pm hS (pm c1 (hcL.trans (by linarith only [L2, hL])))
  have t2 : |S * (Real.sin H * (Real.sin L - L))| ≤ 2011 / 1000 * σ * (123 / 10000 * (1 / 2 ^ 160)) :=
    pm hS (pm (s1.trans hH1) (hsL.trans (by linarith only [L3, hL])))
  have t3 : |S * (L * (Real.sin H - H))| ≤ 2011 / 1000 * σ * (1 / 2 ^ 54 * (1 / 3000000)) :=
    pm hS (pm hL (hsH.trans (by linarith only [H3])))
  have t4 : |C * (L * (Real.cos H - 1 + X / 2))| ≤
      1 * (1 / 2 ^ 74 * σ) := by
    rw [abs_mul, abs_mul]
    refine mul_le_mul hC ?_ (by positivity) (by norm_num)
    have a : |Real.cos H - 1 + X / 2| ≤ 1 / 12000000 * |H| := hcH.trans (by linarith only [H4])
    have a0 := abs_nonneg (Real.cos H - 1 + X / 2)
    have l1 : |L| ≤ 4 * (1 / 4503599627370496) * (102 / 100 * σ) + 1 / 2 ^ 74 := by linarith only [hLr, hr]
    have b := mul_le_mul_of_nonneg_right l1 a0
    have c := mul_le_mul_of_nonneg_left (a.trans (by linarith only [hH1] : _ ≤ (1 : ℝ) / 900000000)) hσ
    linarith only [a, b, c, hH, hσ]
  have t5 : |C * (Real.sin H * (Real.cos L - 1))| ≤ 1 * (1011 / 1000 * σ * (1 / 2 ^ 109)) :=
    pm hC (pm (s1.trans hH) (hcL.trans (by linarith only [L2, hL])))
  have t6 : |C * (Real.cos H * (Real.sin L - L))| ≤ 1 * (1 * (1 / 2 ^ 120 * σ)) :=
    pm hC (pm c1 (hsL.trans (by linarith only [L3, hLσ, hσ])))
  rw [e]
  have k := abs_add4 (-(S * (Real.cos H * (Real.cos L - 1)))) (S * (Real.sin H * (Real.sin L - L)))
    (S * (L * (Real.sin H - H))) (-(C * (L * (Real.cos H - 1 + X / 2))))
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg] at k ⊢
  rw [abs_neg] at k ⊢
  linarith only [k, t1, t2, t3, t4, t5, t6, hσ]

/-- **The tail of the cosine**: `q ≈ cos ρ - 1 + ρ²/2`. -/
theorem mid_q {ρ X z z4 q1 q : ℝ} (hX : X = ρ * ρ) (h1 : X ≤ 1 / 6561)
    (ez : |z - ρ * ρ| ≤ 1 / 4503599627370496 * |ρ * ρ| + 1 / 2 ^ 200)
    (e4 : |z4 - z * z| ≤ 1 / 4503599627370496 * |z * z| + 1 / 2 ^ 200)
    (eq1 : |q1 - (z * qkC6 + qkC4)| ≤ 1 / 4503599627370496 * |z * qkC6 + qkC4| +
      1001 / 1000 * (1 / 4503599627370496) * |z * qkC6| + 1 / 2 ^ 200)
    (eq : |q - z4 * q1| ≤ 1 / 4503599627370496 * |z4 * q1| + 1 / 2 ^ 200) :
    |q - (Real.cos ρ - 1 + X / 2)| ≤ 1 / 2 ^ 57 * X + 1 / 2 ^ 76 ∧ |q| ≤ 1 / 2 ^ 29 := by
  have h0 : 0 ≤ X := hX ▸ mul_self_nonneg ρ
  have hP := qk_polyc hX h1
  rw [← hX] at ez
  have hXb : |X| ≤ 1 / 6561 := by rwa [abs_of_nonneg h0]
  have c4 : |(qkC4 : ℝ)| ≤ 1 / 23 := by unfold qkC4; push_cast; norm_num [abs_le]
  have c6 : |(qkC6 : ℝ)| ≤ 1 / 700 := by unfold qkC6; push_cast; norm_num [abs_le]
  generalize (qkC4 : ℝ) = C4 at *
  generalize (qkC6 : ℝ) = C6 at *
  obtain ⟨z1, z2⟩ := mid_rnd ez hXb
  have hzb : |z| ≤ 1 / 6560 := z2.trans (by norm_num)
  have hzz := pm hzb hzb
  obtain ⟨y1, y2⟩ := mid_rnd e4 hzz
  have d4 : |z4 - X * X| ≤ 1 / 2 ^ 75 := by
    have a := err_mul z1 z1 hXb hzb
    rw [show z4 - X * X = (z4 - z * z) + (z * z - X * X) by ring]
    exact (abs_add_le _ _).trans ((add_le_add y1 a).trans (by norm_num))
  obtain ⟨w1, w2⟩ := mid_ma eq1 (pm hzb c6) c4
  have hq1 : |q1| ≤ 1 / 22 := w2.trans (by norm_num)
  have d1 : |q1 - (C4 + X * C6)| ≤ 1 / 2 ^ 55 := by
    have a := pm z1 c6
    rw [show q1 - (C4 + X * C6) = (q1 - (z * C6 + C4)) + (z - X) * C6 by ring]
    exact (abs_add_le _ _).trans ((add_le_add w1 a).trans (by norm_num))
  have hXX := pm hXb hXb
  have hz4q := pm (y2.trans (by norm_num : _ ≤ (1 : ℝ) / 40000000)) hq1
  obtain ⟨v1, v2⟩ := mid_rnd eq hz4q
  refine ⟨?_, v2.trans (by norm_num)⟩
  have a := err_mul d4 d1 hXX hq1
  have e : q - (Real.cos ρ - 1 + X / 2) = (q - z4 * q1) + (z4 * q1 - X * X * (C4 + X * C6)) -
      (Real.cos ρ - 1 - X * (-1 / 2 + X * C4 + X * X * C6)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have n1 : 1 / 4503599627370496 * (1 / 40000000 * (1 / 22)) + 1 / 2 ^ 200 +
      (1 / 2 ^ 75 * (1 / 22) + 1 / 6561 * (1 / 6561) * (1 / 2 ^ 55)) ≤ (1 : ℝ) / 2 ^ 76 := by norm_num
  linarith only [v1, a, hP, n1]

/-- **The low parts of `SH + CH·H`.** -/
theorem mid_lo1 {SH SL CH CL H X σ z nz p pe s0 he sl a1 a2 a3 : ℝ} (hσ : 0 ≤ σ)
    (hSH : |SH| ≤ 2012 / 1000 * σ) (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|) (hCH : |CH| ≤ 1) (hCL : |CL| ≤ 1 / 2 ^ 52)
    (hH : |H| ≤ 1011 / 1000 * σ) (hXb : |X| ≤ 1 / 6561) (hz : |z - X| ≤ 1 / 2 ^ 60)
    (ep : |p - CH * H| ≤ 1 / 4503599627370496 * |CH * H| + 1 / 2 ^ 200) (hpe : pe = CH * H - p)
    (es : |s0 - (SH + p)| ≤ 1 / 4503599627370496 * |SH + p| + 1 / 2 ^ 200)
    (ehe : |he - (SH + p - s0)| ≤ 1 / 4503599627370496 * |SH + p - s0| + 1 / 2 ^ 200)
    (enz : |nz - -1 / 2 * z| ≤ 1 / 4503599627370496 * |-1 / 2 * z| + 1 / 2 ^ 200)
    (esl : |sl - (nz * SL + SL)| ≤ 1 / 4503599627370496 * |nz * SL + SL| +
      1001 / 1000 * (1 / 4503599627370496) * |nz * SL| + 1 / 2 ^ 200)
    (ea1 : |a1 - (he + sl)| ≤ 1 / 4503599627370496 * |he + sl| + 1 / 2 ^ 200)
    (ea2 : |a2 - (CL * H + pe)| ≤ 1 / 4503599627370496 * |CL * H + pe| +
      1001 / 1000 * (1 / 4503599627370496) * |CL * H| + 1 / 2 ^ 200)
    (ea3 : |a3 - (a1 + a2)| ≤ 1 / 4503599627370496 * |a1 + a2| + 1 / 2 ^ 200) :
    |a3 - (SH + p - s0 + SL * (1 - X / 2) + (CL * H + (CH * H - p)))| ≤ 1 / 2 ^ 96 * σ + 1 / 2 ^ 190 ∧
      |a3| ≤ 1 / 2 ^ 48 * σ + 1 / 2 ^ 190 ∧ |s0| ≤ 303 / 100 * σ + 1 / 2 ^ 190 := by
  have hCHH : |CH * H| ≤ 1 * (1011 / 1000 * σ) := pm hCH hH
  obtain ⟨p1, p2⟩ := mid_rnd ep hCHH
  have m1 := abs_add_le SH p
  obtain ⟨s1, s2⟩ := mid_rnd es (m1.trans (add_le_add hSH p2))
  rw [abs_sub_comm] at s1
  obtain ⟨t1, t2⟩ := mid_rnd ehe s1
  have hzb : |z| ≤ 1 / 6560 := (abs_le_of_sub hz).trans (by linarith only [hXb])
  have hnzb : |-1 / 2 * z| ≤ 1 / 2 * (1 / 6560) := pm (by norm_num) hzb
  obtain ⟨n1, n2⟩ := mid_rnd enz hnzb
  have hSLb : |SL| ≤ 1 / 2 ^ 52 * (2012 / 1000 * σ) := by linarith only [hSL, hSH]
  have hd : |nz - -1 / 2 * X| ≤ 1 / 2 ^ 60 := by
    rw [show nz - -1 / 2 * X = (nz - -1 / 2 * z) + -1 / 2 * (z - X) by ring]
    have a := pm (show |(-1 / 2 : ℝ)| ≤ 1 / 2 by norm_num) hz
    exact (abs_add_le _ _).trans ((add_le_add n1 a).trans (by norm_num))
  obtain ⟨l1, l2⟩ := mid_ma esl (pm (n2.trans (by norm_num : _ ≤ (1 : ℝ) / 10000)) hSLb) hSLb
  have l3 := pm hd hSLb
  have hhe := pm hCL hH
  obtain ⟨b1, b2⟩ := mid_rnd ea1 ((abs_add_le _ _).trans (add_le_add t2 l2))
  have hpeb : |pe| ≤ 1 / 4503599627370496 * (1 * (1011 / 1000 * σ)) + 1 / 2 ^ 200 := by
    rw [hpe, abs_sub_comm]; exact p1
  obtain ⟨c1, c2⟩ := mid_ma ea2 hhe hpeb
  obtain ⟨d1, d2⟩ := mid_rnd ea3 ((abs_add_le _ _).trans (add_le_add b2 c2))
  refine ⟨?_, by linarith only [d2, hσ], by linarith only [s2, hσ]⟩
  have e : a3 - (SH + p - s0 + SL * (1 - X / 2) + (CL * H + (CH * H - p))) =
      (a3 - (a1 + a2)) + (a1 - (he + sl)) + (a2 - (CL * H + pe)) + (he - (SH + p - s0)) +
        (sl - (nz * SL + SL)) + (nz - -1 / 2 * X) * SL := by rw [hpe]; ring
  rw [e]
  have k := abs_add4 (a3 - (a1 + a2)) (a1 - (he + sl)) (a2 - (CL * H + pe)) (he - (SH + p - s0))
  refine (abs_add_three _ _ _).trans ?_
  linarith only [k, d1, b1, c1, t1, l1, l3, hσ]

/-- **The low parts of the quadratic term.** -/
theorem mid_lo2 {SH H L X σ z ze L2 zt hs w we s0 h2 l1 tc a4 : ℝ} (hσ : 0 ≤ σ)
    (hSH : |SH| ≤ 2012 / 1000 * σ) (hH1 : |H| ≤ 123 / 10000) (hL : |L| ≤ 1 / 2 ^ 54) (hX : X = H * H)
    (hXb : |X| ≤ 1 / 6561) (ez : |z - X| ≤ 1 / 4503599627370496 * |X| + 1 / 2 ^ 200) (hze : ze = H * H - z)
    (eL2 : |L2 - (L + L)| ≤ 1 / 4503599627370496 * |L + L| + 1 / 2 ^ 200)
    (ezt : |zt - (H * L2 + ze)| ≤ 1 / 4503599627370496 * |H * L2 + ze| +
      1001 / 1000 * (1 / 4503599627370496) * |H * L2| + 1 / 2 ^ 200)
    (hhs : hs = -1 / 2 * SH) (ew : |w - hs * z| ≤ 1 / 4503599627370496 * |hs * z| + 1 / 2 ^ 200)
    (hwe : we = hs * z - w) (hs0 : |s0| ≤ 303 / 100 * σ + 1 / 2 ^ 190)
    (eh2 : |h2 - (s0 + w)| ≤ 1 / 4503599627370496 * |s0 + w| + 1 / 2 ^ 200)
    (el1 : |l1 - (s0 - h2 + w)| ≤ 1 / 4503599627370496 * |s0 - h2 + w| + 1 / 2 ^ 200)
    (etc : |tc - (hs * zt + we)| ≤ 1 / 4503599627370496 * |hs * zt + we| +
      1001 / 1000 * (1 / 4503599627370496) * |hs * zt| + 1 / 2 ^ 200)
    (ea4 : |a4 - (l1 + tc)| ≤ 1 / 4503599627370496 * |l1 + tc| + 1 / 2 ^ 200) :
    |a4 - (s0 - h2 - SH * (X / 2 + H * L))| ≤ 1 / 2 ^ 96 * σ + 1 / 2 ^ 190 ∧
      |a4| ≤ 1 / 2 ^ 49 * σ + 1 / 2 ^ 190 := by
  obtain ⟨z1, z2⟩ := mid_rnd ez hXb
  have hzb : |z| ≤ 1 / 6560 := z2.trans (by norm_num)
  have hzeb : |ze| ≤ 1 / 2 ^ 64 := by
    rw [hze, ← hX, abs_sub_comm]; exact z1.trans (by norm_num)
  obtain ⟨f1, f2⟩ := mid_rnd eL2 ((abs_add_le _ _).trans (add_le_add hL hL))
  have hL2b : |L2| ≤ 1 / 2 ^ 52 := f2.trans (by norm_num)
  obtain ⟨g1, g2⟩ := mid_ma ezt (pm hH1 hL2b) hzeb
  have hztb : |zt| ≤ 1 / 2 ^ 58 := g2.trans (by norm_num)
  have dzt : |zt - (2 * (H * L) + ze)| ≤ 1 / 2 ^ 105 := by
    have a := pm hH1 f1
    rw [show zt - (2 * (H * L) + ze) = (zt - (H * L2 + ze)) + H * (L2 - (L + L)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add g1 a).trans (by norm_num))
  have hhsb : |hs| ≤ 1006 / 1000 * σ := by
    rw [hhs, abs_mul, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith only [hSH]
  have hhz := pm hhsb hzb
  obtain ⟨w1, w2⟩ := mid_rnd ew hhz
  have hweb : |we| ≤ 1 / 4503599627370496 * (1006 / 1000 * σ * (1 / 6560)) + 1 / 2 ^ 200 := by
    rw [hwe, abs_sub_comm]; exact w1
  obtain ⟨h1, -⟩ := mid_rnd eh2 ((abs_add_le _ _).trans (add_le_add hs0 w2))
  rw [abs_sub_comm, show s0 + w - h2 = s0 - h2 + w by ring] at h1
  obtain ⟨i1, i2⟩ := mid_rnd el1 h1
  obtain ⟨t1, t2⟩ := mid_ma etc (pm hhsb hztb) hweb
  obtain ⟨j1, j2⟩ := mid_rnd ea4 ((abs_add_le _ _).trans (add_le_add i2 t2))
  refine ⟨?_, by linarith only [j2, hσ]⟩
  have k := pm hhsb dzt
  have e : a4 - (s0 - h2 - SH * (X / 2 + H * L)) = (a4 - (l1 + tc)) + (l1 - (s0 - h2 + w)) +
      (tc - (hs * zt + we)) + hs * (zt - (2 * (H * L) + ze)) := by rw [hwe, hze, hhs, hX]; ring
  rw [e]
  refine (abs_add4 _ _ _ _).trans ?_
  linarith only [j1, i1, t1, k, hσ]

/-- **The sum**, against the value of `mid_turn`. `v` is the sine's part of `Mathri.Sin.ahPoly_spec` at `H` and `L1`. -/
theorem mid_sum {S C SH SL CH CL H L L1 X σ s0 h2 p a3 a4 lo q v m1 l : ℝ} (hσ : 0 ≤ σ)
    (hσ1 : 1 / 2 ^ 61 ≤ σ)
    (hS : |S| ≤ 2011 / 1000 * σ) (hSH : |SH| ≤ 2012 / 1000 * σ) (hCH : |CH| ≤ 1)
    (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|) (hCL : |CL| ≤ 1 / 2 ^ 52) (htS : |SH + SL - S| ≤ 1 / 2 ^ 100 * |S|)
    (htC : |CH + CL - C| ≤ 1 / 2 ^ 100) (hH : |H| ≤ 1011 / 1000 * σ) (hH1 : |H| ≤ 123 / 10000)
    (hL : |L| ≤ 1 / 2 ^ 54) (hLσ : |L| ≤ 1 / 2 ^ 15 * σ) (hX : X = H * H)
    (e1 : |L1 - L * (1 - X / 2)| ≤ 102 / 100 * (1 / 4503599627370496) * |L| + 1 / 2 ^ 190)
    (r3 : |a3 - (SH + p - s0 + SL * (1 - X / 2) + (CL * H + (CH * H - p)))| ≤ 1 / 2 ^ 96 * σ + 1 / 2 ^ 190)
    (r4 : |a4 - (s0 - h2 - SH * (X / 2 + H * L))| ≤ 1 / 2 ^ 96 * σ + 1 / 2 ^ 190)
    (b3 : |a3| ≤ 1 / 2 ^ 48 * σ + 1 / 2 ^ 190) (b4 : |a4| ≤ 1 / 2 ^ 49 * σ + 1 / 2 ^ 190)
    (elo : |lo - (a3 + a4)| ≤ 1 / 4503599627370496 * |a3 + a4| + 1 / 2 ^ 200)
    (eq : |q - (Real.cos H - 1 + X / 2)| ≤ 1 / 2 ^ 57 * X + 1 / 2 ^ 76) (bq : |q| ≤ 1 / 2 ^ 29)
    (ev : |v - (Real.sin H - H + L1)| ≤ 1 / 4503599627370496 * (12 / 10 * (|H| * (H * H)) + |L1|) + 1 / 2 ^ 180)
    (bv : |v| ≤ 1669 / 10000 * (|H| * (H * H)) + (1 + 1 / 2 ^ 49) * |L1| + 1 / 2 ^ 180)
    (em : |m1 - (SH * q + lo)| ≤ 1 / 4503599627370496 * |SH * q + lo| +
      1001 / 1000 * (1 / 4503599627370496) * |SH * q| + 1 / 2 ^ 200)
    (el : |l - (CH * v + m1)| ≤ 1 / 4503599627370496 * |CH * v + m1| +
      1001 / 1000 * (1 / 4503599627370496) * |CH * v| + 1 / 2 ^ 200) :
    |h2 + l - (S * Real.cos H - S * (H * L) + C * (Real.sin H + L * (1 - X / 2)))| ≤ 61 / 2 ^ 69 * σ ∧
      |l| ≤ 1 / 5000 * σ := by
  have hL0 := abs_nonneg L
  have hH0 := abs_nonneg H
  have hS0 := abs_nonneg S
  have hX0 : 0 ≤ X := hX ▸ mul_self_nonneg H
  have hXb : X ≤ 1513 / 10000000 := by
    rw [hX, ← abs_mul_abs_self]; exact (mul_le_mul hH1 hH1 hH0 (by norm_num)).trans (by norm_num)
  have hP : |H| * X ≤ 153 / 1000000 * σ := by
    have := mul_le_mul hH hXb hX0 (by positivity); linarith only [this, hσ]
  have hX2 : |1 - X / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hX0, hXb]
  rw [← hX] at ev bv
  have bL1 : |L1| ≤ 1001 / 1000 * |L| + 1 / 2 ^ 190 := by
    have a := abs_le_of_sub e1
    have b : |L * (1 - X / 2)| ≤ |L| := by rw [abs_mul]; exact mul_le_of_le_one_right hL0 hX2
    linarith only [a, b, hL0]
  have bv' : |v| ≤ 2555 / 100000000 * σ + 1002 / 1000 * |L| + 1 / 2 ^ 179 := by linarith only [bv, hP, bL1, hL0, hσ]
  have n2 := (abs_add_le a3 a4).trans (add_le_add b3 b4)
  obtain ⟨o1, o2⟩ := mid_rnd elo n2
  obtain ⟨m2, m3⟩ := mid_ma em (pm hSH bq) o2
  have hCHv : |CH * v| ≤ |v| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hCH
  obtain ⟨l2, l3⟩ := mid_ma el (hCHv.trans bv') m3
  have hSd : |SH - S| ≤ 1 / 2 ^ 50 * σ := by
    rw [show SH - S = (SH + SL - S) - SL by ring]
    refine (abs_sub _ _).trans ?_; linarith only [htS, hSL, hSH, hS, hσ]
  have hCd : |CH - C| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 100 := by
    rw [show CH - C = (CH + CL - C) - CL by ring]
    exact (abs_sub _ _).trans ((add_le_add htC hCL).trans (by norm_num))
  -- the exact parts
  set Q := Real.cos H - 1 + X / 2 with hQ
  have bQ : |Q| ≤ 1 / 2 ^ 28 := by
    have a := abs_le_of_sub ((abs_sub_comm Q q).le.trans eq)
    linarith only [a, bq, hXb]
  have bV : |v - (Real.sin H - H + L * (1 - X / 2))| ≤
      1 / 4503599627370496 * (1836 / 10000000 * σ + 203 / 100 * |L|) + 1 / 2 ^ 178 := by
    rw [show v - (Real.sin H - H + L * (1 - X / 2)) = (v - (Real.sin H - H + L1)) + (L1 - L * (1 - X / 2)) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [ev, e1, bL1, hP, hL0, hσ]
  have bV' : |Real.sin H - H + L * (1 - X / 2)| ≤ 2556 / 100000000 * σ + 1003 / 1000 * |L| + 1 / 2 ^ 177 := by
    have a := abs_le_of_sub ((abs_sub_comm (Real.sin H - H + L * (1 - X / 2)) v).le.trans bV)
    linarith only [a, bv', hσ, hL0]
  have t1 := pm hSH (eq.trans (by linarith only [hXb] : _ ≤ (1 : ℝ) / 2 ^ 69 * (63 / 100)))
  have t2 : |(SH + SL - S) * (1 - X / 2)| ≤ 1 / 2 ^ 100 * |S| * 1 := pm htS hX2
  have t3 := pm hSd bQ
  have t4 := pm htC hH
  have t5 : |CH * (v - (Real.sin H - H + L * (1 - X / 2)))| ≤ _ := pm hCH bV
  have t6 := pm hCd bV'
  have t7 := pm hSd (pm hH1 hL)
  refine ⟨?_, by linarith only [l3, hLσ, hσ, hσ1]⟩
  have e : h2 + l - (S * Real.cos H - S * (H * L) + C * (Real.sin H + L * (1 - X / 2))) =
      (l - (CH * v + m1)) + (m1 - (SH * q + lo)) + (lo - (a3 + a4)) +
        (a3 - (SH + p - s0 + SL * (1 - X / 2) + (CL * H + (CH * H - p)))) +
        (a4 - (s0 - h2 - SH * (X / 2 + H * L))) + SH * (q - Q) + (SH + SL - S) * (1 - X / 2) + (SH - S) * Q +
        (CH + CL - C) * H + CH * (v - (Real.sin H - H + L * (1 - X / 2))) +
        (CH - C) * (Real.sin H - H + L * (1 - X / 2)) + -((SH - S) * (H * L)) := by rw [hQ]; ring
  rw [e]
  have k1 := abs_add4 (l - (CH * v + m1)) (m1 - (SH * q + lo)) (lo - (a3 + a4))
    (a3 - (SH + p - s0 + SL * (1 - X / 2) + (CL * H + (CH * H - p))))
  have k2 := abs_add4 (a4 - (s0 - h2 - SH * (X / 2 + H * L))) (SH * (q - Q)) ((SH + SL - S) * (1 - X / 2)) ((SH - S) * Q)
  have k3 := abs_add4 ((CH + CL - C) * H) (CH * (v - (Real.sin H - H + L * (1 - X / 2))))
    ((CH - C) * (Real.sin H - H + L * (1 - X / 2))) (-((SH - S) * (H * L)))
  rw [abs_neg] at k3
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_three _ _ _).trans ((add_le_add (add_le_add k1 k2) k3).trans ?_))
  · ring
  linarith only [l2, m2, o1, r3, r4, t1, t2, t3, t4, t5, t6, t7, hS, hLσ, hσ, hσ1, hL0]

end Mathri.Sin
