/-
The binary64 `log_ndtr` for `x ≥ 0`: `log1p(-w)`, `w ≈ Φ(-a) = e^(-a²/2)·erfcx(a/√2)/2`. In units of
`2^-52`, `w` is within 8.7 (`a < 7/8`, `phiSM`) or 9.7 (`phiBM`) of `Φ(-a)`, which the logarithm
multiplies by at most 1.5 or 1.285, its condition number there; `log1p` adds 1.
-/
module

public import Mathri.Special.LogNdtr.F64.Neg
public import Mathri.Log1p.Spec
public import Mathri.Exp.Spec
import Mathri.Special.LogNdtr.F64.Real
import Mathri.Special.LogNdtr.F32.P0.Const
import Mathri.Special.Erfcx.F64.Rel
import Mathri.Special.Erfcx.F64.Kernel
import Mathri.Erfc.F64.Sq
import Mathri.F64.Word
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.LogNdtr

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerM)
open Mathri.Special.Erfcx (expQ)

-- below 1075, so that `norm_num` leaves `η = 2^-1075` alone
set_option exponentiation.threshold 1074

private theorem hη200 : η ≤ 1 / 2 ^ 200 := Erfcx.hη1000.trans (by norm_num)

/-- `exp` below `0`, where the result may be subnormal. -/
private theorem exp_neg_use {E : Binary64 → Binary64} (hE : Exp.ExpSpec64 E 0) {v : Binary64}
    (fv : Fin64 v) (h : val v ≤ 0) :
    Fin64 (E v) ∧ |val (E v) - Real.exp (val v)| ≤ 1 / 2 ^ 52 * Real.exp (val v) + 2 * η := by
  have hl := Real.log_two_gt_d9
  obtain ⟨f, e⟩ := hE.1 v fv (by linarith only [h, hl])
  refine ⟨f, ?_⟩
  rw [zpow_zero, one_mul] at e
  have := ulp_le (Real.exp (val v))
  rw [abs_of_pos (Real.exp_pos _)] at this
  exact e.trans this

/-- **`a < 7/8`.** -/
theorem phiSM_spec {X E : Binary64 → Binary64} (hX : Erfcx.RelX X) (hE : Exp.ExpSpec64 E 0)
    {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 60 ≤ val a) (h1 : val a ≤ 7 / 8) :
    Fin64 (phiSM X E a) ∧ |val (phiSM X E a) - erfc (val a / √2) / 2| ≤
      87 / 10 / 2 ^ 52 * (erfc (val a / √2) / 2) := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  obtain ⟨Hf, He, Hl, Hh⟩ := halfM_spec hX fa h0 (h1.trans (by norm_num))
  rw [half_erfc]
  set h := erfcx (val a / √2) / 2
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) Hl
  obtain ⟨bf, bv⟩ := half_exact fa (by rw [abs_of_pos ha0]; exact le_trans (by norm_num) h0)
  have hz : val a * val (mul64M .nearest a (f64w wHalf)) = val a ^ 2 / 2 := by rw [bv]; ring
  have hz0 : 0 < val a ^ 2 / 2 := by positivity
  have hz1 : val a ^ 2 / 2 ≤ 383 / 1000 := by
    have := pow_le_pow_left₀ ha0.le h1 2; norm_num at this; linarith only [this]
  have hzl : 1 / 2 ^ 121 ≤ val a ^ 2 / 2 := by
    have := pow_le_pow_left₀ (by positivity) h0 2; norm_num at this ⊢; linarith only [this]
  unfold phiSM
  set z := val a ^ 2 / 2
  obtain ⟨sf, se⟩ := Erfcx.mulN fa bf (by
    rw [hz, abs_of_pos hz0]; exact (hz1.trans (by norm_num)).trans big_le_posMax)
  rw [hz, abs_of_pos hz0, hu] at se
  set s := ExecFloat.Binary.mul a (mul64M .nearest a (f64w wHalf)) .nearest
  have hη := hη200
  obtain ⟨n1, n2⟩ := abs_le.1 se
  have hs0 : 0 ≤ val s := by norm_num at n1 hη hzl; linarith only [n1, hη, hzl]
  obtain ⟨Ef, Ee⟩ := exp_neg_use hE (neg_fin sf) (by rw [val_neg sf]; linarith only [hs0])
  rw [val_neg sf] at Ee
  have hp := Real.exp_pos (-z)
  have hp1 : 1 / 2 ≤ Real.exp (-z) := by
    have := Real.add_one_le_exp (-z); linarith only [this, hz1]
  have hd : |Real.exp (-val s) - Real.exp (-z)| ≤ 2 / 5 / 2 ^ 52 * Real.exp (-z) := by
    have e : Real.exp (-val s) - Real.exp (-z) = Real.exp (-z) * (Real.exp (z - val s) - 1) := by
      rw [mul_sub, ← Real.exp_add, mul_one]; ring_nf
    have hd1 : |z - val s| ≤ 1 / 5 / 2 ^ 52 := by
      rw [abs_sub_comm]
      have : (1 : ℝ) / 2 ^ 53 * (383 / 1000) + 1 / 2 ^ 200 ≤ 1 / 5 / 2 ^ 52 := by norm_num
      linarith only [se, hη, hz1, this]
    rw [e, abs_mul, abs_of_pos hp, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    refine (Real.abs_exp_sub_one_le (hd1.trans (by norm_num))).trans ?_
    linarith only [hd1]
  have hEe : |val (E (-s)) - Real.exp (-z)| ≤ 141 / 100 / 2 ^ 52 * Real.exp (-z) := by
    have k1 := abs_sub_le (val (E (-s))) (Real.exp (-val s)) (Real.exp (-z))
    have k2 := (abs_le.1 hd).2
    norm_num at Ee hd k2 hη ⊢
    linarith only [k1, k2, Ee, hd, hη, hp1]
  have hpn := Erfcx.prod_near hp hh0 (by positivity) (by positivity) (by norm_num) (by norm_num) hEe He
  have hpl : 1 / 2 ^ 1000 ≤ Real.exp (-z) * h := by
    have := mul_le_mul hp1 Hl (by positivity) hp.le
    exact le_trans (by norm_num) this
  have hp2 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hz0])
  have hph : Real.exp (-z) * h ≤ 1 * (1 / 2) := mul_le_mul hp2 Hh hh0.le (by norm_num)
  obtain ⟨yf, ye⟩ := Erfcx.mulN Ef Hf (by
    have k1 := abs_sub_abs_le_abs_sub (val (E (-s)) * val (halfM X a)) (Real.exp (-z) * h)
    rw [abs_of_pos (mul_pos hp hh0)] at k1
    refine le_trans ?_ ((by norm_num : (2 : ℝ) ≤ 2 ^ (1023 : ℤ)).trans big_le_posMax)
    norm_num at hpn hph
    linarith only [k1, hpn, hph, mul_pos hp hh0])
  have hy := Erfcx.mul_rel hp hh0 (by positivity) (by positivity) (by norm_num) (by norm_num) hEe He
    ye hpl
  exact ⟨yf, hy.trans (mul_le_mul_of_nonneg_right (by norm_num) (mul_pos hp hh0).le)⟩

/-- A rounded product whose first factor may be subnormal. -/
private theorem mul_abs {a b a' b' y α β : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1 / 2)
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hα : α ≤ 1 / 2 ^ 48) (hβ : β ≤ 1 / 2 ^ 48)
    (h1 : |a' - a| ≤ α * a + 2 * η) (h2 : |b' - b| ≤ β * b)
    (hy : |y - a' * b'| ≤ u * |a' * b'| + η) :
    |a' * b' - a * b| ≤ (α + β + 1 / 2 ^ 90) * (a * b) + 5 / 4 * η ∧
      |y - a * b| ≤ (α + β + 1 / 2 ^ 53 + 1 / 2 ^ 70) * (a * b) + 5 / 2 * η := by
  have hη0 : 0 ≤ η := by positivity
  rw [hu] at hy
  have hab := mul_pos ha hb
  have hb2 : |b'| ≤ (1 + β) * b := by
    have := abs_sub_abs_le_abs_sub b' b; rw [abs_of_pos hb] at this; linarith only [this, h2]
  have e : a' * b' - a * b = (a' - a) * b' + a * (b' - b) := by ring
  have t1 : |(a' - a) * b'| ≤ (α * a + 2 * η) * ((1 + β) * b) := by
    rw [abs_mul]; exact mul_le_mul h1 hb2 (abs_nonneg _) (by positivity)
  have t2 : |a * (b' - b)| ≤ a * (β * b) := by
    rw [abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left h2 ha.le
  have t3 : α * β ≤ 1 / 2 ^ 90 := (mul_le_mul hα hβ hβ0 (by positivity)).trans (by norm_num)
  have t4 := mul_le_mul_of_nonneg_right t3 hab.le
  have t5 : (1 + β) * b ≤ 5 / 8 := by
    have := mul_le_mul (show 1 + β ≤ 5 / 4 by norm_num at hβ; linarith only [hβ]) hb1 hb.le
      (by norm_num)
    norm_num at this; linarith only [this]
  have t6 := mul_le_mul_of_nonneg_left t5 (by positivity : 0 ≤ 2 * η)
  have t7 := abs_add_le ((a' - a) * b') (a * (b' - b))
  rw [← e] at t7
  have r1 : |a' * b' - a * b| ≤ (α + β + 1 / 2 ^ 90) * (a * b) + 5 / 4 * η := by
    linarith only [t1, t2, t4, t6, t7]
  refine ⟨r1, ?_⟩
  have k1 := abs_sub_abs_le_abs_sub (a' * b') (a * b)
  rw [abs_of_pos hab] at k1
  have k2 := abs_sub_le y (a' * b') (a * b)
  have k3 : (α + β + 1 / 2 ^ 90) * (a * b) ≤ 1 / 2 ^ 46 * (a * b) := by
    refine mul_le_mul_of_nonneg_right ?_ hab.le
    norm_num at hα hβ ⊢; linarith only [hα, hβ]
  have k4 : (1 : ℝ) / 2 ^ 53 * (|a' * b'|) ≤ 1 / 2 ^ 53 * ((1 + 1 / 2 ^ 46) * (a * b) + 5 / 4 * η) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith only [k1, r1, k3]
  have k5 : (1 : ℝ) / 2 ^ 90 + 1 / 2 ^ 53 * (1 / 2 ^ 46) ≤ 1 / 2 ^ 70 := by norm_num
  have k6 := mul_le_mul_of_nonneg_right k5 hab.le
  generalize η = q at *
  linarith only [hy, r1, k2, k4, k6, hη0]

/-- **`7/8 ≤ a ≤ 39`.** -/
theorem phiBM_spec {X E : Binary64 → Binary64} (hX : Erfcx.RelX X) (hE : Exp.ExpSpec64 E 0)
    {a : Binary64} (fa : Fin64 a) (h0 : 7 / 8 ≤ val a) (h1 : val a ≤ 39) :
    Fin64 (phiBM X E a) ∧ |val (phiBM X E a) - erfc (val a / √2) / 2| ≤
      97 / 10 / 2 ^ 52 * (erfc (val a / √2) / 2) + 5 / 2 * η := by
  have ha0 : 0 < val a := by linarith only [h0]
  obtain ⟨Hf, He, Hl, Hh⟩ := halfM_spec hX fa (le_trans (by norm_num) h0) (h1.trans (by norm_num))
  rw [half_erfc]
  set h := erfcx (val a / √2) / 2
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) Hl
  obtain ⟨bf, bv⟩ := half_exact fa (by rw [abs_of_pos ha0]; exact le_trans (by norm_num) h0)
  unfold phiBM
  dsimp only
  set g := mul64M .nearest a (f64w wHalf)
  have hg : |val g| = val a / 2 := by rw [bv, abs_of_pos (by positivity)]
  obtain ⟨f1, f2, g1, g4, -, g2, g3⟩ := Erfc.c64Sq_spec .nearest bf (by rw [hg]; linarith only [h0])
    (by rw [hg]; linarith only [h1])
  set Xh := (Erfc.c64Sq .nearest g).1
  set Xl := (Erfc.c64Sq .nearest g).2
  have hg2 : val g ^ 2 ≤ 1522 / 4 := by
    rw [bv]; have := pow_le_pow_left₀ ha0.le h1 2; linarith only [this]
  have hXl : |val Xl| ≤ 1522 / 4 / 2 ^ 22 := g3.trans (div_le_div_of_nonneg_right hg2 (by positivity))
  have hδ : |val Xh + val Xl - val g ^ 2| ≤ 1522 / 4 / 2 ^ 72 :=
    g2.trans (div_le_div_of_nonneg_right hg2 (by positivity))
  obtain ⟨uf, uv⟩ := double_exact f1 (by
    rw [abs_of_pos (by linarith only [g1])]; exact g4.trans (by norm_num))
  obtain ⟨vf, vv⟩ := double_exact f2 (hXl.trans (by norm_num))
  set U := add64M .nearest Xh Xh
  set V := add64M .nearest Xl Xl
  have ht : |val (-V)| ≤ 784 / 2 ^ 22 := by
    rw [val_neg vf, vv, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num at hXl ⊢; linarith only [hXl]
  obtain ⟨Pf, Pe⟩ := Erfcx.factor_spec (s := val U - val a ^ 2 / 2) (neg_fin vf) ht (by
    have e : val U - val a ^ 2 / 2 - val (-V) = 2 * (val Xh + val Xl - val g ^ 2) := by
      rw [val_neg vf, uv, vv, bv]; ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num at hδ ⊢; linarith only [hδ])
  set P := add64M .nearest (f64w Erfcx.wOne) (mul64M .nearest (-V) (hornerM .nearest (-V) expQ))
  set p := Real.exp (val U - val a ^ 2 / 2)
  have hp0 : 0 < p := Real.exp_pos _
  have hsm : |val U - val a ^ 2 / 2| ≤ 1 / 100 := by
    have e : val U - val a ^ 2 / 2 = 2 * (val Xh + val Xl - val g ^ 2) - 2 * val Xl := by
      rw [uv, bv]; ring
    obtain ⟨q1, q2⟩ := abs_le.1 hδ
    obtain ⟨q3, q4⟩ := abs_le.1 hXl
    rw [e, abs_le]; norm_num at q1 q2 q3 q4 ⊢; constructor <;> linarith only [q1, q2, q3, q4]
  have hp1 := Real.abs_exp_sub_one_le (hsm.trans (by norm_num))
  obtain ⟨k1, k2⟩ := abs_le.1 hp1
  have hp2 : 1 / 2 ≤ p := by linarith only [k1, hsm]
  have hp3 : p ≤ 103 / 100 := by linarith only [k2, hsm]
  -- p·h
  have hph0 := mul_pos hp0 hh0
  have hh2 : h ≤ 9 / 20 := by
    have hT : 6 / 10 ≤ val a / √2 := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
      have : √2 ≤ 1.415 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      norm_num at this; linarith only [this, h0]
    have hsq := erfcx_antitone (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 6 / 10))
      (Set.mem_Ici.2 (by linarith only [hT])) hT
    have harg := erfcx_six
    simp only [h]; linarith only [hsq, harg]
  have hph1 : p * h ≤ 1 / 2 := by
    have := mul_le_mul hp3 hh2 hh0.le (by norm_num); norm_num at this; linarith only [this]
  have hpl : 1 / 2 ^ 1000 ≤ p * h := by
    have := mul_le_mul hp2 Hl (by positivity) hp0.le
    exact le_trans (by norm_num) this
  have hpn := Erfcx.prod_near hp0 hh0 (by positivity) (by positivity) (by norm_num) (by norm_num) Pe He
  obtain ⟨Df, De⟩ := Erfcx.mulN Pf Hf (by
    have k1 := abs_sub_abs_le_abs_sub (val P * val (halfM X a)) (p * h)
    rw [abs_of_pos hph0] at k1
    refine le_trans ?_ ((by norm_num : (2 : ℝ) ≤ 2 ^ (1023 : ℤ)).trans big_le_posMax)
    norm_num at hpn
    linarith only [k1, hpn, hph1, hph0])
  have hD := Erfcx.mul_rel hp0 hh0 (by positivity) (by positivity) (by norm_num) (by norm_num) Pe He De
    hpl
  set D := ExecFloat.Binary.mul P (halfM X a) .nearest
  obtain ⟨Ef, Ee⟩ := exp_neg_use hE (neg_fin uf) (by rw [val_neg uf, uv]; linarith only [g1])
  rw [val_neg uf] at Ee
  have hq0 := Real.exp_pos (-val U)
  have hq1 : Real.exp (-val U) ≤ 1 := Real.exp_le_one_iff.2 (by rw [uv]; linarith only [g1])
  have hab : Real.exp (-val U) * (p * h) = Real.exp (-(val a ^ 2 / 2)) * h := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  have hr := (mul_abs (y := val (E (-U)) * val D) hq0 hph0 hph1 (by positivity) (by positivity)
    (by norm_num) (by norm_num) Ee hD (by rw [sub_self, abs_zero]; positivity)).1
  have hη := hη200
  have hw1 : Real.exp (-val U) * (p * h) ≤ 1 * (1 / 2) := mul_le_mul hq1 hph1 hph0.le (by norm_num)
  obtain ⟨yf, ye⟩ := Erfcx.mulN Ef Df (by
    have k1 := abs_sub_abs_le_abs_sub (val (E (-U)) * val D) (Real.exp (-val U) * (p * h))
    rw [abs_of_pos (mul_pos hq0 hph0)] at k1
    refine le_trans ?_ ((by norm_num : (2 : ℝ) ≤ 2 ^ (1023 : ℤ)).trans big_le_posMax)
    norm_num at hr hη hw1
    linarith only [k1, hr, hη, hw1, mul_pos hq0 hph0])
  have hy := (mul_abs hq0 hph0 hph1 (by positivity) (by positivity) (by norm_num) (by norm_num)
    Ee hD ye).2
  rw [hab] at hy
  refine ⟨yf, hy.trans ?_⟩
  have := mul_pos (Real.exp_pos (-(val a ^ 2 / 2))) hh0
  exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) this.le) le_rfl

/-- The last step: `log1p(-w')`. -/
theorem log1p_step {L1 : Binary64 → Binary64} (hL1 : Mathri.Log1p.Log1pSpec64 L1 0) {w' : Binary64}
    {w c K : ℝ} (fw : Fin64 w') (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hK : 2 - w ≤ 2 * K * (1 - w))
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2 ^ 46) (hcK : c * K ≤ 131 / 10 / 2 ^ 52)
    (h : |val w' - w| ≤ c * w + 5 / 2 * η) :
    Fin64 (L1 (-w')) ∧
      |val (L1 (-w')) - Real.log (1 - w)| ≤ 2 ^ (5 : ℤ) * F64.ulp (Real.log (1 - w)) := by
  have hη := hη200
  have hη0 : 0 ≤ η := by positivity
  have hw' : val w' ≤ 3 / 4 := by
    have := (abs_le.1 h).2
    have k := mul_le_mul hc hw2 hw.le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 46)
    norm_num at this k hη ⊢; linarith only [this, k, hη, hw2]
  obtain ⟨yf, ye⟩ := hL1.1 (-w') (neg_fin fw) (by rw [val_neg fw]; linarith only [hw'])
  refine ⟨yf, ?_⟩
  rw [val_neg fw, zpow_zero, one_mul, ← sub_eq_add_neg] at ye
  have hd := log1m_near hw hw2 hK hc0 (by positivity : 0 ≤ 5 / 2 * η) hc
    (by norm_num at hη ⊢; linarith only [hη]) h
  have hul := ulp_le (Real.log (1 - val w'))
  set F := Real.log (1 - w)
  have hcF := mul_le_mul_of_nonneg_right hcK (abs_nonneg F)
  have k1 := abs_sub_le (val (L1 (-w'))) (Real.log (1 - val w')) F
  have k2 := abs_sub_abs_le_abs_sub (Real.log (1 - val w')) F
  have hU := ulp_ge F
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hU
  have u2 := ulp64_ge_min F
  have hη2 : 2 * η = 2 ^ (-1074 : ℤ) := by
    rw [show η = 2 ^ (-1075 : ℤ) from rfl, show (-1074 : ℤ) = -1075 + 1 by norm_num,
      zpow_add₀ (by norm_num)]; ring
  rw [← hη2] at u2
  rw [show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num]
  have hF0 := abs_nonneg F
  generalize η = q at *
  generalize c * K * |F| = r at *
  norm_num at hd hul hcF hU ⊢
  linarith only [hd, hul, hcF, hU, u2, k1, k2, ye, hF0, hη0]

end Mathri.Special.LogNdtr
