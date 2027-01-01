/-
`tnZT`: `1/(1 + e^|T|)` for `T = m/(A₁ B)` within `7/2 u`, relatively, and `13/5` of the least subnormal number (`tnZ_spec`).
-/
module

public import Mathri.Special.BetaincInv.F64.IrC
public import Mathri.Special.BetaincReg.F64.DWDiv
import Mathri.Special.BetaincInv.F64.Enc
import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.Special.BetaincReg.F64.Log1m
import Mathri.Special.BetaincReg.F64.LogExp
import Mathri.Special.BetaincReg.F64.Last
import Mathri.Special.GammaIncInv.F64.StepOk
import Mathri.F64.Ovf
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg.F64
open Mathri.Special.GammaIncInv.F64 (absD absD_val)
open Mathri.Special.GammaInc.F64 (bnd)

set_option exponentiation.threshold 2000

/-- `e/(1 + e)` by `e ≈ G`. -/
private theorem quot {G e d r h : ℝ} (G0 : 0 < G) (e0 : 0 ≤ e) (h0 : 0 ≤ h) (hr : r = 1 / 2 ^ 53) (h1 : |e - G| ≤ 113 / 100 * r * G + h)
    (h2 : |d - (1 + e)| ≤ 9 / 8 * r * (1 + e)) : 0 < d ∧ |e / d - G / (1 + G)| ≤ 23 / 10 * r * (G / (1 + G)) + 101 / 100 * h := by
  have r0 : 0 < r := by rw [hr]; positivity
  have r1 : r ≤ 1 / 2 ^ 20 := by rw [hr]; norm_num
  have E0 : 0 < 1 + e := by linarith only [e0]
  have H0 : 0 < 1 + G := by linarith only [G0]
  have rE : r * (1 + e) ≤ 1 / 2 ^ 20 * (1 + e) := mul_le_mul_of_nonneg_right r1 E0.le
  obtain ⟨a1, a2⟩ := abs_le.1 h2
  have d0 : (1 + e) * (999 / 1000) ≤ d := by linarith only [a1, rE, E0]
  have dp : 0 < d := lt_of_lt_of_le (by positivity) d0
  refine ⟨dp, ?_⟩
  have s1 : |e / (1 + e) - G / (1 + G)| ≤ 113 / 100 * r * (G / (1 + G)) + h := by
    rw [show e / (1 + e) - G / (1 + G) = (e - G) / ((1 + e) * (1 + G)) by field_simp; ring, abs_div, abs_of_pos (mul_pos E0 H0), div_le_iff₀ (mul_pos E0 H0)]
    refine h1.trans ?_
    rw [show (113 / 100 * r * (G / (1 + G)) + h) * ((1 + e) * (1 + G)) = (1 + e) * (113 / 100 * r * G + h * (1 + G)) by field_simp]
    have t1 : 0 ≤ 113 / 100 * r * G + h := by positivity
    have t2 : 0 ≤ h * G := by positivity
    have t3 := mul_nonneg e0 (by linarith only [t1, t2] : 0 ≤ 113 / 100 * r * G + h * (1 + G))
    linarith only [t2, t3]
  have s2 : |e / d - e / (1 + e)| ≤ 1127 / 1000 * r * (e / (1 + e)) := by
    rw [show e / d - e / (1 + e) = e / (1 + e) * (((1 + e) - d) / d) by field_simp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ e / (1 + e)), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [abs_div, abs_of_pos dp, div_le_iff₀ dp, abs_sub_comm]
    refine h2.trans ?_
    have := mul_le_mul_of_nonneg_left d0 r0.le
    linarith only [this, mul_nonneg r0.le E0.le]
  have s3 := abs_le.1 s1
  have S0 : 0 < G / (1 + G) := by positivity
  have s4 := mul_le_mul_of_nonneg_left (by linarith only [s3.2] : e / (1 + e) ≤ (1 + 113 / 100 * r) * (G / (1 + G)) + h) r0.le
  have s5 := mul_le_mul_of_nonneg_right r1 (by positivity : 0 ≤ r * (G / (1 + G)))
  have s6 := mul_le_mul_of_nonneg_right r1 h0
  have := (abs_add_le _ _).trans (add_le_add s2 s1)
  rw [sub_add_sub_cancel] at this
  linarith only [this, s4, s5, s6, h0, mul_nonneg r0.le S0.le]

/-- `|m|` as the program takes it, by the sign of `m₀`. -/
private theorem abs_m {m0 m1 : Binary64} (f0 : Fin64 m0) (f1 : Fin64 m1) (sh : |val m1| ≤ |val m0| / 2 ^ 50) :
    ∃ q : Pair, ((if decide (m0 < (d64 0x0)) = true then -m0 else m0), (if decide (m0 < (d64 0x0)) = true then -m1 else m1)) = q ∧
      Dw 0 q |val m0 + val m1| := by
  obtain ⟨fz, vz⟩ := of_decodes (w := 0x0) (q := 0) (by decide +kernel)
  push_cast at vz
  have n0 := val_neg f0
  have n1 := val_neg f1
  have s := abs_le.1 sh
  refine ⟨_, rfl, ?_⟩
  by_cases c : val m0 < 0
  · have c' := decide_eq_true ((lt_iff f0 fz).2 (by rw [vz]; exact c))
    rw [ite_eq_left c', ite_eq_left c']
    refine ⟨neg_fin f0, neg_fin f1, ?_, ?_⟩
    · show |val (-m1)| ≤ |val (-m0)| / 2 ^ 50
      rw [n0, n1, abs_neg, abs_neg]; exact sh
    · show |val (-m0) + val (-m1) - _| ≤ _
      rw [abs_of_neg c] at s
      rw [abs_of_neg (by linarith only [s.2, c] : val m0 + val m1 < 0), n0, n1, show -val m0 + -val m1 - -(val m0 + val m1) = 0 by ring, abs_zero]
      positivity
  · have c' : ¬ decide (m0 < (d64 0x0)) = true := by rw [decide_eq_true_eq, lt_iff f0 fz, vz]; exact c
    rw [ite_eq_right c', ite_eq_right c']
    refine ⟨f0, f1, sh, ?_⟩
    rw [abs_of_nonneg (not_lt.1 c)] at s
    show |val m0 + val m1 - _| ≤ _
    rw [abs_of_nonneg (by linarith only [s.1, not_lt.1 c] : 0 ≤ val m0 + val m1), sub_self, abs_zero]
    positivity

private theorem single {z : Binary64} (fz : Fin64 z) : Dw 0 (z, d64 0x0) (val z) := by
  obtain ⟨f0, v0⟩ := of_decodes (w := 0x0) (q := 0) (by decide +kernel)
  push_cast at v0
  refine ⟨fz, f0, ?_, ?_⟩
  · show |val (d64 _)| ≤ _
    rw [v0, abs_zero]; positivity
  · show |val z + val (d64 _) - val z| ≤ _
    rw [v0, add_zero, sub_self, abs_zero]; positivity

/-- The exponent `|T| log2 e` of the program. -/
private theorem texp (f : Bool) {q : Pair} {W : ℝ} {A1 B : Binary64} (hq : Dw 0 q W) (fA : Fin64 A1) (fB : Fin64 B) (A0 : 1 ≤ val A1) (A2 : val A1 ≤ 2)
    (B0 : 1 / 2 ^ 600 ≤ val B) (B1 : val B ≤ 1 / 2 ^ 100) (W0 : 0 ≤ W) (hW : W / (val A1 * val B) ≤ 1030) :
    Da (1 / 2 ^ 80) (pMul f (pDivN f (pDivN f q (A1, d64 0x0)) (B, d64 0x0)) (d64 0x3ff71547652b82fe, d64 0x3c7777d0ffda0d24))
      (W / (val A1 * val B) * (1 / Real.log 2)) := by
  have a0 : 0 < val A1 := by linarith only [A0]
  have b0 : 0 < val B := lt_of_lt_of_le (by positivity) B0
  set T := W / (val A1 * val B) with hT
  have T0 : 0 ≤ T := by positivity
  have eT : W / val A1 = T * val B := by rw [hT]; field_simp
  have tB : T * val B ≤ 1030 * (1 / 2 ^ 100) := mul_le_mul hW B1 b0.le (by norm_num)
  have W1 : W ≤ 1 := by
    have : W = T * val B * val A1 := by rw [← eT]; field_simp
    rw [this]
    have := mul_le_mul tB A2 a0.le (by positivity)
    exact this.trans (by norm_num)
  have c := pDivN_any f hq (single fA) (by norm_num : (1 : ℝ) ≤ 2) (by norm_num) (by rw [abs_of_pos a0]; exact le_trans (by norm_num) A0)
    (by rw [abs_of_pos a0]; exact A2) (by rw [eT, abs_of_nonneg (by positivity)]; exact tB.trans (by norm_num)) (by rw [abs_of_nonneg W0]; exact W1.trans (by norm_num))
  generalize pDivN f q (A1, d64 0x0) = c' at *
  have ce := c.err
  rw [eT, abs_of_nonneg (by positivity : 0 ≤ T * val B), abs_of_pos a0] at ce
  have ce : |val c'.1 + val c'.2 - T * val B| ≤ 1 / 2 ^ 87 * val B := by
    refine ce.trans ?_
    have h1 : (2 : ℝ) / 2 ^ 870 / val A1 ≤ 1 / 2 ^ 869 := by
      rw [div_le_iff₀ a0]
      have := mul_le_mul_of_nonneg_left A0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 869)
      exact le_trans (by norm_num) this
    have h2 : (1 : ℝ) / 2 ^ 869 ≤ 1 / 2 ^ 269 * val B := by
      have := mul_le_mul_of_nonneg_left B0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 269)
      exact le_trans (by norm_num) this
    have h3 := mul_le_mul_of_nonneg_right hW b0.le
    have h4 := mul_le_mul_of_nonneg_right (by norm_num : (6 : ℝ) / 2 ^ 100 * 1030 + 1 / 2 ^ 269 ≤ 1 / 2 ^ 87) b0.le
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 6 / 2 ^ 100)
    linarith only [h1, h2, h4, h5]
  have cs := c.self
  generalize val c'.1 + val c'.2 = C at *
  have hC : |C / val B - T| ≤ 1 / 2 ^ 87 := by
    rw [show C / val B - T = (C - T * val B) / val B by field_simp, abs_div, abs_of_pos b0, div_le_iff₀ b0]; exact ce
  have hC2 := abs_le.1 hC
  have n87 : (1 : ℝ) / 2 ^ 87 ≤ 1 := by norm_num
  have hC' : |C / val B| ≤ 1100 := by rw [abs_le]; constructor <;> linarith only [hC2.1, hC2.2, hW, T0, n87]
  have Cb : |C| ≤ 2 ^ 890 := by
    have : C = C / val B * val B := by field_simp
    rw [this, abs_mul, abs_of_pos b0]
    exact (mul_le_mul hC' B1 b0.le (by norm_num)).trans (by norm_num)
  have t := pDivN_any f cs (single fB) (by norm_num : (1 : ℝ) ≤ 1100) (by norm_num) (by rw [abs_of_pos b0]; exact le_trans (by norm_num) B0)
    (by rw [abs_of_pos b0]; exact B1.trans (by norm_num)) hC' Cb
  generalize pDivN f c' (B, d64 0x0) = t' at *
  have te := t.err
  rw [abs_of_pos b0] at te
  have te : |val t'.1 + val t'.2 - T| ≤ 1 / 2 ^ 85 := by
    have h1 : (1100 : ℝ) / 2 ^ 870 / val B ≤ 1 / 2 ^ 200 := by
      rw [div_le_iff₀ b0]
      have := mul_le_mul_of_nonneg_left B0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200)
      exact le_trans (by norm_num) this
    have := (abs_add_le _ _).trans (add_le_add te hC)
    rw [sub_add_sub_cancel] at this
    refine this.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hC' (by positivity : (0 : ℝ) ≤ 6 / 2 ^ 100)
    have h3 : (6 : ℝ) / 2 ^ 100 * 1100 + 1 / 2 ^ 200 + 1 / 2 ^ 87 ≤ 1 / 2 ^ 85 := by norm_num
    linarith only [h1, h2, h3]
  have ts := t.self
  generalize val t'.1 + val t'.2 = t1 at *
  obtain ⟨L, -⟩ := iln2P_ok
  have lp := Mathri.Real.log2_pos
  have le1 : 1 / Real.log 2 ≤ 3 / 2 := by
    have := Mathri.Real.log2_gt
    rw [div_le_iff₀ lp]
    have := Real.log_two_gt_d9
    linarith only [this]
  have i0 : 0 < 1 / Real.log 2 := by positivity
  have Le := L.err
  have Ls := L.self
  rw [abs_of_pos i0] at Le
  generalize hj : val iln2P.1 + val iln2P.2 = j at *
  have te2 := abs_le.1 te
  have n85 : (1 : ℝ) / 2 ^ 85 ≤ 1 := by norm_num
  have t1b : |t1| ≤ 1100 := by rw [abs_le]; constructor <;> linarith only [te2.1, te2.2, hW, T0, n85]
  have Le' : |j - 1 / Real.log 2| ≤ 1 / 2 ^ 103 := by
    have := mul_le_mul_of_nonneg_left le1 (by positivity : (0 : ℝ) ≤ 1 / 16 / 2 ^ 100)
    exact Le.trans (this.trans (by norm_num))
  have jb : |j| ≤ 2 := by
    have := abs_le.1 Le'
    have n : (1 : ℝ) / 2 ^ 103 ≤ 1 / 2 := by norm_num
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, le1, i0, n]
  have M := pMul_any f ts Ls (by norm_num : (1 : ℝ) ≤ 1100) (by norm_num) t1b (jb.trans (by norm_num))
  have F : |t1 * j - T * (1 / Real.log 2)| ≤ 1 / 2 ^ 85 * 2 + 1030 * (1 / 2 ^ 103) := by
    have h1 := mul_le_mul te jb (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (show |T| ≤ 1030 by rw [abs_of_nonneg T0]; exact hW) Le' (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h1 h2
    have := (abs_add_le _ _).trans (add_le_add h1 h2)
    rwa [show (t1 - T) * j + T * (j - 1 / Real.log 2) = t1 * j - T * (1 / Real.log 2) by ring] at this
  refine Da.mono (M.to F) ?_
  have h1 : |t1 * j| ≤ 1100 * 2 := by rw [abs_mul]; exact mul_le_mul t1b jb (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / 2 ^ 100)
  have h3 : (2 : ℝ) / 2 ^ 100 * (1100 * 2) + 1100 / 2 ^ 870 + (1 / 2 ^ 85 * 2 + 1030 * (1 / 2 ^ 103)) ≤ 1 / 2 ^ 80 := by norm_num
  linarith only [h2, h3]

/-- **The logistic function** of the program. -/
theorem tnZ_spec (f : Bool) {m : Pair} {A1 B : Binary64} (f0 : Fin64 m.1) (f1 : Fin64 m.2) (sh : |val m.2| ≤ |val m.1| / 2 ^ 50) (fA : Fin64 A1) (fB : Fin64 B)
    (A0 : 1 ≤ val A1) (A2 : val A1 ≤ 2) (B0 : 1 / 2 ^ 600 ≤ val B) (B1 : val B ≤ 1 / 2 ^ 100) (hW : |val m.1 + val m.2| / (val A1 * val B) ≤ 1030) :
    Fin64 (tnZT f m.1 m.2 A1 B) ∧ 0 ≤ val (tnZT f m.1 m.2 A1 B) ∧
      |val (tnZT f m.1 m.2 A1 B) - 1 / (1 + Real.exp (|val m.1 + val m.2| / (val A1 * val B)))| ≤
        7 / 2 / 2 ^ 53 * (1 / (1 + Real.exp (|val m.1 + val m.2| / (val A1 * val B)))) + 13 / 5 / 2 ^ 1074 := by
  obtain ⟨q, eq, hq⟩ := abs_m f0 f1 sh
  have a0 : 0 < val A1 := by linarith only [A0]
  have b0 : 0 < val B := lt_of_lt_of_le (by positivity) B0
  have E := texp f hq fA fB A0 A2 B0 B1 (abs_nonneg _) hW
  have T0 : 0 ≤ |val m.1 + val m.2| / (val A1 * val B) := by positivity
  have M : tnZT f m.1 m.2 A1 B = absD (scD (xp2 f (pNeg (pMul f (pDivN f (pDivN f q (A1, d64 0x0)) (B, d64 0x0)) (d64 0x3ff71547652b82fe, d64 0x3c7777d0ffda0d24)))).2.2
        ((xp2 f (pNeg (pMul f (pDivN f (pDivN f q (A1, d64 0x0)) (B, d64 0x0)) (d64 0x3ff71547652b82fe, d64 0x3c7777d0ffda0d24)))).1 +
          (xp2 f (pNeg (pMul f (pDivN f (pDivN f q (A1, d64 0x0)) (B, d64 0x0)) (d64 0x3ff71547652b82fe, d64 0x3c7777d0ffda0d24)))).2.1) /
      ((d64 0x3ff0000000000000) + scD (xp2 f (pNeg (pMul f (pDivN f (pDivN f q (A1, d64 0x0)) (B, d64 0x0)) (d64 0x3ff71547652b82fe, d64 0x3c7777d0ffda0d24)))).2.2
        ((xp2 f (pNeg (pMul f (pDivN f (pDivN f q (A1, d64 0x0)) (B, d64 0x0)) (d64 0x3ff71547652b82fe, d64 0x3c7777d0ffda0d24)))).1 +
          (xp2 f (pNeg (pMul f (pDivN f (pDivN f q (A1, d64 0x0)) (B, d64 0x0)) (d64 0x3ff71547652b82fe, d64 0x3c7777d0ffda0d24)))).2.1))) := by
    rw [← eq]; rfl
  rw [M]
  clear M eq hq
  generalize |val m.1 + val m.2| / (val A1 * val B) = T at *
  replace E := E.neg
  generalize pNeg (pMul f (pDivN f (pDivN f q (A1, d64 0x0)) (B, d64 0x0)) (d64 0x3ff71547652b82fe, d64 0x3c7777d0ffda0d24)) = r at *
  have lp := Mathri.Real.log2_pos
  have le1 : 1 / Real.log 2 ≤ 3 / 2 := by
    rw [div_le_iff₀ lp]
    have := Real.log_two_gt_d9
    linarith only [this]
  have i0 : 0 < 1 / Real.log 2 := by positivity
  have X1 : T * (1 / Real.log 2) ≤ 1545 := (mul_le_mul hW le1 i0.le (by norm_num)).trans (by norm_num)
  have X0 : 0 ≤ T * (1 / Real.log 2) := by positivity
  obtain ⟨K, hK, K0, K1, h0, h1, D⟩ := xp2_spec f E (by linarith only [X1]) (by linarith only [X0]) (by norm_num)
  have K0' : (-1900 : ℤ) < K := by
    have : (-1900 : ℝ) < K := by linarith only [K0, X1]
    exact_mod_cast this
  have K1' : K ≤ 1 := by
    have : (K : ℝ) ≤ 1 := by linarith only [K1, X0]
    exact_mod_cast this
  have eG : (2 : ℝ) ^ (-(T * (1 / Real.log 2))) = Real.exp (-T) := by
    rw [Real.rpow_def_of_pos two_pos]; congr 1; field_simp
  rw [eG] at D
  have kp : (0 : ℝ) < 2 ^ K := by positivity
  have G0 := Real.exp_pos (-T)
  have G1 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [T0])
  have gx : 1 / (1 + Real.exp T) = Real.exp (-T) / (1 + Real.exp (-T)) := by
    rw [Real.exp_neg]; have := Real.exp_pos T; field_simp; ring
  rw [gx]
  generalize Real.exp (-T) = G at *
  generalize (xp2 f r).1 = h at *
  generalize (xp2 f r).2.1 = l at *
  generalize (xp2 f r).2.2 = k at *
  -- `h + l`
  have P0 : 0 < G / 2 ^ K := by positivity
  have De := D.err
  have Ds := D.sh
  simp only at De Ds
  rw [abs_of_pos P0] at De
  have ah : |val h| = val h := abs_of_pos (by linarith only [h0])
  rw [ah] at Ds
  have Ds' := abs_le.1 Ds
  have S0 : 0 < val h + val l := by linarith only [Ds'.1, h0]
  obtain ⟨fv, -, -, rv⟩ := add_rel (a := h) (b := l) D.fh D.fl (by rw [abs_of_pos S0]; exact le_trans (by linarith only [Ds'.2, h1] : val h + val l ≤ 3) (by norm_num))
  rw [abs_of_pos S0] at rv
  generalize h + l = v at *
  have rv' := abs_le.1 rv
  have v0 : 0 < val v := by linarith only [rv'.1, S0]
  have v3 : val v ≤ 4 := by linarith only [rv'.2, Ds'.2, h1]
  have ev : |val v - G / 2 ^ K| ≤ 113 / 100 * (1 / 2 ^ 53) * (G / 2 ^ K) := by
    have := (abs_add_le _ _).trans (add_le_add rv De)
    rw [sub_add_sub_cancel] at this
    have De' := (abs_le.1 De).2
    have n : ((2 : ℝ) ^ 100 * (1 / 2 ^ 80) + 128) / 2 ^ 100 ≤ 1 / 1000 * (1 / 2 ^ 53) := by norm_num
    have n' := mul_le_mul_of_nonneg_right n P0.le
    linarith only [this, De', n', P0]
  have gk : G / 2 ^ K * 2 ^ K = G := by field_simp
  have evK : |val v * 2 ^ K - G| ≤ 113 / 100 * (1 / 2 ^ 53) * G := by
    have := mul_le_mul_of_nonneg_right ev kp.le
    rw [← abs_of_pos kp, ← abs_mul, abs_of_pos kp, sub_mul, gk, mul_assoc (113 / 100 * (1 / 2 ^ 53)), gk] at this
    exact this
  have v2 : |val v * 2 ^ K| ≤ 2 := by
    rw [abs_of_pos (mul_pos v0 kp)]; linarith only [(abs_le.1 evK).2, G1, G0]
  obtain ⟨fe, ee, -⟩ := scD_ex hK (by omega) (by omega) fv v2
  have e0 := sb_nn fe (scD_sb hK (by omega) (by omega) fv v0 v3)
  generalize scD k v = e at *
  have ee' : |val e - G| ≤ 113 / 100 * (1 / 2 ^ 53) * G + 1 / 2 ^ 1073 := by
    have := (abs_add_le _ _).trans (add_le_add ee evK)
    rw [sub_add_sub_cancel] at this
    linarith only [this]
  obtain ⟨fo, vo⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at vo
  have e2 : val e ≤ 2 := by
    have n : (1 : ℝ) / 2 ^ 1073 ≤ 1 / 100 := by norm_num
    linarith only [(abs_le.1 ee').2, G1, G0, n]
  obtain ⟨fd, -, -, rd⟩ := add_rel fo fe (by rw [vo, abs_of_pos (by linarith only [e0])]; exact le_trans (by linarith only [e2] : 1 + val e ≤ 3) (by norm_num))
  rw [vo, abs_of_pos (by linarith only [e0] : 0 < 1 + val e)] at rd
  generalize (d64 0x3ff0000000000000) + e = d at *
  obtain ⟨d0, Q⟩ := quot (h := 1 / 2 ^ 1073) G0 e0 (by positivity) rfl ee' (rd.trans (le_of_eq (by ring)))
  have Z0 : 0 < G / (1 + G) := by positivity
  have Z1 : G / (1 + G) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [G0]
  have q0 : 0 ≤ val e / val d := by positivity
  have n1 : (1 : ℝ) / 2 ^ 1073 ≤ 1 / 100 := by norm_num
  have q1 : val e / val d ≤ 2 := by linarith only [(abs_le.1 Q).2, Z1, n1, Z0]
  have fq := div_fin fe fd d0.ne' (by rw [abs_of_nonneg q0]; exact q1.trans (le_trans (by norm_num) big900))
  have vq := div_val fd fq
  have rq := round_err (val e / val d)
  rw [← vq, abs_of_nonneg q0] at rq
  have nn : 0 ≤ val (e / d) := by rw [vq]; exact roundAt_nonneg q0
  obtain ⟨g1, g2⟩ := absD_val fq
  rw [abs_of_nonneg nn] at g2
  refine ⟨g1, by rw [g2]; exact nn, ?_⟩
  rw [g2]
  have u' : u = 1 / 2 ^ 53 := by norm_num
  have e' : η = 1 / 2 / 2 ^ 1074 := by norm_num
  rw [u', e'] at rq
  have := (abs_add_le _ _).trans (add_le_add rq Q)
  rw [sub_add_sub_cancel] at this
  have n2 : (1 : ℝ) / 2 ^ 1073 = 2 / 2 ^ 1074 := by norm_num
  rw [n2] at this Q
  have t0 : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
  linarith only [this, (abs_le.1 Q).2, Z0, t0]

end Mathri.Special.BetaincInv.F64
