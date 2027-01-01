/-
The root below about `2^-60/(b + 1)` (`tiny_ok`): `log2 x = R - log2 l`.
-/
module

public import Mathri.Special.BetaincInv.F64.Asm
import Mathri.Special.BetaincInv.TinyL
import Mathri.Special.BetaincInv.F64.PreF
import Mathri.Special.BetaincInv.F64.ResF
import Mathri.Special.BetaincInv.F64.Dif
import Mathri.Special.BetaincInv.F64.Enc
import Mathri.Special.BetaincInv.F64.Side
import Mathri.Special.BetaincReg.F64.LogExp
import Mathri.Special.BetaincReg.F64.KerS
import Mathri.Real.Log2
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.GammaInc.F64 Mathri.Special.BetaincInv

private theorem c60 : Fin64 (d64 0xc04e000000000000) ∧ val (d64 0xc04e000000000000) = -60 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0xc04e000000000000) (q := -60) (by decide +kernel)
  exact ⟨f, by push_cast at v; exact v⟩

private theorem c1080 : Fin64 (d64 0xc090e00000000000) ∧ val (d64 0xc090e00000000000) = -1080 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0xc090e00000000000) (q := -1080) (by decide +kernel)
  exact ⟨f, by push_cast at v; exact v⟩

/-- The head of a pair. -/
private theorem hd_near {p : Pair} {E X : ℝ} (h : Da E p X) : |val p.1 - X| ≤ E + |val p.1| / 2 ^ 50 := by
  have a := abs_sub (val p.1 + val p.2 - X) (val p.2)
  rw [show val p.1 + val p.2 - X - val p.2 = val p.1 - X by ring] at a
  linarith only [a, h.err, h.sh]

/-- `2^u` near 1. -/
private theorem two_near {u : ℝ} (h : |u| ≤ 1 / 2 ^ 57) : |(2 : ℝ) ^ u - 1| ≤ 1 / 2 ^ 57 := by
  have L0 := Real.log_pos one_lt_two
  have L2 := Mathri.Real.log2_lt
  have a : |Real.log 2 * u| ≤ 7 / 10 * (1 / 2 ^ 57) := by
    rw [abs_mul, abs_of_pos L0]; exact mul_le_mul (by linarith only [L2]) h (abs_nonneg _) (by norm_num)
  rw [Real.rpow_def_of_pos two_pos]
  have b := Real.abs_exp_sub_one_sub_id_le (a.trans (by norm_num))
  have c : (Real.log 2 * u) ^ 2 ≤ 1 / 2 ^ 57 * (1 / 2 ^ 57) := by
    rw [← sq_abs, sq]; exact mul_le_mul (by linarith only [a]) (by linarith only [a]) (abs_nonneg _) (by positivity)
  have d := abs_add_le (Real.exp (Real.log 2 * u) - 1 - Real.log 2 * u) (Real.log 2 * u)
  rw [sub_add_cancel] at d
  linarith only [a, b, c, d]

/-- The program from the logarithm `p` on. -/
private noncomputable def powZ (f : Bool) (p : Pair) : Binary64 :=
  let u := decide (p.1 < d64 0xc090e00000000000)
  let r := xp2 f (if u = true then d64 0xc090e00000000000 else p.1, if u = true then d64 0x0 else p.2)
  if u = true then d64 0x0 else scD r.2.2 (r.1 + r.2.1)

/-- **The tiny root.** -/
theorem tiny_ok (f : Bool) {a b ph pl qh ql : Binary64} {P x y : ℝ} (G : Giv a b ph pl qh ql P x y) (a1 : val a ≤ 1) (R0 R1 l0 l1 : Binary64)
    (hp : preT f a b ph pl qh ql = (R0, R1, l0, l1, ())) (hc : decide (R0 < d64 0xc04e000000000000) = true) : SideOk (tinyT f R0 R1 l0 l1) y ∧ y < 1 / 2 := by
  have A0 := G.dom.a0
  have B0 := G.dom.b0
  obtain ⟨a0, b0, b91, ab, mx, k100⟩ := G.dom.small a1
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) G.pq.p0
  have hpr := pre_ok f G.fa G.fb a0 a1 b0 b91 ab mx G.pq
  rw [hp] at hpr
  obtain ⟨n, n8, nl, X1, hdR, S4, dl, nL⟩ := hpr
  dsimp only at hdR dl nL
  have n9 : (n : ℝ) ≤ 8 := by exact_mod_cast nl
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have RT := fun {T : ℝ} => root_tiny (T := T) A0 a1 B0 P0 G.rt n n8
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 / (val a + val b) := ⟨_, rfl⟩
  rw [← hκ] at hdR k100
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = Real.logb 2 (P * prS (val a) (val b) n) / val a := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = smL (val b + n) (val a) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = val b + n + (val a - 1) / 2 := ⟨_, rfl⟩
  rw [← hl] at dl
  simp only [← hq, ← hS, ← hl] at hdR S4 RT
  have l7 : 15 / 2 ≤ l := by rw [hl]; linarith only [n8, A0]
  have lp : 0 < l := by linarith only [l7]
  have l92 : l ≤ 2 ^ 92 := by rw [hl]; norm_num at b91 ⊢; linarith only [b91, n9, a1]
  have q0 := abs_nonneg q
  have q1 : |q| ≤ 1200 * 2 ^ 330 := by
    have ia : 1 / val a ≤ 2 ^ 330 := by rw [div_le_iff₀ A0]; have := mul_le_mul_of_nonneg_left a0 (by positivity : (0 : ℝ) ≤ 2 ^ 330); refine le_trans (by norm_num) this
    rw [hq, abs_div, abs_of_pos A0, div_eq_mul_one_div]
    exact mul_le_mul X1 ia (by positivity) (by norm_num)
  obtain ⟨ER, hER⟩ : ∃ ER, ER = 17 / 10 / 2 ^ 53 + 1 / 2 ^ 58 + 1 / 2 ^ 152 * κ + (1 / 2 ^ 64 + 1 / 2 ^ 78) * |q| := ⟨_, rfl⟩
  rw [← hER] at hdR
  have ER1 : ER ≤ 3732 / 1000 / 2 ^ 53 + (1 / 2 ^ 64 + 1 / 2 ^ 78) * |q| := by rw [hER]; norm_num at k100 ⊢; linarith only [k100]
  -- `log2 l`
  have s1 : s300 false = 1 := rfl
  obtain ⟨dL, lL⟩ := lg300_spec f false (p := (l0, l1)) (k := 16) (X := l) (by rw [s1, mul_one]; exact dl) nL lp
    (by rw [s1, mul_one]; exact ⟨by rw [abs_of_pos lp]; exact le_trans (by norm_num) l7, by rw [abs_of_pos lp]; exact l92.trans (by norm_num)⟩) (by norm_num)
  have L9 : 0 ≤ Real.logb 2 l ∧ Real.logb 2 l ≤ 92 := by
    refine ⟨Real.logb_nonneg one_lt_two (by linarith only [l7]), ?_⟩
    have := Real.logb_le_logb_of_le one_lt_two lp l92
    rwa [← Real.rpow_natCast, Real.logb_rpow two_pos (by norm_num), show ((92 : ℕ) : ℝ) = 92 by norm_num] at this
  have dL' : Da (1 / 2 ^ 90) (m300 false (lg2 f (l0, l1))) (Real.logb 2 l) := by
    refine Da.mono dL ?_
    rw [abs_of_nonneg L9.1]; simp only [Bool.false_eq_true, ite_false]; norm_num; linarith only [L9.2]
  -- the sum
  obtain ⟨T, hT⟩ : ∃ T, T = q - S - Real.logb 2 l := ⟨_, rfl⟩
  have big : (1200 : ℝ) * 2 ^ 330 * 2 + 200 ≤ 2 ^ 899 := by norm_num
  have qS : |q - S| ≤ |q| + 4 := (abs_sub _ _).trans (by linarith only [S4])
  obtain ⟨dr, -⟩ := Da.add hdR dL'.neg (by linarith only [ER1, q1, qS, big, q0]) (by rw [abs_neg, abs_of_nonneg L9.1]; linarith only [L9.2, show (93 : ℝ) ≤ 2 ^ 899 by norm_num])
  rw [abs_neg, abs_of_nonneg L9.1, show q - S + -Real.logb 2 l = T by rw [hT]; ring] at dr
  have dr' : Da (3735 / 1000 / 2 ^ 53 + (1 / 2 ^ 64 + 1 / 2 ^ 77) * |q|) (pAd2 (R0, R1) (pNeg (m300 false (lg2 f (l0, l1))))) T := by
    refine Da.mono dr ?_
    norm_num at ER1 ⊢; linarith only [ER1, qS, L9.2, q0]
  have qT : |q| ≤ |T| + 96 := by
    have h1 := abs_add_three T (Real.logb 2 l) S
    rw [show T + Real.logb 2 l + S = q by rw [hT]; ring, abs_of_nonneg L9.1] at h1
    linarith only [h1, L9.2, S4]
  -- the test
  have h60 : q - S ≤ -5995 / 100 := by
    have i := (lt_iff hdR.fh c60.1).1 (of_decide_eq_true hc)
    rw [c60.2] at i
    simp only at i
    have j := abs_le.1 (hd_near hdR)
    simp only at j
    rw [abs_of_neg (by linarith only [i] : val R0 < 0)] at j
    have k : |q| ≤ -(q - S) + 8 := by
      have h1 := abs_sub_abs_le_abs_sub q S
      rcases le_total 0 (q - S) with c | c
      · exfalso
        rw [abs_of_nonneg c] at h1
        norm_num at ER1 j; linarith only [i, j.1, c, h1, S4, ER1]
      · rw [abs_of_nonpos c] at h1; linarith only [h1, S4]
    norm_num at ER1 j ⊢; linarith only [i, j.1, j.2, k, ER1]
  obtain ⟨x5, x6⟩ := RT hT (by rw [hT]; linarith only [h60])
  have T0 : T ≤ -599 / 10 := by rw [hT]; linarith only [h60, L9.1]
  obtain ⟨x0, x1, -⟩ := G.rt
  have ny := abs_le.1 G.nx.1
  have y0 : 0 < y := by linarith only [ny.1, x0]
  have y1 : y < 1 / 2 := by norm_num at x6 ny; linarith only [ny.2, x6]
  refine ⟨?_, y1⟩
  rw [abs_of_neg (show T < 0 by linarith only [T0])] at qT
  -- `x` from `2^T`
  have V0 := Real.rpow_pos_of_pos two_pos T
  have xT : |x - (2 : ℝ) ^ T| ≤ 1 / 2 ^ 57 * (2 : ℝ) ^ T := by
    have e : x = (2 : ℝ) ^ T * (2 : ℝ) ^ (Real.logb 2 x - T) := by rw [← Real.rpow_add two_pos, add_sub_cancel, Real.rpow_logb two_pos (by norm_num) x0]
    have t := two_near x5
    rw [show x - (2 : ℝ) ^ T = (2 : ℝ) ^ T * ((2 : ℝ) ^ (Real.logb 2 x - T) - 1) by rw [mul_sub, ← e, mul_one], abs_mul, abs_of_pos V0, mul_comm]
    exact mul_le_mul_of_nonneg_right t V0.le
  have yT : |y - (2 : ℝ) ^ T| ≤ 1 / 2 ^ 56 * (2 : ℝ) ^ T := by
    have a := abs_sub_le y x ((2 : ℝ) ^ T)
    have b := (abs_le.1 xT).2
    linarith only [a, xT, b, G.nx.1, V0]
  have yT' := abs_le.1 yT
  have um := ulp64_ge_min y
  have uy : 1 / 2 ^ 53 * y ≤ ulp y := by
    have := ulp_ge y
    rw [abs_of_pos y0] at this
    exact le_trans (le_of_eq (by norm_num)) this
  have fin : ∀ {o : Binary64}, Fin64 o → signBit o = false → |val o - y| ≤ 15 / 2 * ulp y → SideOk o y := fun {o} h1 h2 h3 => by
    have u1 : ulp y ≤ 1 / 100 := (ulp_le_of_lt y0.ne' (E := 0) (by norm_num) (by rw [abs_of_pos y0, zpow_zero]; linarith only [y1])).trans (by norm_num)
    exact ⟨h1, h2, by linarith only [(abs_le.1 h3).2, u1, y1], h3.trans (by linarith only [ulp_pos64 y]), fun _ => h3⟩
  show SideOk (powZ f (pAd2 (R0, R1) (pNeg (m300 false (lg2 f (l0, l1)))))) y
  generalize pAd2 (R0, R1) (pNeg (m300 false (lg2 f (l0, l1)))) = p at *
  have hn := hd_near dr'
  unfold powZ
  dsimp only
  by_cases c : decide (p.1 < d64 0xc090e00000000000) = true
  · -- it is 0
    rw [ite_eq_left c]
    have i := (lt_iff dr'.fh c1080.1).1 (of_decide_eq_true c)
    rw [c1080.2] at i
    rw [abs_of_neg (show val p.1 < 0 by linarith only [i])] at hn
    have hn := abs_le.1 hn
    have T9 : T ≤ -1079 := by norm_num at hn; linarith only [hn.1, hn.2, i, qT, T0]
    obtain ⟨z1, z2⟩ := zero_num
    refine fin z1 (by decide) ?_
    have v : (2 : ℝ) ^ T ≤ 1 / 16 * 2 ^ (-1074 : ℤ) := by
      have := Real.rpow_le_rpow_of_exponent_le one_le_two T9
      refine this.trans ?_
      rw [show (-1079 : ℝ) = ((-1079 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, show (1 : ℝ) / 16 = 2 ^ (-4 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    rw [z2, zero_sub, abs_neg, abs_of_pos y0]
    generalize (2 : ℝ) ^ (-1074 : ℤ) = η at v um
    linarith only [yT'.2, v, um, V0]
  · -- `2^T`
    have c := Bool.eq_false_iff.2 c
    rw [c]
    simp only [Bool.false_eq_true, ite_false]
    have c := of_decide_eq_false c
    rw [lt_iff dr'.fh c1080.1, c1080.2, not_lt] at c
    have T8 : -1081 ≤ T := by
      rcases le_total 0 (val p.1) with h | h
      · rw [abs_of_nonneg h] at hn
        have hn := abs_le.1 hn
        linarith only [hn.1, hn.2, h, qT, T0]
      · rw [abs_of_nonpos h] at hn
        have hn := abs_le.1 hn
        linarith only [hn.1, hn.2, h, c, qT, T0]
    have E2 : 3735 / 1000 / 2 ^ 53 + (1 / 2 ^ 64 + 1 / 2 ^ 77) * |q| ≤ 4312 / 1000 / (2 : ℝ) ^ 53 := by linarith only [qT, T8]
    obtain ⟨K, k1, k2, k3, k4, k5, D⟩ := xp2_spec f (Da.mono dr' E2) (by linarith only [T8]) (by linarith only [T0]) (by norm_num)
    have K0 : -1083 ≤ K := by have : ((-1083 : ℤ) : ℝ) ≤ K := by push_cast; linarith only [k2, T8]
                              exact_mod_cast this
    have K1 : K ≤ -58 := by have : (K : ℝ) ≤ ((-58 : ℤ) : ℝ) := by push_cast; linarith only [k3, T0]
                            exact_mod_cast this
    show SideOk (scD (xp2 f p).2.2 ((xp2 f p).1 + (xp2 f p).2.1)) y
    generalize xp2 f p = r at *
    have P2 : (0 : ℝ) < 2 ^ K := by positivity
    obtain ⟨W, hW⟩ : ∃ W, W = (2 : ℝ) ^ T / 2 ^ K := ⟨_, rfl⟩
    have W0 : 0 < W := by rw [hW]; positivity
    have er := D.err
    have sh := D.sh
    rw [← hW, abs_of_pos W0] at er
    dsimp only at er sh
    rw [abs_of_pos (by linarith only [k4] : 0 < val r.1)] at sh
    have sh' := abs_le.1 sh
    have er' : |val r.1 + val r.2.1 - W| ≤ 4313 / 1000 / 2 ^ 53 * W := er.trans (mul_le_mul_of_nonneg_right (by norm_num) W0.le)
    have er2 := abs_le.1 er'
    have s0 : 0 < val r.1 + val r.2.1 := by linarith only [sh'.1, k4]
    obtain ⟨fv, -, dv⟩ := op_add D.fh D.fl (by rw [abs_of_pos s0]; exact le_trans (by linarith only [sh'.2, k5] : _ ≤ (2 : ℝ) ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    rw [abs_of_pos s0] at dv
    have t10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90 * W := by
      have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90 * (1 / 4) := by norm_num
      linarith only [this, er2.2, sh'.1, k4, W0]
    have dv' : |val (r.1 + r.2.1) - W| ≤ 5315 / 1000 / 2 ^ 53 * W := by
      have i := abs_sub_le (val (r.1 + r.2.1)) (val r.1 + val r.2.1) W
      linarith only [i, dv, er', er2.2, t10, W0]
    have dv2 := abs_le.1 dv'
    have W2 : W ≤ 3 := by linarith only [er2.1, sh'.2, k5, W0]
    have W3 : 1 / 4 ≤ W := by linarith only [er2.2, sh'.1, k4, W0]
    have v0 : 0 < val (r.1 + r.2.1) := by linarith only [dv2.1, W0]
    have v4 : val (r.1 + r.2.1) ≤ 4 := by linarith only [dv2.2, W2]
    obtain ⟨g1, -, g3, -⟩ := scD_gen k1 (by omega) (by omega) fv (.inl ⟨by rw [abs_of_pos v0]; exact le_trans v4 (by norm_num), by omega⟩)
    refine fin g1 (scD_sb k1 (by omega) (by omega) fv v0 v4) ?_
    have WT : W * 2 ^ K = (2 : ℝ) ^ T := by rw [hW, div_mul_cancel₀ _ P2.ne']
    have e1 : |val (r.1 + r.2.1) * 2 ^ K - (2 : ℝ) ^ T| ≤ 5315 / 1000 / 2 ^ 53 * (2 : ℝ) ^ T := by
      rw [← WT, ← sub_mul, abs_mul, abs_of_pos P2, ← mul_assoc]; exact mul_le_mul_of_nonneg_right dv' P2.le
    have t73 : (1 : ℝ) / 2 ^ 1073 = 2 * 2 ^ (-1074 : ℤ) := by
      rw [show (1 : ℝ) / 2 ^ 1073 = 2 ^ (-1073 : ℤ) by rw [zpow_neg, one_div]; norm_cast, show (2 : ℝ) * 2 ^ (-1074 : ℤ) = 2 ^ (1 : ℤ) * 2 ^ (-1074 : ℤ) by rw [zpow_one], ← zpow_add₀ two_ne_zero]; norm_num
    rw [t73] at g3
    have i := abs_sub_le (val (scD r.2.2 (r.1 + r.2.1))) (val (r.1 + r.2.1) * 2 ^ K) ((2 : ℝ) ^ T)
    have j := abs_sub_le (val (scD r.2.2 (r.1 + r.2.1))) ((2 : ℝ) ^ T) y
    rw [abs_sub_comm ((2 : ℝ) ^ T) y] at j
    linarith only [i, j, g3, e1, yT, yT'.1, um, uy, V0, y0]

end Mathri.Special.BetaincInv.F64
