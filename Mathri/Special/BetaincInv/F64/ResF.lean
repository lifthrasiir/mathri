/-
The residual of the logarithmic form against the logarithms of the target and of `I` (`res_ok`).
-/
module

public import Mathri.Special.BetaincInv.F64.Asm
public import Mathri.Special.BetaincInv.SReal
import Mathri.Special.BetaincInv.LogR
import Mathri.Special.BetaincInv.F64.PreF
import Mathri.Special.BetaincInv.F64.LresOk
import Mathri.Special.BetaincInv.LogForm
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.GammaInc.F64 Mathri.Special.BetaincInv

/-- The domain where `a ≤ 1`. -/
theorem IDom.small {a b : ℝ} (h : IDom a b) (a1 : a ≤ 1) :
    1 / 2 ^ 330 ≤ a ∧ 1 / 2 ^ 330 ≤ b ∧ b ≤ 2 ^ 91 ∧ 1 / 2 ^ 422 ≤ a * b ∧ (1 / 2 ^ 100 ≤ a ∨ 1 / 2 ^ 100 ≤ b) ∧ 1 / (a + b) ≤ 2 ^ 100 := by
  have a0 := h.a0
  have b0 := h.b0
  obtain ⟨m, hm⟩ : ∃ m, m = max a b := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = min a b := ⟨_, rfl⟩
  have mx := h.mx; have mn := h.mn
  have b91 : b ≤ 2 ^ 91 := (le_max_right _ _).trans (h.h8 (lt_of_le_of_lt (min_le_left _ _) (by linarith only [a1])))
  rw [← hm] at mx mn; rw [← hn] at mn
  have na : n ≤ a := hn ▸ min_le_left _ _
  have nb : n ≤ b := hn ▸ min_le_right _ _
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) mx
  have q0 : 1 / 2 ^ 100 ≤ min m 1 := le_min mx (by norm_num)
  have q1 : min m 1 ≤ m := min_le_left _ _
  have n1 : 1 / 2 ^ 330 ≤ n := by
    refine le_trans ?_ mn
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) q0 2)
  have mn' : m * n = a * b := by rw [hm, hn, max_mul_min]
  refine ⟨n1.trans na, n1.trans nb, b91, ?_, le_max_iff.1 (hm ▸ mx), ?_⟩
  · rw [← mn']
    have k := mul_le_mul (q0.trans q1) mn (by positivity) m0.le
    refine le_trans ?_ k
    have := pow_le_pow_left₀ (by positivity) q0 2
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left this (by positivity))
  · have : m ≤ a + b := by rw [hm]; exact max_le (by linarith only [b0]) (by linarith only [a0])
    rw [div_le_iff₀ (by linarith only [a0, b0])]
    have := mul_le_mul_of_nonneg_left (mx.trans this) (by positivity : (0 : ℝ) ≤ 2 ^ 100)
    exact le_trans (by norm_num) this

/-- The errors in one, in units of `2^-53`: `s` for the constants, `U` for the series. -/
private theorem err_sum {R L ER U d q κ' : ℝ} (L1 : 6931 / 10000 < L) (L2 : L < 6932 / 10000) (κ0 : 0 ≤ κ')
    (hE : ER = 17 / 10 / 2 ^ 53 + 1 / 2 ^ 58 + 1 / 2 ^ 152 * κ' + (1 / 2 ^ 64 + 1 / 2 ^ 78) * q) (q0 : 0 ≤ q) (hq : q ≤ |d| + 1214)
    (h : |R - L * d| ≤ (1 + 1 / 2 ^ 40) * (L * ER) + (1 + 1 / 2 ^ 20) * U / 2 ^ 53 + 1 / 2 ^ 58 + 1 / 2 ^ 50 * |d|) :
    |R - L * d| ≤ ((166 / 100 + 1 / 2 ^ 99 * κ') / 2 ^ 53 + (1 + 1 / 2 ^ 20) * U / 2 ^ 53) + 1 / 2 ^ 48 * |L * d| := by
  have L0 : 0 < L := by linarith only [L1]
  have E1 : ER ≤ 17 / 10 / 2 ^ 53 + 1 / 2 ^ 58 + 1 / 2 ^ 152 * κ' + (1 / 2 ^ 64 + 1 / 2 ^ 78) * (|d| + 1214) := by rw [hE]; linarith only [hq]
  have d0 := abs_nonneg d
  have E2 := mul_le_mul L2.le E1 (by rw [hE]; positivity) (by norm_num)
  have ld : 69 / 100 * |d| ≤ |L * d| := by rw [abs_mul, abs_of_pos L0]; exact mul_le_mul_of_nonneg_right (by linarith only [L1]) d0
  linarith only [h, E2, ld, d0, κ0]

/-- The residual `R` stands for `u`, `a u` the difference of the logarithms, and `g` for `jr`. The error is `E` and what is `2^-48` of `u`;
`E` times the factor to the root is at most `6.75/2^53`. -/
def ResOk (a b P z : ℝ) (R g : Binary64) : Prop := ∃ u E, Fin64 R ∧ Fin64 g ∧ |val g - jr a b z| ≤ 1 / 2 ^ 45 ∧
  a * u = Real.log P - Real.log (betainc a b z) ∧ |val R - u| ≤ E + 1 / 2 ^ 48 * |u| ∧ 0 ≤ E ∧ qr a b z * (1 - z) * E ≤ 675 / 100 / 2 ^ 53 ∧ |u| ≤ 2 ^ 500

theorem res_ok (f : Bool) {a b ph pl qh ql z R0 R1 l0 l1 : Binary64} {P x y : ℝ} (G : Giv a b ph pl qh ql P x y) (fz : Fin64 z) (z0 : 0 < val z) (z1 : val z ≤ 1 / 2)
    (a1 : val a ≤ 1) (hr : val z * (val a + val b) ≤ 1 + 1 / 2 ^ 30) (hp : preT f a b ph pl qh ql = (R0, R1, l0, l1, ())) :
    ResOk (val a) (val b) P (val z) (lresT f a b z R0 R1 l0 l1).1 (lresT f a b z R0 R1 l0 l1).2.1 := by
  have A0 := G.dom.a0
  have B0 := G.dom.b0
  obtain ⟨a0, b0, b91, ab, mx, k100⟩ := G.dom.small a1
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) G.pq.p0
  have hz1 : val z < 1 := by linarith only [z1]
  have hpr := pre_ok f G.fa G.fb a0 a1 b0 b91 ab mx G.pq
  rw [hp] at hpr
  obtain ⟨n, n8, nl, X1, hdR, S4, dl, -⟩ := hpr
  dsimp only at hdR dl
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = 1 / (val a + val b) := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ' := by rw [hκ']; positivity
  rw [← hκ'] at hdR k100
  obtain ⟨q, hq⟩ : ∃ q, q = Real.logb 2 (P * prS (val a) (val b) n) / val a := ⟨_, rfl⟩
  rw [← hq] at hdR
  have q1 : |q| ≤ 1200 * 2 ^ 330 := by
    have ia : 1 / val a ≤ 2 ^ 330 := by rw [div_le_iff₀ A0]; have := mul_le_mul_of_nonneg_left a0 (by positivity : (0 : ℝ) ≤ 2 ^ 330); refine le_trans (by norm_num) this
    rw [hq, abs_div, abs_of_pos A0, div_eq_mul_one_div]
    exact mul_le_mul X1 ia (by positivity) (by norm_num)
  obtain ⟨ER, hER⟩ : ∃ ER, ER = 17 / 10 / 2 ^ 53 + 1 / 2 ^ 58 + 1 / 2 ^ 152 * κ' + (1 / 2 ^ 64 + 1 / 2 ^ 78) * |q| := ⟨_, rfl⟩
  rw [← hER] at hdR
  have big : (1200 : ℝ) * 2 ^ 330 + 2 ^ 100 + 10 ≤ 2 ^ 500 := by norm_num
  have n9 : (n : ℝ) ≤ 8 := by exact_mod_cast nl
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have S := lres_ok f (x := z) G.fa G.fb fz a0 a1 B0 (b91.trans (by norm_num)) z0 z1 hr hdR ((abs_sub _ _).trans (by linarith only [q1, S4, big, show (0 : ℝ) < 2 ^ 100 by positivity]))
    (by rw [hER]; linarith only [q1, k100, big, κ0, abs_nonneg q]) dl (by linarith only [n8, A0]) (by linarith only [b91, n9, a1, show (2 : ℝ) ^ 91 + 8 ≤ 2 ^ 100 by norm_num])
  obtain ⟨g1, g4, lx, lj, g5, g2⟩ := S
  obtain ⟨R, hR⟩ : ∃ R, R = val (lresT f a b z R0 R1 l0 l1).1 := ⟨_, rfl⟩
  rw [← hR] at g2
  obtain ⟨d, hd⟩ : ∃ d, d = dR (val a) (val b) (val z) (val b + n + (val a - 1) / 2) (q - smL (val b + n) (val a)) := ⟨_, rfl⟩
  rw [← hd] at g2
  -- `a d log 2` is the difference of the logarithms
  have L0 := Mathri.Real.log2_pos
  have L1 := Mathri.Real.log2_gt
  have L2 := Mathri.Real.log2_lt
  have pn := prS_pos A0 B0 n
  have j0 : 0 < jr (val a) (val b) (val z) := div_pos (betainc_pos A0 B0 z0 hz1.le) (tT_pos A0 B0 z0)
  have li := log_inc A0 B0 z0 hz1 n (by linarith only [n8])
  have td : val a * (Real.log 2 * d) = Real.log P - Real.log (betainc (val a) (val b) (val z)) := by
    have e1 : val a * (Real.log 2 * q) = Real.log P + Real.log (prS (val a) (val b) n) := by
      rw [hq, ← Real.log_mul P0.ne' pn.ne', Real.logb]; field_simp
    have e2 : val a * (Real.log 2 * (Real.logb 2 (jr (val a) (val b) (val z)) / val a)) = Real.log (jr (val a) (val b) (val z)) := by rw [Real.logb]; field_simp
    rw [li, hd]; unfold dR
    linear_combination e1 - e2
  have qd : |q| ≤ |d| + 1214 := by
    have h1 := abs_add_three d (Real.logb 2 ((val b + n + (val a - 1) / 2) * val z)) (Real.logb 2 (jr (val a) (val b) (val z)) / val a)
    have h2 := abs_add_le (d + Real.logb 2 ((val b + n + (val a - 1) / 2) * val z) + Real.logb 2 (jr (val a) (val b) (val z)) / val a) (smL (val b + n) (val a))
    rw [show d + Real.logb 2 ((val b + n + (val a - 1) / 2) * val z) + Real.logb 2 (jr (val a) (val b) (val z)) / val a + smL (val b + n) (val a) = q by
      rw [hd]; unfold dR; ring] at h2
    linarith only [h1, h2, lx, lj, S4]
  obtain ⟨U, hU⟩ : ∃ U, U = |1 - val b| * val z * sE (val b) / jr (val a) (val b) (val z) := ⟨_, rfl⟩
  rw [← hU] at g2
  obtain ⟨sE0, sE1⟩ := sE_bd (val b)
  have g3 := err_sum L1 L2 κ0 hER (abs_nonneg q) qd g2
  -- the factor
  obtain ⟨s, hs⟩ : ∃ s, s = (167 / 100 + (1 + 1 / 2 ^ 20) / 2 ^ 99 * κ') / 2 ^ 53 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (1 + 1 / 2 ^ 19) * sE (val b) / 2 ^ 53 := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have e0 : 0 ≤ e := by rw [he]; positivity
  have eU : |1 - val b| * val z * e / jr (val a) (val b) (val z) = (1 + 1 / 2 ^ 19) * U / 2 ^ 53 := by rw [he, hU]; ring
  have U0 : 0 ≤ U := by rw [hU]; positivity
  have fac := fac_le A0 B0 z0 hz1 z1 (hr.trans (by norm_num)) s0 e0
  refine ⟨Real.log 2 * d, s + |1 - val b| * val z * e / jr (val a) (val b) (val z), g1, g4, g5, td, ?_, by positivity, ?_, ?_⟩
  · rw [hR] at g3
    refine g3.trans (add_le_add ?_ le_rfl)
    rw [eU, hs]; linarith only [U0, κ0]
  · refine fac.trans ?_
    split_ifs with c
    · rw [sE_le c] at he
      rw [hs, he]; linarith only [k100, show (1 + 1 / 2 ^ 20) / (2 : ℝ) ^ 99 * 2 ^ 100 = 2 * (1 + 1 / 2 ^ 20) by norm_num, mul_le_mul_of_nonneg_left k100 (by positivity : (0 : ℝ) ≤ (1 + 1 / 2 ^ 20) / 2 ^ 99)]
    · rw [not_le] at c
      rw [sE_gt c] at he
      have : κ' ≤ 1 := by rw [hκ', div_le_one (by linarith only [A0, c])]; linarith only [A0, c]
      rw [hs, he]; linarith only [this]
  · have l5 : |Real.logb 2 (jr (val a) (val b) (val z)) / val a| ≤ 10 := lj
    have dq : |d| ≤ |q| + 1214 := by
      have h1 := abs_add_three (q - smL (val b + n) (val a)) (-Real.logb 2 ((val b + n + (val a - 1) / 2) * val z)) (-(Real.logb 2 (jr (val a) (val b) (val z)) / val a))
      have h2 := abs_sub q (smL (val b + n) (val a))
      rw [abs_neg, abs_neg, show q - smL (val b + n) (val a) + -Real.logb 2 ((val b + n + (val a - 1) / 2) * val z) + -(Real.logb 2 (jr (val a) (val b) (val z)) / val a) = d by
        rw [hd]; unfold dR; ring] at h1
      linarith only [h1, h2, lx, l5, S4]
    rw [abs_mul, abs_of_pos L0]
    have := mul_le_mul L2.le dq (abs_nonneg _) (by norm_num)
    linarith only [this, q1, big, show (0 : ℝ) < 2 ^ 100 by positivity, show (1214 : ℝ) ≤ 2 ^ 100 by norm_num]

end Mathri.Special.BetaincInv.F64
