/-
The residual of the logarithmic form (`lres_ok`): `lresT` is `R - log2(l x) - log2(jr)/a` in natural units, to the error of the series, and `1 + g` is near `jr`.
-/
module

public import Mathri.Special.BetaincInv.F64.LresG
import Mathri.Special.BetaincInv.F64.LgpR
import Mathri.Special.BetaincInv.F64.Pow2
import Mathri.Special.BetaincInv.LogForm
import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.Special.BetaincReg.F64.DWDiv
import Mathri.Special.BetaincReg.F64.KerS
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.GammaInc.F64 Mathri.Special.BetaincInv

/-- `1 + N` against `jr`. -/
theorem jr_near {a b x N : ℝ} {T : Binary64} (a0 : 0 < a) (b0 : 0 < b) (x0 : 0 < x) (x1 : x ≤ 1 / 2) (hr : x * (a + b) ≤ 1 + 1 / 2 ^ 30) (hT : SerT a b x T)
    (hN : |N - a * ((1 - b) * x * (1 / (1 + a) + (2 - b) * x * (1 / (4 + 2 * a) + val T)))| ≤ a * (1 / 2 ^ 80) + 1 / 2 ^ 860) :
    |1 + N - jr a b x| ≤ a * (|1 - b| * x * sE b / 2 ^ 53 + 1 / 2 ^ 60) + 1 / 2 ^ 860 := by
  obtain ⟨-, Y, -, -, h2, M, hM, h3⟩ := hT
  obtain ⟨t1, t2⟩ := ser_tail a0 b0 x0 (hr.trans (by norm_num))
  have jb := jr_le2 a0 b0 x0 (x1.trans (by norm_num))
  have t : |jr a b x - a * ib a b x M| ≤ a * (1 / 2 ^ 62) * jr a b x := by
    rcases hM with rfl | ⟨rfl, h⟩
    · exact t1 (x1.trans (by norm_num))
    · exact t2 (h.trans (by norm_num))
  rw [← h3] at t
  have e : 1 + N - jr a b x = (N - a * ((1 - b) * x * (1 / (1 + a) + (2 - b) * x * (1 / (4 + 2 * a) + val T)))) +
      a * ((1 - b) * x * ((2 - b) * x * (val T - Y))) - (jr a b x - a * (1 / a + (1 - b) * x * (1 / (a + 1) + (2 - b) * x * (1 / (4 + 2 * a) + Y)))) := by
    rw [add_comm a 1]; field_simp; ring
  have m : |a * ((1 - b) * x * ((2 - b) * x * (val T - Y)))| ≤ a * (|1 - b| * x * sE b / 2 ^ 53) := by
    rw [abs_mul, abs_of_pos a0, abs_mul, abs_mul (1 - b), abs_of_pos x0, abs_mul ((2 - b) * x)]
    refine mul_le_mul_of_nonneg_left ?_ a0.le
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have t' : a * (1 / 2 ^ 62) * jr a b x ≤ a * (1 / 2 ^ 62) * (2048 / 1023) := mul_le_mul_of_nonneg_left jb (by positivity)
  rw [e]
  have s1 := abs_sub (N - a * ((1 - b) * x * (1 / (1 + a) + (2 - b) * x * (1 / (4 + 2 * a) + val T))) + a * ((1 - b) * x * ((2 - b) * x * (val T - Y))))
    (jr a b x - a * (1 / a + (1 - b) * x * (1 / (a + 1) + (2 - b) * x * (1 / (4 + 2 * a) + Y))))
  have s2 := abs_add_le (N - a * ((1 - b) * x * (1 / (1 + a) + (2 - b) * x * (1 / (4 + 2 * a) + val T)))) (a * ((1 - b) * x * ((2 - b) * x * (val T - Y))))
  linarith only [s1, s2, hN, m, t, t', a0]

/-- Logarithms of near numbers. -/
theorem log_near {A B δ : ℝ} (hB : 1 / 2 ≤ B) (h : |A - B| ≤ δ) (hδ : δ ≤ 1 / 2 ^ 48) : |Real.log A - Real.log B| ≤ δ / B * (1 + 1 / 2 ^ 40) := by
  have h' := abs_le.1 h
  have δ0 := (abs_nonneg _).trans h
  have B0 : 0 < B := by linarith only [hB]
  have A0 : 0 < A := by linarith only [h'.1, hB, hδ]
  have hA : B ≤ (1 + 1 / 2 ^ 40) * A := by linarith only [h'.1, hB, hδ]
  have k : ∀ {P Q : ℝ}, 0 < P → 0 < Q → P - Q ≤ δ → Real.log P - Real.log Q ≤ δ / Q := fun {P Q} p q h => by
    rw [← Real.log_div p.ne' q.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos p q)).trans ?_
    rw [div_sub_one q.ne']
    exact div_le_div_of_nonneg_right h q.le
  have k1 := k A0 B0 h'.2
  have k2 := k B0 A0 (by linarith only [h'.1])
  have q0 : 0 ≤ δ / B := by positivity
  have k3 : δ / A ≤ δ / B * (1 + 1 / 2 ^ 40) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ A0 B0]
    have := mul_le_mul_of_nonneg_left hA δ0
    linarith only [this]
  exact abs_le.2 ⟨by linarith only [k2, k3], by linarith only [k1, q0]⟩

/-- `log2(l x)`, `x` scaled where it is tiny. -/
theorem lx_ok (f : Bool) {l0 l1 x : Binary64} {l : ℝ} (hl : Dw 16 (l0, l1) l) (l7 : 7 ≤ l) (l9 : l ≤ 2 ^ 100) (fx : Fin64 x) (x0 : 0 < val x) (x1 : val x ≤ 1 / 2) (zt : Bool)
    (hz : zt = decide (x < d64 0x1430000000000000)) :
    Da (1 / 2 ^ 87) (m300 zt (lg2 f (pMulD f (l0, l1) (x * (if zt = true then d64 0x52b0000000000000 else d64 0x3ff0000000000000))))) (Real.logb 2 (l * val x)) ∧
      |Real.logb 2 (l * val x)| ≤ 1200 := by
  obtain ⟨c1, v1⟩ : Fin64 (d64 0x1430000000000000) ∧ val (d64 0x1430000000000000) = 1 / 2 ^ 700 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x1430000000000000) (q := 1 / 2 ^ 700) (by decide +kernel)
    exact ⟨f, by push_cast at v; exact v⟩
  have l0' : 0 < l := by linarith only [l7]
  have sc : Fin64 (x * (if zt = true then d64 0x52b0000000000000 else d64 0x3ff0000000000000)) ∧
      val (x * (if zt = true then d64 0x52b0000000000000 else d64 0x3ff0000000000000)) = val x * s300 zt ∧ 1 / 2 ^ 780 ≤ val x * s300 zt ∧ val x * s300 zt ≤ 1 := by
    have g1 := ge_least fx x0
    cases zt with
    | true =>
      have h := of_decide_eq_true hz.symm
      rw [lt_iff fx c1, v1] at h
      obtain ⟨c2, v2⟩ : Fin64 (d64 0x52b0000000000000) ∧ val (d64 0x52b0000000000000) = 2 ^ (300 : ℤ) := by
        obtain ⟨f, v⟩ := of_decodes (w := 0x52b0000000000000) (q := 2 ^ 300) (by decide +kernel)
        exact ⟨f, by push_cast at v; rw [zpow_ofNat]; exact v⟩
      have p : (0 : ℝ) < 2 ^ (300 : ℤ) := by positivity
      have lo := mul_le_mul_of_nonneg_right g1 p.le
      have hi := mul_le_mul_of_nonneg_right h.le p.le
      have z0 : 0 < val x * 2 ^ (300 : ℤ) := by positivity
      have := mul_p2 fx c2 v2 (grid_shift (onGrid_val fx) (by rw [abs_of_pos z0]; exact le_trans (by norm_num) lo)) (by rw [abs_of_pos z0]; exact hi.trans (by norm_num))
      simp only [ite_true, s300]
      rw [show (2 : ℝ) ^ 300 = 2 ^ (300 : ℤ) by norm_num]
      exact ⟨this.1, this.2, le_trans (by norm_num) lo, hi.trans (by norm_num)⟩
    | false =>
      have h := of_decide_eq_false hz.symm
      rw [lt_iff fx c1, v1, not_lt] at h
      obtain ⟨c2, v2⟩ : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 2 ^ (0 : ℤ) := by
        obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
        exact ⟨f, by push_cast at v; rw [zpow_zero]; exact v⟩
      have := mul_p2 fx c2 v2 (by rw [zpow_zero, mul_one]; exact onGrid_val fx) (by rw [zpow_zero, mul_one, abs_of_pos x0]; exact x1.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num))))
      simp only [Bool.false_eq_true, ite_false, s300, mul_one]
      rw [zpow_zero, mul_one] at this
      exact ⟨this.1, this.2, le_trans (by norm_num) h, by linarith only [x1]⟩
  obtain ⟨s1, s2, s3, s4⟩ := sc
  generalize x * (if zt = true then d64 0x52b0000000000000 else d64 0x3ff0000000000000) = y at *
  have y0 : 0 < val x * s300 zt := lt_of_lt_of_le (by positivity) s3
  have ly : 1 / 2 ^ 780 ≤ l * (val x * s300 zt) := s3.trans (le_mul_of_one_le_left y0.le (by linarith only [l7]))
  have ly2 : l * (val x * s300 zt) ≤ 2 ^ 100 * 1 := mul_le_mul l9 s4 y0.le (by positivity)
  have b1 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 780 := by norm_num
  have b2 : (2 : ℝ) ^ 100 * 1 ≤ 2 ^ 890 := by norm_num
  have b3 : (1 : ℝ) / 2 ^ 890 ≤ 7 := by norm_num
  have b4 : (1 : ℝ) ≤ 2 ^ 100 := one_le_pow₀ (by norm_num)
  have rP : Rg (l * (val x * s300 zt)) := ⟨by rw [abs_of_pos (mul_pos l0' y0)]; exact b1.trans ly, by rw [abs_of_pos (mul_pos l0' y0)]; exact ly2.trans b2⟩
  obtain ⟨m1, m2⟩ := Dw.mulD f hl s1 (by norm_num) ⟨by rw [abs_of_pos l0']; exact b3.trans l7, by rw [abs_of_pos l0']; linarith only [l9, b2]⟩
    (by rw [s2]; exact ⟨by rw [abs_of_pos y0]; exact b1.trans s3, by rw [abs_of_pos y0]; linarith only [s4, b2, b4]⟩) (by rw [s2]; exact rP)
  rw [s2, ← mul_assoc] at m1
  obtain ⟨g1, g2⟩ := lg300_spec f zt m1 m2 (mul_pos l0' x0) (by rw [mul_assoc]; exact rP) (by norm_num)
  refine ⟨Da.mono g1 ?_, g2⟩
  have : (if zt = true then (900 : ℝ) else 0) ≤ 900 := by split_ifs <;> norm_num
  linarith only [g2, this]

/-- What the residual is of. -/
noncomputable def dR (a b x l Rt : ℝ) : ℝ := Rt - Real.logb 2 (l * x) - Real.logb 2 (jr a b x) / a

/-- What `lresT` gives. -/
def LrOk (a b x l Rt ER : ℝ) (r : Binary64 × Binary64 × Unit) : Prop :=
  Fin64 r.1 ∧ Fin64 r.2.1 ∧ |Real.logb 2 (l * x)| ≤ 1200 ∧ |Real.logb 2 (jr a b x) / a| ≤ 10 ∧ |val r.2.1 - jr a b x| ≤ 1 / 2 ^ 45 ∧
    |val r.1 - Real.log 2 * dR a b x l Rt| ≤ (1 + 1 / 2 ^ 40) * (Real.log 2 * ER) + (1 + 1 / 2 ^ 20) * (|1 - b| * x * sE b / jr a b x) / 2 ^ 53 + 1 / 2 ^ 58 +
      1 / 2 ^ 50 * |dR a b x l Rt|

/-- The last sums. -/
theorem last_ok {F r : Pair} {R0 R1 c : Binary64} {Rt ER V EF : ℝ} (hR : Da ER (R0, R1) Rt) (hF : Da EF F V) (bR : |Rt| ≤ 2 ^ 500) (bE : ER ≤ 2 ^ 500) (bF : EF ≤ 1)
    (bV : |V| ≤ 1300) (er : r = pAd2 (R0, R1) (-F.1, -F.2)) (fc : Fin64 c) (vc : |val c - Real.log 2| ≤ 1 / 2 ^ 53) :
    Fin64 ((r.1 + r.2) * c) ∧ |val ((r.1 + r.2) * c) - Real.log 2 * (Rt - V)| ≤ (1 + 1 / 2 ^ 45) * (Real.log 2 * (ER + EF)) + 1 / 2 ^ 80 + 1 / 2 ^ 51 * |Rt - V| := by
  have E0 := hR.E0
  have F0 := hF.E0
  have L0 := Mathri.Real.log2_pos
  have L1 := Real.log_two_lt_d9
  have L2 := Mathri.Real.log2_gt
  have big : (2 : ℝ) ^ 500 * 2 = 2 ^ 501 ∧ (2 : ℝ) ^ 501 * 8 ≤ 2 ^ 899 ∧ (2 : ℝ) ^ 501 * 8 ≤ 2 ^ 1000 ∧ (4000 : ℝ) ≤ 2 ^ 500 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  have P5 : (0 : ℝ) < 2 ^ 500 := by positivity
  have nF := Da.neg hF
  rw [show pNeg F = (-F.1, -F.2) from rfl] at nF
  have g := (Da.add hR nF (by linarith only [bR, bE, big.1, big.2.1, P5]) (by rw [abs_neg]; linarith only [bV, bF, big.1, big.2.1, big.2.2.2])).1
  rw [← er, ← sub_eq_add_neg, abs_neg] at g
  obtain ⟨D, hD⟩ : ∃ D, D = Rt - V := ⟨_, rfl⟩
  rw [← hD] at g ⊢
  have Rb : |Rt| ≤ |D| + 1300 := by have := abs_add_le D V; rw [hD, sub_add_cancel] at this; rw [hD]; linarith only [this, bV]
  have D0 := abs_nonneg D
  have gE : |val r.1 + val r.2 - D| ≤ ER + EF + 1 / 2 ^ 100 * (|D| + 2602 + ER) := g.err.trans (by linarith only [Rb, bV, bF])
  have Db : |D| ≤ 2 ^ 501 := by rw [hD]; exact (abs_sub _ _).trans (by linarith only [bR, bV, big.1, big.2.2.2])
  have s1 := abs_sub_abs_le_abs_sub (val r.1 + val r.2) D
  have p0 : (0 : ℝ) < 2 ^ 501 := by positivity
  have sb : |val r.1 + val r.2| ≤ 2 ^ 501 * 2 := by linarith only [s1, gE, Db, bE, bF, big.1, big.2.2.2, P5]
  obtain ⟨f1, -, e1⟩ := op_add g.fh g.fl (by linarith only [sb, big.2.2.1, p0])
  have s2 := abs_sub_abs_le_abs_sub (val (r.1 + r.2)) (val r.1 + val r.2)
  have cb : |val c| ≤ 7 / 10 := by have := abs_sub_abs_le_abs_sub (val c) (Real.log 2); rw [abs_of_pos L0] at this; linarith only [this, vc, L1]
  have sb2 : |val (r.1 + r.2)| ≤ 2 ^ 501 * 3 := by linarith only [s2, e1, sb, p0, show (1 : ℝ) / 2 ^ 1000 ≤ 1 by norm_num, big.1, big.2.2.2]
  have pb : |val (r.1 + r.2) * val c| ≤ 2 ^ 501 * 3 * (7 / 10) := by rw [abs_mul]; exact mul_le_mul sb2 cb (abs_nonneg _) (by positivity)
  obtain ⟨f2, -, e2⟩ := op_mul f1 fc (pb.trans (by linarith only [big.2.2.1, p0]))
  refine ⟨f2, ?_⟩
  have n1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90 := by norm_num
  obtain ⟨S, hS⟩ : ∃ S, S = val r.1 + val r.2 := ⟨_, rfl⟩
  rw [← hS] at gE s1 e1 s2
  have aS : |S| ≤ |D| + (ER + EF) + 1 / 2 ^ 100 * (|D| + 2602 + ER) := by linarith only [s1, gE]
  have a1 : |val (r.1 + r.2) * val c| ≤ (|S| * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1000) * (7 / 10) := by
    rw [abs_mul]; exact mul_le_mul (by linarith only [s2, e1]) cb (abs_nonneg _) (by positivity)
  have a2 : |(val (r.1 + r.2) - S) * val c| ≤ (1 / 2 ^ 53 * |S| + 1 / 2 ^ 1000) * (7 / 10) := by
    rw [abs_mul]; exact mul_le_mul e1 cb (abs_nonneg _) (by positivity)
  have a3 : |S * (val c - Real.log 2)| ≤ |S| * (1 / 2 ^ 53) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left vc (abs_nonneg _)
  have a4 : |(S - D) * Real.log 2| ≤ (ER + EF + 1 / 2 ^ 100 * (|D| + 2602 + ER)) * Real.log 2 := by
    rw [abs_mul, abs_of_pos L0]; exact mul_le_mul_of_nonneg_right gE L0.le
  have a5 : 1 / 2 ^ 100 * (|D| + 2602 + ER) * Real.log 2 ≤ 1 / 2 ^ 100 * (|D| + 2602 + ER) * 1 := mul_le_mul_of_nonneg_left (by linarith only [L1]) (mul_nonneg (by positivity) (by linarith only [D0, E0]))
  have a6 : (ER + EF) * (6 / 10) ≤ (ER + EF) * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith only [L2]) (by linarith only [E0, F0])
  have t1 := abs_add_le (val ((r.1 + r.2) * c) - val (r.1 + r.2) * val c) ((val (r.1 + r.2) - S) * val c)
  have t2 := abs_add_le (S * (val c - Real.log 2)) ((S - D) * Real.log 2)
  have t3 := abs_add_le (val ((r.1 + r.2) * c) - val (r.1 + r.2) * val c + (val (r.1 + r.2) - S) * val c) (S * (val c - Real.log 2) + (S - D) * Real.log 2)
  rw [show val ((r.1 + r.2) * c) - val (r.1 + r.2) * val c + (val (r.1 + r.2) - S) * val c + (S * (val c - Real.log 2) + (S - D) * Real.log 2) =
    val ((r.1 + r.2) * c) - Real.log 2 * D by ring] at t3
  linarith only [t1, t2, t3, e2, a1, a2, a3, a4, a5, a6, aS, n1, D0, E0, F0]

end Mathri.Special.BetaincInv.F64
