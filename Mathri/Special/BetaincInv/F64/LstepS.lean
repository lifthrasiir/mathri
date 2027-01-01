/-
The slope in the step of the logarithmic form: `(1-z)^b` by `lgF` and `xp2`, over the sum `g` of the series (`sl_ok`).
-/
module

public import Mathri.Special.BetaincInv.F64.Asm
public import Mathri.Special.BetaincInv.SReal
import Mathri.Special.BetaincInv.F32.SQ
import Mathri.Special.BetaincInv.F64.Dif
import Mathri.Special.BetaincReg.F64.LogExp
import Mathri.Special.BetaincReg.F64.Log1m
import Mathri.Special.F64.Plain
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.GammaInc.F64 Mathri.Special.BetaincInv
open Mathri.Special.BetaincReg.F32 (lgF)

/-- `log(1-z)` from the rounded `1 - z` and what is left. -/
theorem lgy_ok {z : Binary64} (fz : Fin64 z) (z0 : 0 < val z) (z1 : val z ≤ 1 / 2) :
    Fin64 (lgF (d64 0x3ff0000000000000 - z) ((d64 0x3ff0000000000000 - (d64 0x3ff0000000000000 - z)) - z)) ∧
    |val (lgF (d64 0x3ff0000000000000 - z) ((d64 0x3ff0000000000000 - (d64 0x3ff0000000000000 - z)) - z)) - Real.log (1 - val z)| ≤
      1224 / 2 ^ 52 * val z + 1 / 2 ^ 1050 := by
  obtain ⟨o1, o2⟩ := one_num
  obtain ⟨h1, h2⟩ := half_num
  obtain ⟨f1, v1, -⟩ := op_sub o1 fz (by rw [o2, abs_of_nonneg (by linarith only [z1])]; exact le_trans (by linarith only [z0]) (one_le_pow₀ (n := 1000) (by norm_num : (1 : ℝ) ≤ 2)))
  rw [o2] at v1
  have H : F32.XYIn z (d64 0x3ff0000000000000 - z) (val z) := ⟨fz, f1, .inl ⟨rfl, v1⟩⟩
  have e : F32.cyF z (d64 0x3ff0000000000000 - z) = (d64 0x3ff0000000000000 - (d64 0x3ff0000000000000 - z)) - z := by
    unfold F32.cyF
    exact ite_eq_right (fun h => absurd ((lt_iff h1 fz).1 h) (by rw [h2]; exact not_lt.2 z1))
  rw [← e]
  have p : (0 : ℝ) < 1 / 2 ^ 1050 := by positivity
  rcases le_total (val z) (1 / 4) with c | c
  · obtain ⟨a, b⟩ := F32.ly_lo H z0 c
    exact ⟨a, b.trans (by linarith only [z0])⟩
  · obtain ⟨a, b⟩ := F32.ly_hi H c (z1.trans (by norm_num))
    exact ⟨a, b.trans (by linarith only [c, p])⟩

/-- `b log2(1-z)`. -/
theorem ly2_ok {b z L : Binary64} (fb : Fin64 b) (z0 : 0 < val z) (z1 : val z ≤ 1 / 2) (b0 : 0 < val b) (b1 : val b ≤ 2 ^ 91) (bz : val b * val z ≤ 1 + 1 / 2 ^ 20)
    (fL : Fin64 L) (hL : |val L - Real.log (1 - val z)| ≤ 1224 / 2 ^ 52 * val z + 1 / 2 ^ 1050) :
    Fin64 ((b * L) * d64 0x3ff71547652b82fe) ∧ |val ((b * L) * d64 0x3ff71547652b82fe) - val b * Real.logb 2 (1 - val z)| ≤ 1800 / 2 ^ 52 ∧
      -3 ≤ val b * Real.logb 2 (1 - val z) ∧ val b * Real.logb 2 (1 - val z) ≤ 0 := by
  have y0 : 0 < 1 - val z := by linarith only [z1]
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log (1 - val z) := ⟨_, rfl⟩
  have l0 : l ≤ 0 := hl ▸ Real.log_nonpos y0.le (by linarith only [z0])
  have l1 : -(2 * val z) ≤ l := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 y0)
    rw [Real.log_inv, ← hl] at this
    have i : (1 - val z)⁻¹ - 1 ≤ 2 * val z := by
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ y0]
      have := mul_nonneg z0.le (by linarith only [z1] : 0 ≤ 1 - 2 * val z); linarith only [this]
    linarith only [this, i]
  have la : |l| ≤ 2 * val z := abs_le.2 ⟨l1, by linarith only [l0, z0]⟩
  rw [← hl] at hL
  have L1 := Mathri.Real.log2_gt
  have L2 := Mathri.Real.log2_lt
  have L0 := Mathri.Real.log2_pos
  have t1 : val b * (1 / 2 ^ 1050) ≤ 1 / 2 ^ 900 := (mul_le_mul_of_nonneg_right b1 (by positivity)).trans (by norm_num)
  have t2 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 80 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 := by constructor <;> norm_num
  have bz0 := mul_pos b0 z0
  obtain ⟨f1, e1⟩ := Mathri.Special.F64.mulN fb fL (X := val b) (ex := 0) (A := val b) (by rw [sub_self, abs_zero]) hL (abs_of_pos b0).le la (by
    rw [add_zero]
    exact le_trans (by linarith only [bz, bz0, t1, t2]) (show (2 : ℝ) ^ 4 ≤ 2 ^ 1000 from pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have M1 : |val b * l| ≤ 201 / 100 := by
    rw [abs_mul, abs_of_pos b0]; have := mul_le_mul_of_nonneg_left la b0.le; linarith only [this, bz]
  have e1' : |val (b * L) - val b * l| ≤ 1227 / 2 ^ 52 := e1.trans (by linarith only [bz, bz0, t1, t2])
  obtain ⟨fc, vc⟩ := of_decodes (w := 0x3ff71547652b82fe) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
  have ec : |val (d64 0x3ff71547652b82fe) - 1 / Real.log 2| ≤ 1 / 2 ^ 53 := by
    have h := iln2P_ok.1.err
    have s := iln2P_ok.2
    have q : |1 / Real.log 2| ≤ 3 / 2 := by rw [abs_of_pos (by positivity), div_le_iff₀ L0]; linarith only [L1]
    have v2 : |val iln2P.2| ≤ 8 / 10 / 2 ^ 53 := by
      obtain ⟨-, v2⟩ := of_decodes (w := 0x3c7777d0ffda0d24) (q := 1651415998432073 / 81129638414606681695789005144064) (by decide +kernel)
      show |val (d64 0x3c7777d0ffda0d24)| ≤ _
      rw [v2]; norm_num [abs_of_pos]
    have h' : |val (d64 0x3ff71547652b82fe) + val iln2P.2 - 1 / Real.log 2| ≤ 1 / 16 / 2 ^ 100 * |1 / Real.log 2| := h
    rw [show val (d64 0x3ff71547652b82fe) - 1 / Real.log 2 = (val (d64 0x3ff71547652b82fe) + val iln2P.2 - 1 / Real.log 2) - val iln2P.2 by ring]
    exact (abs_sub _ _).trans (by linarith only [h', v2, q])
  have q2 : |1 / Real.log 2| ≤ 1443 / 1000 := by rw [abs_of_pos (by positivity), div_le_iff₀ L0]; linarith only [Real.log_two_gt_d9]
  obtain ⟨f2, e2⟩ := Mathri.Special.F64.mulN f1 fc e1' ec M1 q2 (le_trans (by norm_num) (show (2 : ℝ) ^ 4 ≤ 2 ^ 1000 from pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have id : val b * Real.logb 2 (1 - val z) = val b * l * (1 / Real.log 2) := by rw [hl, Real.logb]; ring
  rw [id]
  refine ⟨f2, e2.trans (by linarith only [t2]), ?_, ?_⟩
  · have := mul_le_mul M1 q2 (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at this
    have := (abs_le.1 this).1
    linarith only [this]
  · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos b0.le l0) (by positivity)

/-- `2^X` by `xp2` and `scD`. -/
theorem xp_ok (f : Bool) {T : Binary64} {X : ℝ} (fT : Fin64 T) (hT : |val T - X| ≤ 1800 / 2 ^ 52) (X0 : -3 ≤ X) (X1 : X ≤ 0) :
    Fin64 (scD (xp2 f (T, d64 0x0)).2.2 (xp2 f (T, d64 0x0)).1) ∧
      |val (scD (xp2 f (T, d64 0x0)).2.2 (xp2 f (T, d64 0x0)).1) - (2 : ℝ) ^ X| ≤ 1810 / 2 ^ 52 * (2 : ℝ) ^ X := by
  obtain ⟨z1, z2⟩ := zero_num
  have h : Da (1800 / 2 ^ 52) (T, d64 0x0) X := by
    have := (Dw.single fT z1 z2).1.to hT
    rwa [zero_div, zero_mul, zero_add] at this
  obtain ⟨K, k1, k2, k3, k4, k5, D⟩ := xp2_spec f h (by linarith only [X0]) (by linarith only [X1]) (by norm_num)
  generalize xp2 f (T, d64 0x0) = p at *
  have K0 : -5 ≤ K := by have : ((-5 : ℤ) : ℝ) ≤ K := by push_cast; linarith only [k2, X0]
                         exact_mod_cast this
  have K1 : K ≤ 1 := by have : (K : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; linarith only [k3, X1]
                        exact_mod_cast this
  have P : (0 : ℝ) < 2 ^ K := by positivity
  have Q : (0 : ℝ) < 2 ^ X := Real.rpow_pos_of_pos two_pos X
  obtain ⟨g1, -, -, g4⟩ := scD_gen k1 (by omega) (by omega) D.fh (.inr (by rw [abs_of_pos (by linarith only [k4])]; exact k5))
  have g := g4 (.inr (by
    rw [abs_of_pos (mul_pos (by linarith only [k4]) P)]
    have a : (2 : ℝ) ^ (-6 : ℤ) ≤ val p.1 * 2 ^ K := by
      have : (2 : ℝ) ^ (-5 : ℤ) ≤ 2 ^ K := zpow_le_zpow_right₀ (by norm_num) K0
      have := mul_le_mul k4 this (by positivity) (by linarith only [k4])
      exact le_trans (by norm_num) this
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans a))
  refine ⟨g1, ?_⟩
  have s := D.sh
  have e := D.err
  dsimp only at s e
  rw [abs_of_pos (by linarith only [k4] : 0 < val p.1)] at s
  obtain ⟨V, hV⟩ : ∃ V, V = (2 : ℝ) ^ X / 2 ^ K := ⟨_, rfl⟩
  have V0 : 0 < V := by rw [hV]; positivity
  have eV : (2 : ℝ) ^ X = V * 2 ^ K := by rw [hV]; field_simp
  rw [← hV, abs_of_pos V0] at e
  have e' : |val p.1 - V| ≤ 1810 / 2 ^ 52 * V := by
    have a := abs_le.1 e; have b := abs_le.1 s
    have c : ((2 : ℝ) ^ 100 * (1800 / 2 ^ 52) + 128) / 2 ^ 100 * V ≤ 1801 / 2 ^ 52 * V := mul_le_mul_of_nonneg_right (by norm_num) V0.le
    have q : val p.1 ≤ 11 / 10 * V := by linarith only [a.2, b.1, c, V0, k4]
    exact abs_le.2 ⟨by linarith only [a.1, b.2, c, q, V0], by linarith only [a.2, b.1, c, q, V0]⟩
  rw [g, eV, show val p.1 * 2 ^ K - V * 2 ^ K = (val p.1 - V) * 2 ^ K by ring, abs_mul, abs_of_pos P, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right e' P.le

/-- **The slope** over `a`. -/
theorem sl_ok (f : Bool) {b z g : Binary64} {a : ℝ} (fb : Fin64 b) (fz : Fin64 z) (fg : Fin64 g) (a0 : 0 < a) (z0 : 0 < val z) (z1 : val z ≤ 1 / 2) (b0 : 0 < val b)
    (b1 : val b ≤ 2 ^ 91) (bz : val b * val z ≤ 1 + 1 / 2 ^ 20) (j0 : 11 / 20 ≤ jr a (val b) (val z)) (q1 : qr a (val b) (val z) ≤ 21)
    (q0 : 1 ≤ qr a (val b) (val z)) (hg : |val g - jr a (val b) (val z)| ≤ 1 / 2 ^ 45) {T : Binary64}
    (hT : T = (b * lgF (d64 0x3ff0000000000000 - z) ((d64 0x3ff0000000000000 - (d64 0x3ff0000000000000 - z)) - z)) * d64 0x3ff71547652b82fe) :
    Fin64 (scD (xp2 f (T, d64 0x0)).2.2 (xp2 f (T, d64 0x0)).1 / g) ∧
      |val (scD (xp2 f (T, d64 0x0)).2.2 (xp2 f (T, d64 0x0)).1 / g) - 1 / qr a (val b) (val z)| ≤ 1 / 2 ^ 40 * (1 / qr a (val b) (val z)) := by
  have y0 : 0 < 1 - val z := by linarith only [z1]
  obtain ⟨fL, hL⟩ := lgy_ok fz z0 z1
  obtain ⟨fT, eT, X0, X1⟩ := ly2_ok fb z0 z1 b0 b1 bz fL hL
  rw [← hT] at fT eT
  obtain ⟨fN, eN⟩ := xp_ok f fT eT X0 X1
  have hN : (2 : ℝ) ^ (val b * Real.logb 2 (1 - val z)) = (1 - val z) ^ val b := by
    rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) y0]
  rw [hN] at eN
  generalize scD (xp2 f (T, d64 0x0)).2.2 (xp2 f (T, d64 0x0)).1 = N at *
  have n0 := Real.rpow_pos_of_pos y0 (val b)
  have J0 : 0 < jr a (val b) (val z) := by linarith only [j0]
  have qe : 1 / qr a (val b) (val z) = (1 - val z) ^ val b / jr a (val b) (val z) := by
    rw [qr_eq a0 b0 z0 (by linarith only [z1]), Real.rpow_neg y0.le]; field_simp
  have s0 : 1 / 21 ≤ 1 / qr a (val b) (val z) := one_div_le_one_div_of_le (by linarith only [q0]) q1
  have s1 : 1 / qr a (val b) (val z) ≤ 1 := by rw [div_le_one (by linarith only [q0])]; exact q0
  rw [qe] at s0 s1 ⊢
  generalize (1 - val z) ^ val b = M at *
  generalize jr a (val b) (val z) = J at *
  have sp : 0 < M / J := by linarith only [s0]
  have ed : 1810 / 2 ^ 52 * M / J = 1810 / 2 ^ 52 * (M / J) := by ring
  obtain ⟨r1, r2⟩ := Mathri.Special.F64.divN fN fg eN le_rfl J0 (η := 1 / 2 ^ 44) (hg.trans (by linarith only [j0])) (by positivity) (by norm_num) (abs_of_pos sp).le (by
    rw [ed]; exact le_trans (by linarith only [s1]) (show (2 : ℝ) ^ 2 ≤ 2 ^ 900 from pow_le_pow_right₀ (by norm_num) (by norm_num)))
  refine ⟨r1, r2.trans ?_⟩
  rw [ed]
  linarith only [s0, show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 by norm_num]

end Mathri.Special.BetaincInv.F64
