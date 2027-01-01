/-
The exponent of the density near the mean: `-(eSF a d + eSF b (-d))` against `S` of `Mathri.Special.BetaincReg.Expo`, for a `d` with an error
relative to itself and one far below `a` (`mid_near`).
-/
module

public import Mathri.Special.BetaincReg.F32.MidE
public import Mathri.Special.BetaincInv.ExpSize
import Mathri.Special.BetaincReg.F32.Lg
import Mathri.Special.GammaInc.F32.BigE
import Mathri.Special.GammaInc.Root
import Mathri.Special.GammaInc.Words
import Mathri.Special.F64.Plain
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data Mathri.Special.BetaincReg.F32 Mathri.Special.BetaincInv
open Mathri.Special.BetaincReg hiding eS
open Mathri.Erf (dq)

theorem eS_bd {a d : ℝ} (ha : 0 < a) (h : 0 < a + d) : 0 ≤ eS a d ∧ eS a d ≤ d ^ 2 / (a + d) := by
  have e : 1 + d / a = (a + d) / a := by field_simp
  have p : 0 < (a + d) / a := by positivity
  have u := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos p) ha.le
  have l := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos p) ha.le
  rw [show a * ((a + d) / a - 1) = d by field_simp; ring] at u
  rw [show a * (1 - ((a + d) / a)⁻¹) = d - d ^ 2 / (a + d) by field_simp; ring] at l
  unfold eS; rw [e]
  exact ⟨by linarith only [u], by linarith only [l]⟩

/-- From below, as `d²/a`. -/
theorem eS_low {a d : ℝ} (ha : 0 < a) (h1 : -(a / 2) ≤ d) (h2 : d ≤ a) : d ^ 2 / a ≤ 4 * eS a d := by
  unfold eS
  have q : 0 ≤ d ^ 2 / a := by positivity
  rcases lt_or_ge d 0 with s | s
  · have k := mul_le_mul_of_nonneg_left (log_neg2 (div_nonneg (by linarith only [s]) ha.le) (show -d / a < 1 by rw [div_lt_one ha]; linarith only [h1, ha])) ha.le
    rw [show 1 - -d / a = 1 + d / a by ring, show a * (-(-d / a) - (-d / a) ^ 2 / 2) = d - d ^ 2 / a / 2 by field_simp] at k
    linarith only [k, q]
  · have k := mul_le_mul_of_nonneg_left (log_up2 (div_nonneg s ha.le)) ha.le
    rw [show a * (d / a - (d / a) ^ 2 / (2 * (1 + d / a))) = d - d ^ 2 / (2 * (a + d)) by field_simp] at k
    have m : d ^ 2 / (4 * a) ≤ d ^ 2 / (2 * (a + d)) := div_le_div_of_nonneg_left (sq_nonneg d) (by positivity) (by linarith only [h2])
    rw [show d ^ 2 / (4 * a) = d ^ 2 / a / 4 by field_simp] at m
    linarith only [k, m]

/-- What an error of `d` does. -/
theorem eS_lip {a d v m : ℝ} (ha : 0 < a) (h1 : -(a / 2) ≤ d) (h2 : -(a / 2) ≤ v) (m1 : |d| ≤ m) (m2 : |v| ≤ m) : |eS a v - eS a d| ≤ |v - d| * (2 * m / a) := by
  have p : 0 < a + d := by linarith only [h1, ha]
  have q : 0 < a + v := by linarith only [h2, ha]
  have e : eS a v - eS a d = (v - d) - a * Real.log ((a + v) / (a + d)) := by
    unfold eS
    rw [show 1 + v / a = (a + v) / a by field_simp, show 1 + d / a = (a + d) / a by field_simp, Real.log_div q.ne' ha.ne', Real.log_div p.ne' ha.ne', Real.log_div q.ne' p.ne']; ring
  have r : 0 < (a + v) / (a + d) := by positivity
  have u := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos r) ha.le
  have l := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos r) ha.le
  rw [show a * ((a + v) / (a + d) - 1) = (v - d) - (v - d) * (d / (a + d)) by field_simp; ring] at u
  rw [show a * (1 - ((a + v) / (a + d))⁻¹) = (v - d) - (v - d) * (v / (a + v)) by field_simp; ring] at l
  have k : ∀ {w : ℝ}, -(a / 2) ≤ w → |w| ≤ m → |(v - d) * (w / (a + w))| ≤ |v - d| * (2 * m / a) := fun {w} hw hm => by
    have s : 0 < a + w := by linarith only [hw, ha]
    rw [abs_mul, abs_div, abs_of_pos s]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [div_le_div_iff₀ s ha]
    have m0 := (abs_nonneg w).trans hm
    have a1 := mul_le_mul_of_nonneg_right hm ha.le
    have a2 := mul_le_mul_of_nonneg_left (by linarith only [hw] : a ≤ 2 * (a + w)) m0
    linarith only [a1, a2]
  have kd := abs_le.1 (k h1 m1)
  have kv := abs_le.1 (k h2 m2)
  rw [e, abs_le]; constructor <;> linarith only [u, l, kd.1, kv.2]

/-- A tiny `d` gives next to nothing. -/
theorem eSF_small {A D : Binary64} (hA : Fin64 A) (a8 : 8 ≤ val A) (a1 : val A ≤ 2 ^ 128) (hD : Fin64 D) (d0 : |val D| ≤ 1 / 2 ^ 300) :
    Fin64 (eSF A D) ∧ |val (eSF A D)| ≤ 1 / 2 ^ 200 := by
  have b1 : (2 : ℝ) ^ 128 * 8 ≤ 2 ^ 1000 := by norm_num
  have b2 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t' : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 20 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t'' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 20 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have D0 := abs_le.1 d0
  have a0 : 0 < val A := by linarith only [a8]
  obtain ⟨f1, -, e1⟩ := op_add hA hA (by rw [abs_of_pos (by linarith only [a0])]; linarith only [a1, b1, a0])
  rw [abs_of_pos (by linarith only [a0] : 0 < val A + val A)] at e1
  have E1 := abs_le.1 e1
  norm_num at E1 t''
  have g1 : 15 ≤ val (A + A) := by linarith only [E1.1, a8, t'']
  have g2 : val (A + A) ≤ 2 ^ 130 := by norm_num at a1 ⊢; linarith only [E1.2, a1, t'']
  obtain ⟨f2, -, e2⟩ := op_add f1 hD (by rw [abs_le]; constructor <;> norm_num at t' D0 g2 b1 ⊢ <;> linarith only [g1, g2, D0.1, D0.2, t', b1])
  have E2 := abs_le.1 (e2.trans (add_le_add (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (abs_of_pos (by linarith only [g1])).le d0)) (by positivity)) le_rfl))
  have g3 : 14 ≤ val (A + A + D) := by norm_num at E2 t' t'' D0; linarith only [E2.1, g1, D0.1, t', t'']
  have s0 : 0 < val (A + A + D) := by linarith only [g3]
  have q : |val D / val (A + A + D)| ≤ 1 / 2 ^ 300 := by
    rw [abs_div, abs_of_pos s0, div_le_iff₀ s0]; refine d0.trans (le_mul_of_one_le_right (by positivity) (by linarith only [g3]))
  have fW := div_fin hD f2 s0.ne' ((q.trans (by norm_num : (1 : ℝ) / 2 ^ 300 ≤ 1)).trans (b2.trans big900))
  have k : ∀ {v y c d : ℝ}, |v - y| ≤ 1 / 2 ^ 53 * |y| + 1 / 2 ^ 1000 → |y| ≤ c → c + c + 1 / 2 ^ 1000 ≤ d → |v| ≤ d := fun {v y c d} h1 h2 h3 => by
    have := abs_sub_abs_le_abs_sub v y
    have := abs_nonneg y
    norm_num at h1 h3; linarith only [h1, h2, h3, ‹|v| - |y| ≤ _›, this]
  have hW : |val (D / (A + A + D))| ≤ 1 / 2 ^ 298 := by
    rw [div_val f2 fW]; exact k (rerr _) q (by norm_num)
  have m : ∀ {U V : Binary64} {c d e : ℝ}, Fin64 U → Fin64 V → |val U| ≤ c → |val V| ≤ d → 2 * (c * d) + 1 / 2 ^ 1000 ≤ e → c * d ≤ 2 ^ 1000 → Fin64 (U * V) ∧ |val (U * V)| ≤ e := fun fU fV hU hV h h' => by
    have p := mul_le_mul hU hV (abs_nonneg _) ((abs_nonneg _).trans hU)
    rw [← abs_mul] at p
    obtain ⟨f, -, e⟩ := op_mul fU fV (p.trans h')
    exact ⟨f, k e p (by linarith only [h])⟩
  obtain ⟨f3, h3⟩ := m (e := 1 / 2 ^ 590) fW fW hW hW (by norm_num) (by norm_num)
  have P := est_words (l := 4) (W := 1 / 9) (k := 1) (w := 0) wA_ok.1 (by decide) (by decide) ⟨f3, by rw [abs_zero]; norm_num, by
    rw [sub_zero]; exact h3.trans (by norm_num)⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
  have P' := P.mono (m := 1000) (by decide) (((Rat.cast_le (K := ℝ)).2 wA_ok.2.1).trans (by norm_num : _ ≤ (2 / 5 : ℝ)))
  have hP : |val (estF (sqs (D / (A + A + D) * (D / (A + A + D))) 4) (cs64 wA))| ≤ 1 := by
    have a := P'.2.1; have b := P'.2.2
    have := abs_sub_abs_le_abs_sub (val (estF (sqs (D / (A + A + D) * (D / (A + A + D))) 4) (cs64 wA))) (pv (wA.map dq) 0)
    norm_num at b; linarith only [a, b, this]
  obtain ⟨f4, h4⟩ := m (e := 1 / 2 ^ 450) f1 f3 (c := 2 ^ 130) (by rw [abs_of_pos (by linarith only [g1])]; exact g2) h3 (by norm_num) (by norm_num)
  obtain ⟨f5, h5⟩ := m (e := 1 / 2 ^ 440) f4 P'.1 h4 hP (by norm_num) (by norm_num)
  have q6 := (abs_sub (val D) (val ((A + A) * (D / (A + A + D) * (D / (A + A + D))) * estF (sqs (D / (A + A + D) * (D / (A + A + D))) 4) (cs64 wA)))).trans (add_le_add d0 h5)
  obtain ⟨f6, -, e6⟩ := op_sub hD f5 (q6.trans (by norm_num))
  exact m (e := 1 / 2 ^ 200) fW f6 hW (k (d := 1 / 2 ^ 290) e6 q6 (by norm_num)) (by norm_num) (by norm_num)

/-- One part, from the computed `d`. -/
theorem eS_one {A D : Binary64} {a : ℝ} (hA : Fin64 A ∧ val A = a) (a8 : 8 ≤ a) (a1 : a ≤ 2 ^ 128) (fD : Fin64 D) (h1 : -(a / 2) ≤ val D) (h2 : val D ≤ a) :
    Fin64 (eSF A D) ∧ |val (eSF A D) - eS a (val D)| ≤ 16384 / 2 ^ 52 * eS a (val D) + 1 / 2 ^ 100 := by
  have a0 : 0 < a := by linarith only [a8]
  obtain ⟨z1, z2⟩ := eS_bd a0 (show 0 < a + val D by linarith only [h1, a0])
  rcases le_total |val D| (1 / 2 ^ 300) with c | c
  · obtain ⟨f, k⟩ := eSF_small hA.1 (by rw [hA.2]; exact a8) (by rw [hA.2]; exact a1) fD c
    refine ⟨f, ?_⟩
    have s : eS a (val D) ≤ 1 / 2 ^ 200 := by
      refine z2.trans ?_
      have p : 1 ≤ a + val D := by linarith only [h1, a8]
      refine (div_le_self (sq_nonneg _) p).trans ?_
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) c 2).trans (by norm_num)
    have := abs_sub (val (eSF A D)) (eS a (val D))
    rw [abs_of_nonneg z1] at this
    have n : (1 : ℝ) / 2 ^ 200 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [this, k, s, n, z1]
  · have nA : Nr 0 A a := by have := Nr.exact hA.1 (by rw [hA.2]; exact a0.le) 0; rwa [hA.2] at this
    obtain ⟨n, -⟩ := eSF_near nA a8 a1 h1 h2 c (Ab.exact fD le_rfl 2)
    refine ⟨n.1, n.2.2.trans ?_⟩
    push_cast; linarith only [show (0 : ℝ) < 1 / 2 ^ 100 by positivity]

/-- **Near the mean.** -/
theorem mid_near {A B D : Binary64} {a b x N ε : ℝ} (hA : Fin64 A ∧ val A = a) (hB : Fin64 B ∧ val B = b) (a8 : 8 ≤ a) (a1 : a ≤ 2 ^ 128) (b8 : 8 ≤ b)
    (b1 : b ≤ 2 ^ 128) (x0 : 0 < x) (x1 : x ≤ 1 / 2) (fD : Fin64 D) (hD : |val D - ((a + b) * x - a)| ≤ ε)
    (hε : ε ≤ 1 / 2 ^ 52 * |(a + b) * x - a| + 1 / 2 ^ 102 * (b * x + a * (1 - x)) + 1 / 2 ^ 430) (hm : 305 / 100 * |(a + b) * x - a| ≤ b * x + a * (1 - x))
    (hS : b * x + a * (1 - x) ≤ 2 ^ 102) (hN : -N ≤ sE true true true a b x) :
    Fin64 (-(eSF A D + eSF B (-D))) ∧ |val (-(eSF A D + eSF B (-D))) - sE true true true a b x| ≤ (27200 * N + 400000) / 2 ^ 52 := by
  have ap : 0 < a := by linarith only [a8]
  have bp : 0 < b := by linarith only [b8]
  have y0 : 0 < 1 - x := by linarith only [x1]
  have bx := mul_pos bp x0
  have ay := mul_le_mul_of_nonneg_left x1 ap.le
  have bx2 := mul_le_mul_of_nonneg_left x1 bp.le
  have ax := mul_pos ap x0
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (a + b) * x - a := ⟨_, rfl⟩
  have es : sE true true true a b x = -(eS a δ + eS b (-δ)) := by
    unfold sE tA tB hzz oz ez eS
    simp only [ite_true]
    rw [show x * (a + b) / a = 1 + δ / a by rw [hδ]; field_simp; ring, show (1 - x) * (a + b) / b = 1 + -δ / b by rw [hδ]; field_simp; ring]; ring
  have t43 : (1 : ℝ) / 2 ^ 430 ≤ 1 / 2 ^ 102 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [es] at hN ⊢
  rw [← hδ] at hD hε hm
  have hd : δ = b * x - a * (1 - x) := by rw [hδ]; ring
  have d0 := abs_nonneg δ
  have D1 := le_abs_self δ
  have D2 := neg_abs_le δ
  -- the sizes
  have sa : b * x + a * (1 - x) ≤ 3 * a := by linarith only [hm, hd, ax, D1, d0]
  have da : |δ| ≤ 99 / 100 * a := by linarith only [hm, sa, ap]
  have da' : -(4939 / 10000 * a) ≤ δ := by
    rcases le_total δ 0 with s | s
    · rw [abs_of_nonpos s] at hm; linarith only [hm, hd, ax, ap]
    · linarith only [s, ap]
  have db : |δ| ≤ 4939 / 10000 * b := by linarith only [hm, hd, bx2, D2, d0, D1]
  have ba : a ≤ 2 * b := by linarith only [hm, hd, bx2, ay, D1, D2, d0]
  have a102 : a ≤ 2 ^ 103 := by norm_num at hS ⊢; linarith only [hS, ay, bx]
  have hε2 : ε ≤ 1 / 2 ^ 52 * |δ| + 1 / 2 ^ 100 * a := by norm_num at hε t43 ⊢; linarith only [hε, sa, t43, a8]
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans hD
  have HD := abs_le.1 hD
  have v1 : |val D| ≤ 101 / 100 * |δ| + 1 / 2 ^ 99 * a := by have := abs_sub_abs_le_abs_sub (val D) δ; norm_num at hε2 ⊢; linarith only [this, hD, hε2, d0, ap]
  have va := abs_le.1 v1
  have small : ε ≤ 1 / 2 ^ 50 * a := by norm_num at hε2 ⊢; linarith only [hε2, da, ap]
  have w1 : -(a / 2) ≤ val D := by norm_num at small; linarith only [HD.1, da', small, ap]
  have w2 : val D ≤ a := by norm_num at small; linarith only [HD.2, da, D1, small, ap]
  have vn := val_neg fD
  have w3 : -(b / 2) ≤ val (-D) := by rw [vn]; norm_num at small; linarith only [HD.2, db, D1, small, ba, bp]
  have w4 : val (-D) ≤ b := by rw [vn]; norm_num at small; linarith only [HD.1, db, D2, small, ba, bp]
  obtain ⟨F1, k1⟩ := eS_one hA a8 a1 fD w1 w2
  obtain ⟨F2, k2⟩ := eS_one hB b8 b1 (neg_fin fD) w3 w4
  -- what the error of `d` does
  obtain ⟨m, hm⟩ : ∃ m, m = 101 / 100 * |δ| + 1 / 2 ^ 99 * a := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; positivity
  have dm : |δ| ≤ m := by rw [hm]; linarith only [d0, show (0 : ℝ) < 1 / 2 ^ 99 * a by positivity]
  rw [← hm] at v1
  have L1 := (eS_lip ap (by linarith only [da', ap]) w1 dm v1).trans (mul_le_mul_of_nonneg_right hD (by positivity))
  have L2 := (eS_lip (d := -δ) (m := m) bp (by linarith only [db, D1, bp]) w3 (by rw [abs_neg]; exact dm) (by rw [vn, abs_neg]; exact v1)).trans
    (mul_le_mul_of_nonneg_right (show |val (-D) - -δ| ≤ ε by rw [vn, show -val D - -δ = -(val D - δ) by ring, abs_neg]; exact hD) (by positivity))
  have mb : 2 * m / b ≤ 4 * m / a := by
    rw [div_le_div_iff₀ bp ap]; have := mul_le_mul_of_nonneg_left ba m0; linarith only [this]
  have L2 := L2.trans (mul_le_mul_of_nonneg_left mb ε0)
  obtain ⟨M, hM⟩ : ∃ M, M = δ ^ 2 / a := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have M4 := eS_low ap (by linarith only [da', ap]) (by linarith only [da, D1, ap] : δ ≤ a)
  rw [← hM] at M4
  have am : |δ| ≤ 2 ^ 48 * M + a / 2 ^ 50 := by
    have := sq_nonneg (2 ^ 49 * |δ| - a)
    have e : 2 ^ 48 * M + a / 2 ^ 50 - |δ| = (2 ^ 49 * |δ| - a) ^ 2 / (2 ^ 50 * a) := by rw [hM, ← sq_abs δ]; field_simp; ring
    have : 0 ≤ (2 ^ 49 * |δ| - a) ^ 2 / (2 ^ 50 * a) := by positivity
    linarith only [e, this]
  have T : ε * (2 * m / a) ≤ 5 / 2 ^ 52 * M + 70 / 2 ^ 52 := by
    have q : ε * (2 * m / a) ≤ (1 / 2 ^ 52 * |δ| + 1 / 2 ^ 100 * a) * (2 * m / a) := mul_le_mul_of_nonneg_right hε2 (by positivity)
    refine q.trans ?_
    have e : (1 / 2 ^ 52 * |δ| + 1 / 2 ^ 100 * a) * (2 * m / a) = 202 / 100 / 2 ^ 52 * M + (202 / 100 / 2 ^ 100 + 2 / 2 ^ 151) * |δ| + 2 / 2 ^ 199 * a := by
      rw [hm, hM, ← sq_abs δ]; field_simp; ring
    rw [e]; norm_num at am a102 ⊢; linarith only [am, a102, M0, d0]
  have L2' : |eS b (val (-D)) - eS b (-δ)| ≤ 10 / 2 ^ 52 * M + 140 / 2 ^ 52 := L2.trans (by
    rw [show ε * (4 * m / a) = 2 * (ε * (2 * m / a)) by ring]; linarith only [T])
  have L1' := L1.trans T
  have p1 := (eS_bd ap (show 0 < a + δ by linarith only [da', ap])).1
  have p2 := (eS_bd bp (show 0 < b + -δ by linarith only [db, D1, bp])).1
  have sumN : eS a δ + eS b (-δ) ≤ N := by linarith only [hN]
  have u1 : eS a δ ≤ 2 * a := (eS_bd ap (show 0 < a + δ by linarith only [da', ap])).2.trans (by
    rw [div_le_iff₀ (by linarith only [da', ap]), ← sq_abs]; have := mul_le_mul da da d0 (by positivity); have := mul_le_mul_of_nonneg_left da' ap.le
    linarith only [this, ‹|δ| * |δ| ≤ _›, mul_pos ap ap])
  have u2 : eS b (-δ) ≤ b := (eS_bd bp (show 0 < b + -δ by linarith only [db, D1, bp])).2.trans (by
    rw [div_le_iff₀ (by linarith only [db, D1, bp]), ← sq_abs, abs_neg]; have := mul_le_mul db db d0 (by positivity); have := mul_le_mul_of_nonneg_left (D1.trans db) bp.le
    linarith only [this, ‹|δ| * |δ| ≤ _›, mul_pos bp bp])
  generalize eS a δ = e1 at *
  generalize eS b (-δ) = e2 at *
  generalize eS a (val D) = e3 at *
  generalize eS b (val (-D)) = e4 at *
  have L1' := abs_le.1 L1'; have L2' := abs_le.1 L2'
  have c1 : |val (eSF A D) - e1| ≤ (16386 * e1 + 6 * M + 80) / 2 ^ 52 := by
    have := abs_le.1 k1
    rw [abs_le]; norm_num at this L1' ⊢; constructor <;> linarith only [this.1, this.2, L1'.1, L1'.2, M0, p1]
  have c2 : |val (eSF B (-D)) - e2| ≤ (16386 * e2 + 11 * M + 150) / 2 ^ 52 := by
    have := abs_le.1 k2
    rw [abs_le]; norm_num at this L2' ⊢; constructor <;> linarith only [this.1, this.2, L2'.1, L2'.2, M0, p2]
  have Ma : M ≤ a := by
    rw [hM, div_le_iff₀ ap, ← sq_abs]; have := mul_le_mul da da d0 (by positivity); linarith only [this, mul_pos ap ap]
  have s1 : |e1 + e2| ≤ 2 ^ 140 := by rw [abs_of_nonneg (by linarith only [p1, p2])]; norm_num at a1 b1 ⊢; linarith only [u1, u2, a1, b1]
  have c3 : |val (eSF A D) + val (eSF B (-D)) - (e1 + e2)| ≤ (16386 * (e1 + e2) + 17 * M + 240) / 2 ^ 52 := by
    rw [show val (eSF A D) + val (eSF B (-D)) - (e1 + e2) = (val (eSF A D) - e1) + (val (eSF B (-D)) - e2) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [c1, c2]
  have s3 : |val (eSF A D) + val (eSF B (-D))| ≤ 2 ^ 141 := by
    have := abs_sub_abs_le_abs_sub (val (eSF A D) + val (eSF B (-D))) (e1 + e2)
    rw [abs_of_nonneg (by linarith only [p1, p2] : 0 ≤ e1 + e2)] at this s1
    norm_num at s1 a1 c3 ⊢; linarith only [this, c3, s1, Ma, a1]
  obtain ⟨F3, -, c4⟩ := op_add F1 F2 (s3.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have t10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have s4 := abs_sub_abs_le_abs_sub (val (eSF A D) + val (eSF B (-D))) (e1 + e2)
  rw [abs_of_nonneg (by linarith only [p1, p2] : 0 ≤ e1 + e2)] at s4
  refine ⟨neg_fin F3, ?_⟩
  rw [val_neg F3, show -val (eSF A D + eSF B (-D)) - -(e1 + e2) = -((val (eSF A D + eSF B (-D)) - (val (eSF A D) + val (eSF B (-D)))) + (val (eSF A D) + val (eSF B (-D)) - (e1 + e2))) by ring, abs_neg]
  refine (abs_add_le _ _).trans ?_
  norm_num at c3 c4 t10 ⊢; linarith only [c3, c4, t10, s4, sumN, M4, p1, p2, M0]

end Mathri.Special.BetaincInv.F64
