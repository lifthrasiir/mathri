/-
`scRT`, the root where one parameter is far below the other (`scR_spec`), by `invT` (`InvOk`) with that one raised.
-/
module

public import Mathri.Special.BetaincInv.F64.Goal
import Mathri.Special.BetaincInv.ScR
import Mathri.Special.BetaincInv.F64.Pow2
import Mathri.Special.BetaincReg.F64.KerR
import Mathri.Special.BetaincReg.F64.Dif
import Mathri.Special.F64.RootScale
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg.F64 Mathri.Special.BetaincInv
open Mathri.Special.GammaInc.F64 (bnd)

set_option exponentiation.threshold 2000

/-- The bound below which a parameter is raised. -/
theorem capL {X : Binary64} (fX : Fin64 X) (X0 : 1 / 2 ^ 100 ≤ val X) :
    ∃ c : Binary64, (if (decide (X < (d64 0x3ff0000000000000))) = true then X else (d64 0x3ff0000000000000)) = c ∧ Fin64 c ∧ val c = min (val X) 1 ∧
      Fin64 ((c * c) * (d64 0x3870000000000000)) ∧ val c * val c * (1 / 2 ^ 121) ≤ val ((c * c) * (d64 0x3870000000000000)) ∧
      val ((c * c) * (d64 0x3870000000000000)) ≤ val c * val c * (2 / 2 ^ 120) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x3870000000000000) (q := 1 / 2 ^ 120) (by decide +kernel)
  push_cast at v1 v2
  have C : ∃ c : Binary64, (if (decide (X < (d64 0x3ff0000000000000))) = true then X else (d64 0x3ff0000000000000)) = c ∧ Fin64 c ∧ val c = min (val X) 1 := by
    refine ⟨_, rfl, ?_⟩
    by_cases k : val X < 1
    · rw [ite_eq_left (decide_eq_true ((lt_iff fX f1).2 (by rw [v1]; exact k)))]; exact ⟨fX, (min_eq_left k.le).symm⟩
    · rw [ite_eq_right (by rw [decide_eq_true_eq, lt_iff fX f1, v1]; exact k)]; exact ⟨f1, by rw [v1, min_eq_right (not_lt.1 k)]⟩
  obtain ⟨c, ec, fc, vc⟩ := C
  have c0 : 1 / 2 ^ 100 ≤ val c := by rw [vc]; exact le_min X0 (by norm_num)
  have c1 : val c ≤ 1 := by rw [vc]; exact min_le_right _ _
  have cp : 0 < val c := lt_of_lt_of_le (by positivity) c0
  have cc0 : 1 / 2 ^ 200 ≤ val c * val c := le_trans (by norm_num) (mul_le_mul c0 c0 (by positivity) cp.le)
  have cc1 : val c * val c ≤ 1 := by have := mul_le_mul c1 c1 cp.le zero_le_one; linarith only [this]
  have ccp : 0 < val c * val c := mul_pos cp cp
  obtain ⟨g1, -, r1⟩ := op_mul fc fc (by rw [abs_of_pos ccp]; exact cc1.trans (by norm_num))
  rw [abs_of_pos ccp] at r1
  have r1' := abs_le.1 r1
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 200) := by norm_num
  have q1 : val c * val c * (1 - 1 / 2 ^ 52) ≤ val (c * c) := by linarith only [r1'.1, t0, cc0, ccp]
  have q2 : val (c * c) ≤ val c * val c * (1 + 1 / 2 ^ 52) := by linarith only [r1'.2, t0, cc0, ccp]
  have q3 : 0 < val (c * c) := by linarith only [q1, ccp]
  obtain ⟨g2, -, r2⟩ := op_mul g1 f2 (by rw [v2, abs_of_pos (by positivity : 0 < val (c * c) * (1 / 2 ^ 120))]; linarith only [q2, cc1, (by norm_num : (2 : ℝ) ≤ 2 ^ 1000)])
  rw [v2, abs_of_pos (by positivity : 0 < val (c * c) * (1 / 2 ^ 120))] at r2
  have r2' := abs_le.1 r2
  exact ⟨c, ec, fc, vc, g2, by linarith only [r2'.1, q1, t0, cc0, ccp], by linarith only [r2'.2, q2, t0, cc0, ccp]⟩

/-- The numbers of the program: `m` raised by the power of two `s` to `M`, and `u` with it. -/
private theorem nums (f : Bool) {X m q : Binary64} (fX : Fin64 X) (fm : Fin64 m) (fu : Fin64 q) (X0 : 1 / 2 ^ 100 ≤ val X) (m0 : 0 < val m) (u0 : 0 < val q)
    (u1 : val q ≤ 2) :
    ∃ c M U : Binary64, (if (decide (X < (d64 0x3ff0000000000000))) = true then X else (d64 0x3ff0000000000000)) = c ∧
      (bnd ((c * c) * (d64 0x3870000000000000)) fun L => bnd (if (decide (m < (d64 0xdf0000000000000))) = true then (d64 0x4c70000000000000) else (d64 0x3ff0000000000000)) fun f1 =>
        bnd (m * f1) fun m2 => bnd ((pw2T f L) / (pw2T f m2)) fun s1 => (m2 * s1, (q * f1) * s1)) = (M, U) ∧
      Fin64 c ∧ val c = min (val X) 1 ∧
      (val m < val ((c * c) * (d64 0x3870000000000000)) →
        (val q < val (m * ((d64 0x40b0000000000000) / c)) → val q ≤ 4100 * val m / val c ∧
          ∃ s : ℝ, 1 ≤ s ∧ Fin64 M ∧ Fin64 U ∧ val M = val m * s ∧ val U = val q * s ∧ (val c) ^ 2 / 2 ^ 122 ≤ val M ∧ val M ≤ 4 * (val c) ^ 2 / 2 ^ 120) ∧
        Fin64 (m * ((d64 0x40b0000000000000) / c)) ∧ (val (m * ((d64 0x40b0000000000000) / c)) ≤ val q → 4093 * val m / val c ≤ val q)) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := 0xdf0000000000000) (q := 1 / 2 ^ 800) (by decide +kernel)
  obtain ⟨f4, v4⟩ := of_decodes (w := 0x4c70000000000000) (q := 2 ^ 200) (by decide +kernel)
  obtain ⟨f5, v5⟩ := of_decodes (w := 0x40b0000000000000) (q := 4096) (by decide +kernel)
  push_cast at v1 v3 v4 v5
  obtain ⟨c, ec, fc, vc, g2, l1, l2⟩ := capL fX X0
  have c0 : 1 / 2 ^ 100 ≤ val c := by rw [vc]; exact le_min X0 (by norm_num)
  have c1 : val c ≤ 1 := by rw [vc]; exact min_le_right _ _
  have cp : 0 < val c := lt_of_lt_of_le (by positivity) c0
  refine ⟨c, _, _, ec, rfl, fc, vc, fun mL => ?_⟩
  -- `L`
  have cc0 : 1 / 2 ^ 200 ≤ val c * val c := le_trans (by norm_num) (mul_le_mul c0 c0 (by positivity) cp.le)
  have cc1 : val c * val c ≤ 1 := by have := mul_le_mul c1 c1 cp.le zero_le_one; linarith only [this]
  have ccp : 0 < val c * val c := mul_pos cp cp
  generalize (c * c) * (d64 0x3870000000000000) = L at *
  -- `4096 m/c`
  have p0 : 0 < 4096 / val c := by positivity
  have p1 : 4096 / val c ≤ 2 ^ 112 := by rw [div_le_iff₀ cp]; linarith only [c0]
  have p2 : 4096 ≤ 4096 / val c := by rw [le_div_iff₀ cp]; linarith only [c1]
  have g3 := div_fin f5 fc cp.ne' (by rw [v5, abs_of_pos p0]; exact p1.trans (le_trans (by norm_num) big900))
  have w3 := div_val fc g3
  have r3 := round_err (val (d64 0x40b0000000000000) / val c)
  rw [← w3, v5, abs_of_pos p0] at r3
  have u' : u = 1 / 2 ^ 53 := by norm_num
  have e' : η = 1 / 2 / 2 ^ 1074 := by norm_num
  have ln := ge_least fm m0
  rw [show (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 by norm_num] at ln
  have mL1 : val m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right cc1 (by positivity : (0 : ℝ) ≤ 2 / 2 ^ 120)
    have n : (1 : ℝ) * (2 / 2 ^ 120) ≤ 1 := by norm_num
    linarith only [mL, l2, this, n]
  have r3' := abs_le.1 r3
  have n3 : (1 : ℝ) / 2 / 2 ^ 1074 ≤ 1 / 2 ^ 60 := by norm_num
  rw [u', e'] at r3'
  have d1 : 4096 / val c * (1 - 1 / 2 ^ 50) ≤ val ((d64 0x40b0000000000000) / c) := by linarith only [r3'.1, n3, p2]
  have d2 : val ((d64 0x40b0000000000000) / c) ≤ 4096 / val c * (1 + 1 / 2 ^ 50) := by linarith only [r3'.2, n3, p2]
  generalize (d64 0x40b0000000000000) / c = d at *
  have d0 : 4095 ≤ val d := by linarith only [d1, p2]
  have md : 0 < val m * val d := mul_pos m0 (by linarith only [d0])
  have g4 := mul_fin fm g3 (by
    rw [abs_of_pos md]
    have := mul_le_mul mL1 d2 (by linarith only [d0]) zero_le_one
    refine (this.trans ?_).trans (le_trans (by norm_num : (2 : ℝ) ^ 113 ≤ 2 ^ 1000) big900)
    linarith only [p1])
  have w4 := mul_val g4
  have r4 := round_err (val m * val d)
  rw [← w4, abs_of_pos md, u', e'] at r4
  have r4' := abs_le.1 r4
  have e4 : (1 : ℝ) / 2 / 2 ^ 1074 ≤ 1 / 8190 * (val m * val d) := by
    have := mul_le_mul ln d0 (by norm_num) m0.le
    linarith only [this]
  have dm1 := mul_le_mul_of_nonneg_left d1 m0.le
  have dm2 := mul_le_mul_of_nonneg_left d2 m0.le
  have mc : 0 < val m / val c := div_pos m0 cp
  have k1 : val m * (4096 / val c * (1 - 1 / 2 ^ 50)) = 4096 * (1 - 1 / 2 ^ 50) * (val m / val c) := by ring
  have k2 : val m * (4096 / val c * (1 + 1 / 2 ^ 50)) = 4096 * (1 + 1 / 2 ^ 50) * (val m / val c) := by ring
  rw [k1] at dm1
  rw [k2] at dm2
  refine ⟨fun hq => ?_, g4, fun hq => ?_⟩
  swap
  · rw [mul_div_assoc]; linarith only [hq, r4'.1, e4, dm1, mc]
  have hu : val q ≤ 4100 * (val m / val c) := by linarith only [hq, r4'.2, e4, dm2, mc]
  refine ⟨by rw [mul_div_assoc]; exact hu, ?_⟩
  clear r4 r4' e4 dm1 dm2 k1 k2 d1 d2 r3 r3' w3 g3 g4 w4 md d0 hq
  -- the powers of two
  obtain ⟨eL, fL, wL, L1, L2, -, -⟩ := pw2_spec f g2 (le_trans (by norm_num) (l1.trans' (mul_le_mul_of_nonneg_right cc0 (by positivity))))
  have F : ∃ (k : ℕ), (if (decide (m < (d64 0xdf0000000000000))) = true then (d64 0x4c70000000000000) else (d64 0x3ff0000000000000)) =
      (if (decide (m < (d64 0xdf0000000000000))) = true then (d64 0x4c70000000000000) else (d64 0x3ff0000000000000)) ∧ (k = 200 ∧ val m < 1 / 2 ^ 800 ∨ k = 0 ∧ 1 / 2 ^ 800 ≤ val m) ∧
      Fin64 (if (decide (m < (d64 0xdf0000000000000))) = true then (d64 0x4c70000000000000) else (d64 0x3ff0000000000000)) ∧
      val (if (decide (m < (d64 0xdf0000000000000))) = true then (d64 0x4c70000000000000) else (d64 0x3ff0000000000000)) = 2 ^ k := by
    by_cases k : val m < 1 / 2 ^ 800
    · refine ⟨200, rfl, .inl ⟨rfl, k⟩, ?_⟩
      rw [ite_eq_left (decide_eq_true ((lt_iff fm f3).2 (by rw [v3]; exact k)))]; exact ⟨f4, v4⟩
    · refine ⟨0, rfl, .inr ⟨rfl, not_lt.1 k⟩, ?_⟩
      rw [ite_eq_right (by rw [decide_eq_true_eq, lt_iff fm f3, v3]; exact k)]; exact ⟨f1, by rw [v1, pow_zero]⟩
  obtain ⟨k, -, hk, ff, vf⟩ := F
  generalize (if (decide (m < (d64 0xdf0000000000000))) = true then (d64 0x4c70000000000000) else (d64 0x3ff0000000000000)) = φ at *
  have L3 : val L ≤ 1 / 2 ^ 118 := by
    have := mul_le_mul_of_nonneg_right cc1 (by positivity : (0 : ℝ) ≤ 2 / 2 ^ 120)
    exact l2.trans (this.trans (by norm_num))
  have k2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have k3 : (2 : ℝ) ^ k ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨g5, w5⟩ := mul_up fm ff vf (by
    rw [abs_of_pos m0]; exact (mul_le_mul mL1 k3 (by positivity) zero_le_one).trans (by norm_num))
  obtain ⟨g6, w6⟩ := mul_up fu ff vf (by
    rw [abs_of_pos u0]; exact (mul_le_mul u1 k3 (by positivity) zero_le_two).trans (by norm_num))
  have lo5 : (2 : ℝ) ^ (-874 : ℤ) ≤ val (m * φ) := by
    rw [w5]
    rcases hk with ⟨rfl, -⟩ | ⟨rfl, h⟩
    · exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right ln (by positivity))
    · rw [pow_zero, mul_one]; exact le_trans (by norm_num) h
  have hi5 : val (m * φ) < 2 ^ (eL + 1) := by
    rcases hk with ⟨rfl, h⟩ | ⟨rfl, -⟩
    · refine lt_of_lt_of_le ?_ (l1.trans L2.le)
      rw [w5]
      have h1 := mul_lt_mul_of_pos_right h (by positivity : (0 : ℝ) < 2 ^ 200)
      have h2 := mul_le_mul_of_nonneg_right cc0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 121)
      have n : (1 : ℝ) / 2 ^ 800 * 2 ^ 200 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 121) := by norm_num
      linarith only [h1, h2, n]
    · rw [w5, pow_zero, mul_one]; exact mL.trans L2
  obtain ⟨e2, fe, we, E1, E2, -, -⟩ := pw2_spec f g5 (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) lo5)
  have i1 : e2 ≤ eL := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (E1.trans_lt hi5); omega
  have i2 : -875 ≤ e2 := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (lo5.trans_lt E2); omega
  have i3 : eL ≤ -118 := by
    refine (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (L1.trans (L3.trans (le_of_eq (by norm_num))))
  obtain ⟨g7, w7⟩ := div_p2 fL fe wL we (by omega) (by omega)
  have s0 : (0 : ℝ) < 2 ^ (eL - e2) := by positivity
  have s1 : (1 : ℝ) ≤ 2 ^ (eL - e2) := one_le_zpow₀ (by norm_num) (by omega)
  have spl : ∀ z : ℝ, z * 2 ^ (eL - e2) = z / 2 ^ e2 * 2 ^ eL := fun z => by rw [zpow_sub₀ (by norm_num)]; ring
  have pe : (0 : ℝ) < 2 ^ e2 := by positivity
  have pL : (0 : ℝ) < 2 ^ eL := by positivity
  have M1 : 2 ^ eL ≤ val (m * φ) * 2 ^ (eL - e2) := by
    rw [spl]; exact le_mul_of_one_le_left pL.le (by rw [le_div_iff₀ pe, one_mul]; exact E1)
  have M2 : val (m * φ) * 2 ^ (eL - e2) ≤ 2 * 2 ^ eL := by
    rw [spl]; exact mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ pe]; rw [zpow_add_one₀ (by norm_num)] at E2; linarith only [E2]) pL.le
  have sc := fun {z : Binary64} (fz : Fin64 z) => Mathri.Special.RootFaithful.onGrid_scale_up (onGrid_val fz) (by omega : 0 ≤ eL - e2)
  have Mp : 0 < val (m * φ) * 2 ^ (eL - e2) := pL.trans_le M1
  have Mb : val (m * φ) * 2 ^ (eL - e2) ≤ 1 := by
    have n : (2 : ℝ) * (1 / 2 ^ 118) ≤ 1 := by norm_num
    linarith only [M2, L1, L3, n]
  obtain ⟨g8, w8⟩ := mul_p2 g5 g7 w7 (sc g5) (by rw [abs_of_pos Mp]; exact Mb.trans (by norm_num))
  have qp : 0 < val (q * φ) * 2 ^ (eL - e2) := by rw [w6]; positivity
  have qb : val (q * φ) * 2 ^ (eL - e2) ≤ 2 ^ 1000 := by
    have h1 := mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℝ) ≤ 2 ^ k * 2 ^ (eL - e2))
    rw [show 4100 * (val m / val c) * (2 ^ k * 2 ^ (eL - e2)) = val m * 2 ^ k * 2 ^ (eL - e2) * (4096 / val c) * (4100 / 4096) by ring, ← w5] at h1
    have h2 := mul_le_mul Mb p1 p0.le zero_le_one
    rw [w6]
    have n : (1 : ℝ) * 2 ^ 112 * (4100 / 4096) ≤ 2 ^ 1000 := by norm_num
    linarith only [h1, h2, n]
  obtain ⟨g9, w9⟩ := mul_p2 g6 g7 w7 (sc g6) (by rw [abs_of_pos qp]; exact qb)
  refine ⟨2 ^ k * 2 ^ (eL - e2), ?_, g8, g9, by rw [w8, w5]; ring, by rw [w9, w6]; ring, ?_, ?_⟩
  · have := mul_le_mul k2 s1 zero_le_one (by positivity); linarith only [this]
  · rw [w8]; refine le_trans ?_ M1
    rw [zpow_add_one₀ (by norm_num)] at L2
    linarith only [L2, l1]
  · rw [w8]; refine M2.trans ?_
    linarith only [L1, l2]

/-- One orientation: `P = I_y(X, m)`, `m` far below `X`. -/
private theorem one_side (f : Bool) {X m q ql r rl : Binary64} {P y : ℝ} (fX : Fin64 X) (fm : Fin64 m) (X0 : 1 / 2 ^ 100 ≤ val X) (X1 : val X ≤ 2 ^ 300)
    (m0 : 0 < val m) (R : Root (val X) (val m) P y) (hq : PQ P q ql r rl) :
    ∃ c M U : Binary64, (if (decide (X < (d64 0x3ff0000000000000))) = true then X else (d64 0x3ff0000000000000)) = c ∧
      (bnd ((c * c) * (d64 0x3870000000000000)) fun L => bnd (if (decide (m < (d64 0xdf0000000000000))) = true then (d64 0x4c70000000000000) else (d64 0x3ff0000000000000)) fun f1 =>
        bnd (m * f1) fun m2 => bnd ((pw2T f L) / (pw2T f m2)) fun s1 => (m2 * s1, (q * f1) * s1)) = (M, U) ∧
      (val m < val ((c * c) * (d64 0x3870000000000000)) →
        ((decide (q < (m * ((d64 0x40b0000000000000) / c)))) = true → Fin64 M ∧ 0 < val M ∧ val M ≤ val X / 4 ∧ val M ≤ 1 ∧ (min (val X) 1) ^ 2 / 2 ^ 122 ≤ val M ∧
          PQ (val U) U (d64 0x0) (t2s (d64 0x3ff0000000000000) (-U)).1 (t2s (d64 0x3ff0000000000000) (-U)).2 ∧
          ∃ Y, Root (val X) (val M) (val U) Y ∧ Nx (1 / 2 ^ 80) y Y) ∧
        (¬ (decide (q < (m * ((d64 0x40b0000000000000) / c)))) = true → 1 - y ≤ 1 / 2 ^ 1100)) := by
  obtain ⟨y0, y1, eP⟩ := R
  have X0' : 0 < val X := lt_of_lt_of_le (by positivity) X0
  have fq : Fin64 q := hq.hd.fv
  have sh : |val ql| ≤ |val q| / 2 ^ 53 := hq.np
  have e := hq.ep
  have r0 : 0 < P := lt_of_lt_of_le (by positivity) hq.p0
  have r1 : P < 1 := by linarith only [hq.q0, (by positivity : (0 : ℝ) < 1 / 2 ^ 1075)]
  have q0 : 0 < val q := by
    by_contra c
    rw [abs_of_nonpos (not_lt.1 c)] at sh
    linarith only [(abs_le.1 sh).2, e, not_lt.1 c, r0]
  rw [abs_of_pos q0] at sh
  have sh' := abs_le.1 sh
  have hx : val q ≤ 1 / 4 → val q = P := fun h => (hq.hd.lo (by
    by_contra k
    linarith only [(hq.hd.hi (not_le.1 k)).2, h, sh'.2, e])).1
  obtain ⟨c, M, U, h1, h2, fc, vc, H⟩ := nums f fX fm fq X0 m0 q0 (by linarith only [sh'.1, e, r1, q0])
  refine ⟨c, M, U, h1, h2, fun mL => ?_⟩
  obtain ⟨H1, ft, H2⟩ := H mL
  have c0 : 1 / 2 ^ 100 ≤ val c := by rw [vc]; exact le_min X0 (by norm_num)
  have c1 : val c ≤ 1 := by rw [vc]; exact min_le_right _ _
  have cX : val c ≤ val X := by rw [vc]; exact min_le_left _ _
  have cp : 0 < val c := lt_of_lt_of_le (by positivity) c0
  have cc := mul_le_mul_of_nonneg_left c1 cp.le
  have mb : val m ≤ 4 * (val c) ^ 2 / 2 ^ 120 := by
    obtain ⟨c', ec, -, -, -, -, l2⟩ := capL fX X0
    rw [h1] at ec
    rw [← ec] at l2
    linarith only [l2, mL, mul_pos cp cp]
  have S : Szs (val X) (val c) (val m) := ⟨c0, c1, cX, X1, m0, mb⟩
  constructor
  · intro h
    obtain ⟨u1, s, s1, fM, fU, vM, vU, M0, M1⟩ := H1 ((lt_iff fq ft).1 (of_decide_eq_true h))
    have Mp : 0 < val M := by rw [vM]; exact mul_pos m0 (by linarith only [s1])
    have S' : Szs (val X) (val c) (val M) := ⟨c0, c1, cX, X1, Mp, M1⟩
    have sq : 4 * (val c) ^ 2 / 2 ^ 120 ≤ 1 / 2 ^ 118 * val c := by linarith only [cc]
    have u2 : val q ≤ 1 / 4 := by
      refine u1.trans ?_
      rw [div_le_iff₀ cp]
      linarith only [mb, sq, cp]
    have eq := hx u2
    obtain ⟨Y, RY, N1, N2⟩ := raise_root S S' (by rw [vM]; exact le_mul_of_one_le_right m0.le s1) y0 y1 (by rw [eP, ← eq]; exact u1)
    have eU : val M / val m * betainc (val X) (val m) y = val U := by rw [eP, ← eq, vM, vU]; field_simp
    rw [eU] at RY
    have U0 : 0 < val U := by rw [vU]; exact mul_pos q0 (by linarith only [s1])
    have U1 : val U ≤ 1 / 8 := by
      have h1 := mul_le_mul_of_nonneg_right u1 (by linarith only [s1] : 0 ≤ s)
      rw [show 4100 * val m / val c * s = 4100 * (val m * s) / val c by ring, ← vM, ← vU] at h1
      refine h1.trans ?_
      rw [div_le_iff₀ cp]
      linarith only [M1, sq, cp]
    obtain ⟨fz, vz⟩ := of_decodes (w := 0x0) (q := 0) (by decide +kernel)
    obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    push_cast at vz v1
    have vn := val_neg fU
    obtain ⟨o0, o1, T⟩ := t2s_x f1 (neg_fin fU) (by rw [v1, abs_one]; norm_num) (by rw [vn, abs_neg, abs_of_pos U0]; exact U1.trans (by norm_num))
    have Ts := T.sum
    have Te := T.err
    rw [v1, vn] at Ts
    have big : 1 / 2 < val (t2s (d64 0x3ff0000000000000) (-U)).1 := by
      by_contra k
      have k := not_lt.1 k
      have t2 := (abs_le.1 Te).2
      rcases le_total 0 (val (t2s (d64 0x3ff0000000000000) (-U)).1) with k2 | k2
      · rw [abs_of_nonneg k2] at t2; linarith only [t2, Ts, U1, k]
      · rw [abs_of_nonpos k2] at t2; linarith only [t2, Ts, U1, k2]
    refine ⟨fM, Mp, by linarith only [M1, sq, cX, cp], by linarith only [M1, sq, c1, cp], by rw [← vc]; exact M0,
      ⟨⟨fU, o0, fun _ => ⟨rfl, by linarith only [U1]⟩, fun k => by linarith only [k, big, U1]⟩, fz, o1, ?_, Te, by rw [vz, add_zero], by linarith only [Ts], ?_, ?_⟩, Y, RY, N1, N2⟩
    · show |val (d64 _)| ≤ _
      rw [vz, abs_zero]; positivity
    · refine hq.p0.trans ?_
      rw [← eq, vU]; exact le_mul_of_one_le_right q0.le s1
    · exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2) (by linarith only [U1])
  · intro h
    rw [decide_eq_true_eq, lt_iff fq ft, not_lt] at h
    refine top_near S y0 y1 ?_
    have := H2 h
    rw [eP]
    rw [mul_div_assoc] at this ⊢
    have mc : 0 < val m / val c := div_pos m0 cp
    linarith only [this, sh'.1, e, q0, mc]

/-- Two steps next to the root. -/
private theorem Nx.via {x X y : ℝ} (h : Nx (1 / 2 ^ 80) x X) (g : Nx (1 / 2 ^ 61) x y) : Nx (1 / 2 ^ 60) X y := by
  have a1 := abs_le.1 h.1
  have a2 := abs_le.1 h.2
  have b1 := abs_le.1 g.1
  have b2 := abs_le.1 g.2
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]

/-- **One parameter far below the other.** -/
theorem scR_spec (f : Bool) (I : InvOk f) {a b vh vl wh wl : Binary64} {P x y : ℝ} (fa : Fin64 a) (fb : Fin64 b) (a0 : 0 < val a) (b0 : 0 < val b)
    (mx0 : 1 / 2 ^ 100 ≤ max (val a) (val b)) (mx1 : max (val a) (val b) ≤ 2 ^ 91) (R : Root (val a) (val b) P x) (H : PQ P vh vl wh wl) (N : Nx (1 / 2 ^ 61) x y)
    (sm : ∀ X m c : Binary64, (val b < val a → X = a ∧ m = b) → (¬ val b < val a → X = b ∧ m = a) →
      (if (decide (X < (d64 0x3ff0000000000000))) = true then X else (d64 0x3ff0000000000000)) = c → val m < val ((c * c) * (d64 0x3870000000000000))) :
    EncI (scRT f a b vh vl wh wl) y := by
  obtain ⟨x0, x1, -⟩ := id R
  have B : (2 : ℝ) ^ 91 ≤ 2 ^ 300 := by norm_num
  have ends : 1 / 2 ^ 1099 ≤ 7 * ulp y := by
    have u74 := ulp64_ge_min y
    refine le_trans (by norm_num) (mul_le_mul_of_nonneg_left u74 (by norm_num : (0 : ℝ) ≤ 7))
  have n1 := abs_le.1 N.1
  have n2 := abs_le.1 N.2
  by_cases c : val b < val a
  · have hc := decide_eq_true ((lt_iff fb fa).2 c)
    rw [max_eq_left c.le] at mx0 mx1
    obtain ⟨c', M, U, h1, h2, S⟩ := one_side f fa fb mx0 (mx1.trans B) b0 R H
    obtain ⟨S1, S2⟩ := S (sm a b c' (fun _ => ⟨rfl, rfl⟩) (fun k => absurd c k) h1)
    have E : scRT f a b vh vl wh wl = if (if (decide (vh < (b * ((d64 0x40b0000000000000) / c')))) = true then false else true) = true then d64 0x8000000000000000 else
        invT f a M U (d64 0x0) (t2s (d64 0x3ff0000000000000) (-U)).1 (t2s (d64 0x3ff0000000000000) (-U)).2 := by
      have e1 := congrArg Prod.fst h2
      have e2 := congrArg Prod.snd h2
      dsimp only at e1 e2
      subst e1 e2 h1
      unfold scRT
      rw [hc]; rfl
    rw [E]
    by_cases k : decide (vh < (b * ((d64 0x40b0000000000000) / c'))) = true
    · rw [ite_eq_left k, ite_eq_right (by decide)]
      obtain ⟨fM, Mp, M4, M1, M0, Q, X, RX, NX⟩ := S1 k
      have Ma : val M ≤ val a := by linarith only [M4, a0]
      exact I a M U _ _ _ _ X y fa fM ⟨a0, Mp, by rw [max_eq_left Ma]; exact mx0, by rw [max_eq_left Ma, min_eq_right Ma]; exact M0,
        by rw [max_eq_left Ma]; exact mx1.trans B, fun _ => by rw [max_eq_left Ma]; exact mx1, by
          rw [min_eq_right Ma]; exact lt_of_le_of_lt M1 (by norm_num)⟩ RX Q (NX.via N)
    · rw [ite_eq_right k, ite_eq_left rfl]
      obtain ⟨fz, vz⟩ := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)
      push_cast at vz
      have := S2 k
      have E7 : |1 + val (d64 0x8000000000000000) - y| ≤ 7 * ulp y := by
        refine le_trans ?_ ends
        rw [vz, add_zero, abs_le]
        constructor <;> linarith only [this, n2.1, n2.2, x1]
      exact ⟨fz, by rw [vz, abs_zero]; norm_num, .inr ⟨by decide +kernel, vz.le, by linarith only [E7, ulp_pos64 y], fun _ => E7⟩⟩
  · have hc : decide (b < a) = false := by rw [decide_eq_false_iff_not, lt_iff fb fa]; exact c
    have c2 := not_lt.1 c
    rw [max_eq_right c2] at mx0 mx1
    obtain ⟨c', M, U, h1, h2, S⟩ := one_side f fb fa mx0 (mx1.trans B) a0 (R.symm a0 b0) H.symm
    obtain ⟨S1, S2⟩ := S (sm b a c' (fun k => absurd k c) (fun _ => ⟨rfl, rfl⟩) h1)
    rw [sub_sub_cancel] at S2
    have E : scRT f a b vh vl wh wl = if (if (decide (wh < (a * ((d64 0x40b0000000000000) / c')))) = true then false else true) = true then d64 0x0 else
        invT f M b (t2s (d64 0x3ff0000000000000) (-U)).1 (t2s (d64 0x3ff0000000000000) (-U)).2 U (d64 0x0) := by
      have e1 := congrArg Prod.fst h2
      have e2 := congrArg Prod.snd h2
      dsimp only at e1 e2
      subst e1 e2 h1
      unfold scRT
      rw [hc]; rfl
    rw [E]
    by_cases k : decide (wh < (a * ((d64 0x40b0000000000000) / c'))) = true
    · rw [ite_eq_left k, ite_eq_right (by decide)]
      obtain ⟨fM, Mp, M4, M1, M0, Q, X, RX, NX⟩ := S1 k
      have Ma : val M ≤ val b := by linarith only [M4, b0]
      have NX' := NX.symm
      rw [sub_sub_cancel] at NX'
      exact I M b _ _ U _ _ (1 - X) y fM fb ⟨Mp, b0, by rw [max_eq_right Ma]; exact mx0, by rw [max_eq_right Ma, min_eq_left Ma]; exact M0,
        by rw [max_eq_right Ma]; exact mx1.trans B, fun _ => by rw [max_eq_right Ma]; exact mx1, by
          rw [min_eq_left Ma]; exact lt_of_le_of_lt M1 (by norm_num)⟩ (RX.symm b0 Mp) Q.symm (NX'.via N)
    · rw [ite_eq_right k, ite_eq_left rfl]
      obtain ⟨fz, vz⟩ := of_decodes (w := 0x0) (q := 0) (by decide +kernel)
      push_cast at vz
      have := S2 k
      have key : |val (d64 0) - y| ≤ 7 * ulp y := by
        refine le_trans ?_ ends
        rw [vz, zero_sub, abs_neg, abs_le]
        constructor <;> linarith only [this, n1.1, n1.2, x0]
      have u0 := ulp_pos64 y
      exact ⟨fz, by rw [vz, abs_zero]; norm_num, .inl ⟨by decide +kernel, vz.ge, by linarith only [key, u0], fun _ => by linarith only [key, u0]⟩⟩

end Mathri.Special.BetaincInv.F64
