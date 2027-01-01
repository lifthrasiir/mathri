/-
**The S row** (`lowS_spec`): the uniform form near the mean from the numbers the program starts from.
-/
module

public import Mathri.Special.BetaincReg.F64.LowIn
public import Mathri.Special.BetaincReg.F64.LowT
public import Mathri.Special.BetaincReg.F64.SRow
import Mathri.Special.BetaincReg.F64.LowS
import Mathri.Special.BetaincReg.F64.LowStep
import Mathri.Special.BetaincReg.F64.SReal
import Mathri.Special.BetaincReg.F64.UniChain
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

/-- The S row from the exponent `E`. -/
noncomputable def lowS (b : Bool) (E : Pair) (a c as cs : Binary64) (x y ds r : Pair) : Pair × BitVec 64 :=
  sLow b E (ltC b (ldC a c)) (ldM as cs r) (ltW (ldW as cs x y ds)) (ltG (ldC a c))

variable {a c as cs : Binary64} {x y d ds r E : Pair} {s X D D0 D1 : ℝ}

/-- `sLow_spec` from the computed `c`, `w` and the test. -/
private theorem core (b : Bool) (h : LowIn a c as cs x y d ds r s X D D0 D1) (a32 : 32 ≤ val a) (c32 : 32 ≤ val c) {w0 : ℝ} (n0 : w0 ≤ 0)
    (fw : Fin64 (ldW as cs x y ds))
    (hw : |val (ldW as cs x y ds) - w0| ≤ 5001 / 1000 / 2 ^ 53 * |w0| + 1 / 2 ^ 99 * uc (val a) (val c) + 1 / 2 ^ 1074)
    (t : ltT (ldC a c) (ldW as cs x y ds))
    (hE : -(3 / 20) < w0 → Da (1 / 2 ^ 66 * ue (val a) (val c) w0 + 1 / 2 ^ 100 * √(ue (val a) (val c) w0) + 1 / 2 ^ 198) E (ue (val a) (val c) w0)) :
    -(3 / 20) < w0 ∧ ue (val a) (val c) w0 ≤ 16 ∧ ∃ K : ℤ, ((lowS b E a c as cs x y ds r).2.toNat : ℤ) = K + 2048 ∧ -26 ≤ K ∧ K ≤ 1 ∧
      betainc (val a) (val c) (ux (val a) (val c) w0) ≤ 54 / 100 ∧
      Real.exp (-ue (val a) (val c) w0) / 50 ≤ betainc (val a) (val c) (ux (val a) (val c) w0) ∧
      Da ((if 1 / 2 < betainc (val a) (val c) (ux (val a) (val c) w0) then 44 / 10 else 694 / 100) / 2 ^ 53 *
        (betainc (val a) (val c) (ux (val a) (val c) w0) / 2 ^ K)) (lowS b E a c as cs x y ds r).1 (betainc (val a) (val c) (ux (val a) (val c) w0) / 2 ^ K) := by
  have ap : 0 < val a := by linarith only [a32]
  have cp : 0 < val c := by linarith only [c32]
  have Cp := c_pos ap cp
  have C1 : uc (val a) (val c) ≤ 1 / 16 := by simpa using c_mul (w := 0) a32 c32 (by norm_num) le_rfl
  have C0 : 1 / 2 ^ 1024 ≤ uc (val a) (val c) := by
    have := one_div_le_one_div_of_le ap (val_le_1024 h.fa)
    have : 0 < 1 / val c := by positivity
    unfold uc; linarith
  obtain ⟨fc', ec'⟩ := ldC_ok h.fa h.fc h.a0 h.c0
  obtain ⟨t1, t2, -⟩ := ltT_ok fc' fw ec' C0 C1 hw n0 t
  obtain ⟨fC, eC⟩ := ltC_ok b fc' ec' Cp C1
  obtain ⟨fM, eM⟩ := ldM_ok h.fas h.fcs h.vas h.vcs h.s0 h.a0 h.c0 h.a1 h.c1 h.hr h.nr
  obtain ⟨fW, eW⟩ := ltW_ok fw C1 hw (abs_le.2 ⟨t1.le, by linarith only [n0]⟩)
  obtain ⟨fG, eG⟩ := ltG_ok fc' ec' C0 C1
  exact ⟨t1, (ue_16 ap cp t1.le n0 t2).1.trans (by norm_num), sLow_spec b a32 c32 t1 n0 t2 (hE t1) fC fM fW fG eC eM eW eG⟩

private theorem exp16 {u : ℝ} (h : u ≤ 16) : 1 / 2 ^ 40 ≤ Real.exp (-u) / 50 := by
  have e1 := Real.exp_one_lt_d9
  have a : Real.exp 16 ≤ 3 ^ 16 := by
    rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [e1]) 16
  have b : 1 / 3 ^ 16 ≤ Real.exp (-u) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos u) ((Real.exp_le_exp.2 h).trans a)
  linarith only [b, (by norm_num : (50 : ℝ) * (1 / 2 ^ 40) ≤ 1 / 3 ^ 16)]

private theorem low_div {I : ℝ} {K : ℤ} (k : K ≤ 1) (h : 1 / 2 ^ 40 ≤ I) : 1 / 2 ^ 890 ≤ I / 2 ^ K := by
  have p : (0 : ℝ) < 2 ^ K := by positivity
  have q : (2 : ℝ) ^ K ≤ 2 := (zpow_le_zpow_right₀ (by norm_num) k).trans (le_of_eq (by norm_num))
  rw [le_div_iff₀ p]
  linarith only [h, mul_le_mul_of_nonneg_left q (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 890), (by norm_num : (1 : ℝ) / 2 ^ 890 * 2 ≤ 1 / 2 ^ 40)]

/-- **The S row.** -/
theorem lowS_spec (b : Bool) (h : LowIn a c as cs x y d ds r s X D D0 D1) (a32 : 32 ≤ val a) (c32 : 32 ≤ val c)
    (hΦ : lPhi (val a) (val c) D ≤ 1250) (t : ltT (ldC a c) (ldW as cs x y ds))
    (hE : Da (1 / 2 ^ 66 * lPhi (val a) (val c) D + 1 / 2 ^ 101 * (|D / val a| + |(-D / val c)|) + 5 / 2 ^ 201) E (lPhi (val a) (val c) D)) :
    ∃ K : ℤ, ((lowS b E a c as cs x y ds r).2.toNat : ℤ) = K + 2048 ∧ -26 ≤ K ∧ K ≤ 1 ∧ betainc (val a) (val c) X ≤ 55 / 100 ∧
      Da ((if 1 / 2 + 1 / 2 ^ 90 < betainc (val a) (val c) X then 441 / 100 else 695 / 100) / 2 ^ 53 * (betainc (val a) (val c) X / 2 ^ K))
        (lowS b E a c as cs x y ds r).1 (betainc (val a) (val c) X / 2 ^ K) ∧ 1 / 2 ^ 890 ≤ betainc (val a) (val c) X / 2 ^ K := by
  have ap : 0 < val a := by linarith only [a32]
  have cp : 0 < val c := by linarith only [c32]
  have Cp := c_pos ap cp
  obtain ⟨p1, -, -⟩ := h.pos
  obtain ⟨g1, -, -, -, -, -, -, -, gU, gV⟩ := h.sizes hΦ
  obtain ⟨Yp, fw, ew⟩ := ldW_ok h.fas h.fcs h.vas h.vcs h.s0 h.a0 h.c0 h.a1 h.c1 h.hx h.nx h.hy h.ny h.x0 h.x1 h.hds h.nds h.e1
    (g1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨sx, sE⟩ := ue_split ap cp h.x0 h.x1 h.hD (w := D / (val c * X + val a * (1 - X))) rfl
  have sE' : ue (val a) (val c) (D / (val c * X + val a * (1 - X))) = lPhi (val a) (val c) D := sE
  obtain ⟨Y, hY⟩ : ∃ Y, Y = val c * X + val a * (1 - X) := ⟨_, rfl⟩
  rw [← hY] at Yp ew sx sE'
  have e74 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1074 := by norm_num
  have z74 : (0 : ℝ) ≤ 1 / 2 ^ 1075 := by positivity
  rcases le_total D 0 with D0' | D0'
  · -- below the mean
    have n0 : D / Y ≤ 0 := div_nonpos_of_nonpos_of_nonneg D0' Yp.le
    obtain ⟨t1, u16, K, k1, k2, k3, k4, k5, k6⟩ := core b h a32 c32 n0 fw
      (ew.trans (by norm_num at Cp ⊢; generalize (1 : ℝ) / 2 ^ 1075 = q at *; linarith only [Cp, e74])) t (fun t1 => by
      rw [sE']
      refine hE.mono ?_
      -- `|U|, |V| ≤ 1/2`
      have aw : |D / Y| ≤ 3 / 20 := abs_le.2 ⟨t1.le, by linarith only [n0]⟩
      have aD : |D| ≤ 3 / 20 * Y := by rw [abs_div, abs_of_pos Yp, div_le_iff₀ Yp] at aw; exact aw
      have Dn : |D| = -D := abs_of_nonpos D0'
      have cX : 0 < val c * X := mul_pos cp h.x0
      have aY : 0 < val a * (1 - X) := mul_pos ap (sub_pos.2 h.x1)
      have DX := h.hD
      rw [Dn] at aD
      -- `D = cX - a(1-X)`
      have u : |D / val a| ≤ 4 / 5 := by
        rw [abs_div, abs_of_pos ap, div_le_iff₀ ap, Dn]
        have := mul_pos ap h.x0
        linarith only [aD, hY, DX, this, cX, aY]
      have v : |(-D / val c)| ≤ 4 / 5 := by
        rw [abs_div, abs_neg, abs_of_pos cp, div_le_iff₀ cp, Dn]
        have := mul_pos cp (sub_pos.2 h.x1)
        linarith only [aD, hY, DX, this, cX, aY]
      have q := add_le_add (gU u) (gV v)
      norm_num at q ⊢; linarith only [q])
    rw [sx] at k4 k5 k6
    refine ⟨K, k1, k2, k3, k4.trans (by norm_num), k6.mono ?_, low_div k3 (le_trans (exp16 u16) k5)⟩
    have V0 := betainc_nonneg ap cp h.x0.le h.x1.le
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
    split_ifs with c1 c2 c2
    · norm_num
    · norm_num
    · exact absurd (lt_trans (by norm_num) c2) c1
    · norm_num
  · -- a little above
    have hC : D / Y ≤ 1 / 2 ^ 106 * uc (val a) (val c) := by
      have iY : 1 / Y ≤ uc (val a) (val c) := by
        have cX : 0 < val c * X := mul_pos cp h.x0
        have aY : 0 < val a * (1 - X) := mul_pos ap (sub_pos.2 h.x1)
        unfold uc
        rw [div_le_iff₀ Yp, hY, show (1 / val a + 1 / val c) * (val c * X + val a * (1 - X)) =
          X + (1 - X) + 1 / val a * (val c * X) + 1 / val c * (val a * (1 - X)) by field_simp; ring]
        have := mul_pos (one_div_pos.2 ap) cX
        have := mul_pos (one_div_pos.2 cp) aY
        linarith
      have := mul_le_mul p1 iY (by positivity) (by positivity)
      rwa [mul_one_div] at this
    have w0 : 0 ≤ D / Y := div_nonneg D0' Yp.le
    have C1 : uc (val a) (val c) ≤ 1 / 16 := by simpa using c_mul (w := 0) a32 c32 (by norm_num) le_rfl
    have hw : |val (ldW as cs x y ds) - 0| ≤ 5001 / 1000 / 2 ^ 53 * |(0 : ℝ)| + 1 / 2 ^ 99 * uc (val a) (val c) + 1 / 2 ^ 1074 := by
      have t := (abs_sub_le (val (ldW as cs x y ds)) (D / Y) 0).trans (add_le_add ew (le_of_eq (by rw [sub_zero])))
      refine t.trans ?_
      rw [abs_of_nonneg w0, abs_zero]
      generalize (1 : ℝ) / 2 ^ 1075 = q at *
      norm_num at hC ⊢; linarith only [hC, e74, Cp, w0]
    obtain ⟨-, -, K, k1, k2, k3, k4, k5, k6⟩ := core b h a32 c32 le_rfl fw hw t (fun _ => by
      rw [ue_zero, Real.sqrt_zero]
      -- the exponent is tiny
      have aD : |D| ≤ 1 / 2 ^ 106 := by rw [abs_of_nonneg D0']; exact p1
      have sm : ∀ {z U : ℝ}, 32 ≤ z → |U| = |D| / z → |U| ≤ 1 / 2 ^ 111 ∧ |z * (U - Real.log (1 + U))| ≤ 1 / 2 ^ 215 := fun {z U} hz hU => by
        have zp : 0 < z := by linarith only [hz]
        have u1 : |U| ≤ 1 / 2 ^ 111 := by
          rw [hU, div_le_iff₀ zp]
          have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 111)
          norm_num at aD this ⊢; linarith only [aD, this]
        have u2 : |U| ≤ 4097 / 65536 := u1.trans (by norm_num)
        refine ⟨u1, ?_⟩
        have n := phi_near u2
        have p := (phP_lip (x := -U) (y := 0) (by rw [abs_neg]; linarith only [u2]) (by norm_num)).1
        have n2 : |U - Real.log (1 + U)| ≤ U ^ 2 := by
          have t := (abs_sub_abs_le_abs_sub (U - Real.log (1 + U)) (U ^ 2 * phP (-U))).trans n
          rw [abs_mul, abs_of_nonneg (sq_nonneg U)] at t
          have m := mul_le_mul_of_nonneg_left p (sq_nonneg U)
          norm_num at t; linarith only [t, m, sq_nonneg U]
        rw [abs_mul, abs_of_pos zp]
        refine (mul_le_mul_of_nonneg_left n2 zp.le).trans ?_
        rw [← sq_abs, hU, show z * (|D| / z) ^ 2 = |D| * (|D| / z) by field_simp, ← hU]
        exact (mul_le_mul aD u1 (abs_nonneg _) (by positivity)).trans (by norm_num)
      obtain ⟨m1, m2⟩ := sm a32 (U := D / val a) (by rw [abs_div, abs_of_pos ap])
      obtain ⟨m3, m4⟩ := sm c32 (U := -D / val c) (by rw [abs_div, abs_neg, abs_of_pos cp])
      have P : |lPhi (val a) (val c) D - 0| ≤ 1 / 2 ^ 214 := by
        rw [sub_zero]; unfold lPhi
        exact ((abs_add_le _ _).trans (add_le_add m2 m4)).trans (by norm_num)
      have P' := (le_abs_self _).trans ((congrArg abs (sub_zero (lPhi (val a) (val c) D))).symm.le.trans P)
      refine Da.mono ⟨hE.fh, hE.fl, hE.sh, (abs_sub_le _ (lPhi (val a) (val c) D) 0).trans (add_le_add hE.err P)⟩ ?_
      norm_num at m1 m3 P' ⊢; linarith only [m1, m3, P'])
    rw [ue_zero, neg_zero, Real.exp_zero] at k5
    have w1 : D / Y ≤ 1 / 8 := hC.trans (by norm_num; linarith only [C1])
    obtain ⟨s1, s2⟩ := mean_step h.a0 h.c0 w0 w1
    rw [sx] at s1 s2
    have sC : D / Y / √(uc (val a) (val c)) ≤ 1 / 2 ^ 108 := by
      have q0 := Real.sqrt_pos.2 Cp
      have q1 : √(uc (val a) (val c)) ≤ 1 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; exact C1.trans (by norm_num)
      have q2 := Real.mul_self_sqrt Cp.le
      rw [div_le_iff₀ q0]
      refine hC.trans ?_
      nth_rw 1 [← q2]
      have := mul_le_mul_of_nonneg_right q1 q0.le
      norm_num at this ⊢; linarith only [this]
    have st := s2.trans sC
    clear hE hw ew sC s2
    generalize betainc (val a) (val c) (ux (val a) (val c) 0) = V0 at *
    generalize betainc (val a) (val c) X = V at *
    have kp : (0 : ℝ) < 2 ^ K := by positivity
    refine ⟨K, k1, k2, k3, by norm_num at st; linarith only [st, k4], ?_, low_div k3 (le_trans (le_trans (by norm_num) k5) s1)⟩
    have near : |V0 / 2 ^ K - V / 2 ^ K| ≤ 1 / 2 ^ 100 * (V / 2 ^ K) := by
      rw [← sub_div, abs_div, abs_of_pos kp, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ kp.le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 s1)]
      norm_num at st k5 ⊢; linarith only [st, k5, s1]
    refine Da.mono ⟨k6.fh, k6.fl, k6.sh, (abs_sub_le _ (V0 / 2 ^ K) _).trans (add_le_add k6.err near)⟩ ?_
    have V1 : V0 / 2 ^ K ≤ V / 2 ^ K := div_le_div_of_nonneg_right s1 kp.le
    have J0 : 0 ≤ V / 2 ^ K := div_nonneg (by linarith only [s1, k5]) kp.le
    generalize V0 / 2 ^ K = j0 at *
    generalize V / 2 ^ K = j at *
    split_ifs with c1 c2 c2
    · norm_num; linarith only [V1, J0]
    · norm_num; linarith only [V1, J0]
    · exfalso; norm_num at st c1 c2; linarith only [st, c1, c2]
    · norm_num; linarith only [V1, J0]

end Mathri.Special.BetaincReg.F64
