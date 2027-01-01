/-
The kernel's paths for both parameters below 8, `A = a + 8` (`ker0_both`): `I_x(a, B) = I_x(a+8, B) + D·p`.
-/
module

public import Mathri.Special.BetaincReg.F64.KerQ
import Mathri.Special.BetaincReg.F64.KerZ
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

variable {b : Bool} {St : StF} {a B : Binary64} {ap y x ys lS n E : Pair} {yx R : Binary64} {A X : ℝ}

/-- `y` is at least `2^-60`: nothing is scaled. -/
theorem bo_kt (h : KIn true a B ap y x yx A X) (p : KPre b B ap y R A X) (eR : R = (lamP ap B).1 * yx) : kt R = false := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x1a70000000000000) (q := 1 / 2 ^ 600) (by decide +kernel)
  push_cast at v1
  refine decide_eq_false fun k => ?_
  have hR := (abs_le.1 h.hR).1
  have fR := h.fR
  rw [← eR] at hR fR
  have k := (lt_iff fR f1).1 k
  rw [v1] at k
  have yb := h.yb rfl
  have l := mul_le_mul_of_nonneg_right p.L7 p.Y0.le
  have rX := mul_le_mul_of_nonneg_left (by linarith only [p.Y0] : X ≤ 1) p.R0.le
  linarith only [hR, k, yb, l, p.lY, rX, (by norm_num : (1 : ℝ) / 2 ^ 600 + 1 / 2 ^ 700 ≤ 1 / 2 ^ 62)]

/-- The front factor against `I_x(a, B)`. -/
theorem bo_front (h : KIn true a B ap y x yx A X) (p : KPre b B ap y R A X) (ht : kt R = false) {G' : ℝ}
    (hG : G' = (1 - (1 - X) * s300 (kt R)) ^ val a * (1 - X) ^ val B * Real.Gamma (A + val B) / (Real.Gamma A * Real.Gamma (1 + val B))) :
    betainc (val a) (val B) X = betainc A (val B) X + G' * s8V (val a) (val B) X ∧ G' * X ^ 8 = srT A (val B) (1 - X) ∧ 0 < G' := by
  have eA : A = val a + 8 := by have := h.eA; simpa using this
  have x1 : X < 1 := by linarith only [p.Y0]
  rw [ht] at hG
  simp only [s300, Bool.false_eq_true, ite_false, mul_one, sub_sub_cancel] at hG
  have A0 : 0 < A := by linarith only [h.A8]
  refine ⟨?_, ?_, ?_⟩
  · rw [inc_sum8 h.a0 p.B0 p.X0 x1, hG, eA, s8V]
  · rw [hG, srT_eq A0 p.B0, sub_sub_cancel, eA, Real.rpow_add p.X0, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  · have := Real.Gamma_pos_of_pos (by linarith only [A0, p.B0] : 0 < A + val B)
    have := Real.Gamma_pos_of_pos A0
    have := Real.Gamma_pos_of_pos (by linarith only [p.B0] : 0 < 1 + val B)
    rw [hG]
    exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos p.X0 _) (Real.rpow_pos_of_pos p.Y0 _)) ‹_›) (by positivity)

/-- The front factor's exponent, for `x` not small. -/
theorem bo_K (h : KIn true a B ap y x yx A X) (p : KPre b B ap y R A X) (hX3 : 3 / 10 ≤ X) {G : ℝ} {K : ℤ} (hG : 1 / 2 ^ 19 ≤ G)
    (e : G * 2 ^ K * X ^ 8 = srT A (val B) (1 - X)) : K ≤ 64 := by
  have A0 : 0 < A := by linarith only [h.A8]
  have x1 : 1 - X < 1 := by linarith only [p.X0]
  have T0 := srT_pos A0 p.B0 p.Y0 x1
  have I1 := betainc_le_one (a := val B) (b := A) p.B0 A0 p.Y0.le x1.le
  rw [inc_eq A0 p.B0 p.Y0 x1] at I1
  have s := mul_le_mul_of_nonneg_left (srS_one A0 p.B0 p.Y0 x1 0) T0.le
  have K0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  by_contra c
  have k : (2 : ℝ) ^ (64 : ℤ) ≤ 2 ^ K := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have x8 : (3 / 10 : ℝ) ^ 8 ≤ X ^ 8 := pow_le_pow_left₀ (by norm_num) hX3 8
  have m := mul_le_mul (mul_le_mul hG k (by positivity) (le_trans (by positivity) hG)) x8 (by positivity) (mul_nonneg (le_trans (by positivity) hG) K0.le)
  rw [e] at m
  have : (1 : ℝ) < 1 / 2 ^ 19 * 2 ^ (64 : ℤ) * (3 / 10) ^ 8 := by norm_num
  linarith only [m, this, s, I1]

/-- The exponent is not below the format where the value is not small. -/
theorem bo_X (h : KIn true a B ap y x yx A X) (p : KPre b B ap y R A X) (ht : kt R = false) (hX3 : 3 / 10 ≤ X) :
    -1700 ≤ frX (cN B) (val a) (val B) (Real.logb 2 (lm A (val B) * (1 - X))) (1 - (1 - X) * s300 (kt R)) := by
  obtain ⟨c8, -, -, cB, Bc⟩ := cR_spec h.fB p.B0 h.B8
  obtain ⟨-, k1, k2, -⟩ := kc_ok c8
  rw [ht]
  simp only [s300, Bool.false_eq_true, ite_false, mul_one, sub_sub_cancel]
  have l1 : -2 ≤ Real.logb 2 X := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) p.X0, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num; linarith only [hX3]
  have l2 : -60 ≤ Real.logb 2 (lm A (val B) * (1 - X)) := by
    have yb := h.yb rfl
    have := mul_le_mul_of_nonneg_right p.L7 p.Y0.le
    rw [Real.le_logb_iff_rpow_le (by norm_num) (mul_pos (by linarith only [p.L7]) p.Y0), show (-60 : ℝ) = ((-60 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    have e : (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 := by norm_num
    rw [e]; linarith only [this, yb]
  have a8 := h.a8 rfl
  have m1 := mul_le_mul_of_nonneg_right l1 h.a0.le
  have m2 := mul_le_mul_of_nonneg_right l2 p.B0.le
  have m3 := mul_le_mul_of_nonneg_left (by linarith only [Bc] : val B - cN B - 1 / 2 ≤ 1) k1
  unfold frX
  linarith only [m1, m2, m3, k2, a8, h.B8]

private theorem k0 : ((2048#64 : BitVec 64).toNat : ℤ) = 0 + 2048 := by decide

/-- The sum with `T`, the small form's value or `1 - I_y(B, A)`. -/
theorem w_sum (h : KIn true a B ap y x yx A X) (p : KPre b B ap y R A X) (ht : kt R = false) (hX3 : 3 / 10 ≤ X) {D : Binary64 × Binary64 × BitVec 64} {K : ℤ} {G : ℝ}
    (hD : FrOK a B R A X D K G) {w : Pair} (hw : Da (65 / 10 / 2 ^ 53 * betainc A (val B) X) w (betainc A (val B) X)) (W0 : 1 / 2 ^ 855 ≤ betainc A (val B) X) :
    KOK false ((pAd2 w (scP D.2.2 (pMul b (D.1, D.2.1) (s8F b (t2s a B) a B x)))).1, (pAd2 w (scP D.2.2 (pMul b (D.1, D.2.1) (s8F b (t2s a B) a B x)))).2, 2048#64, false)
      (betainc (val a) (val B) X) := by
  obtain ⟨c8, -, -, -, -⟩ := cR_spec h.fB p.B0 h.B8
  obtain ⟨k1, k2, k3, g0, g1, d, e⟩ := hD
  obtain ⟨e1, e2, -⟩ := bo_front h p ht e
  have x1 : X < 1 := by linarith only [p.Y0]
  have A0 : 0 < A := by linarith only [h.A8]
  have a8 := h.a8 rfl
  have rh := rho_le c8
  have r0 : (0 : ℝ) ≤ ggRho (cN B) := Nat.cast_nonneg _
  have K64 := bo_K h p hX3 g0 e2
  obtain ⟨s1, -, s3⟩ := s8F_spec b h.fa h.a0 a8 h.fB h.B0 h.B8.le (h.hx.mono (by norm_num)) p.X0 x1
  have m := bothW_spec b (η := 67 / 10) k1 k2 K64 hw (by
      have g := mul_pos (mul_pos (lt_of_lt_of_le (by positivity) g0 : 0 < G) (lt_of_lt_of_le (mul_pos p.B0 (by positivity))
        (s8V_low h.a0 a8 p.B0 h.B8.le p.X0) : 0 < s8V (val a) (val B) X))
        (zpow_pos (by norm_num : (0 : ℝ) < 2) K)
      have w0 : 0 < betainc A (val B) X := lt_of_lt_of_le (by positivity) W0
      linarith only [g, w0]) d (by positivity) (by linarith only [rh]) (by norm_num) g0 g1 s1 h.B0 (s8V_low h.a0 a8 p.B0 h.B8.le p.X0) s3 W0
    ((betainc_le_one A0 p.B0 p.X0.le x1.le).trans (by norm_num))
  have ev : betainc A (val B) X + G * s8V (val a) (val B) X * 2 ^ K = betainc (val a) (val B) X := by rw [e1]; ring
  rw [ev] at m
  have V0 := betainc_nonneg (a := val a) (b := val B) h.a0 p.B0 p.X0.le x1.le
  refine ⟨0, k0, by norm_num, by norm_num, m.fh, m.fl, m.sh, ?_, ?_, fun c => absurd c (by decide)⟩
  · refine m.hb ?_ ?_ ?_ _ <;> rw [abs_of_nonneg V0]
    · exact mul_le_mul_of_nonneg_right (by norm_num) V0
    · have s0 := (by have := p.B0; positivity : (0 : ℝ) ≤ val B / 2 ^ 18).trans (s8V_low h.a0 a8 p.B0 h.B8.le p.X0)
      have := mul_nonneg (mul_nonneg ((by positivity : (0 : ℝ) ≤ 1 / 2 ^ 19).trans g0) s0) (zpow_pos (by norm_num : (0 : ℝ) < 2) K).le
      rw [← ev]
      linarith only [this, W0, (by norm_num : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 855)]
    · exact (betainc_le_one h.a0 p.B0 p.X0.le x1.le).trans (one_le_pow₀ (by norm_num))
  rw [zpow_zero, mul_one]
  linarith only [m.err, V0, (by positivity : (0 : ℝ) < 1 / 2 ^ 1500)]

/-- `1 - I_y(B, A)` from the series. -/
theorem w_ser (h : KIn true a B ap y x yx A X) (p : KPre b B ap y R A X) (eR : R = (lamP ap B).1 * yx) (ht : kt R = false) (B1 : 1 ≤ val B) (hP : val R ≤ val B)
    (eys : ys = pSd y (w300 (kt R))) {D : Binary64 × Binary64 × BitVec 64} {K : ℤ} {G : ℝ} (hD : FrOK a B R A X D K G) :
    Da (65 / 10 / 2 ^ 53 * betainc A (val B) X) (pAd2 (d64 0x3ff0000000000000, d64 0) (scP D.2.2 (pNeg (pMul b (pMul b (D.1, D.2.1) (seF b ap B ys)) (x8P b x)))))
      (betainc A (val B) X) ∧ 1 / 2 ^ 855 ≤ betainc A (val B) X := by
  obtain ⟨c8, -, -, cB, Bc⟩ := cR_spec h.fB p.B0 h.B8
  obtain ⟨k1, k2, k3, g0, g1, d, e⟩ := hD
  obtain ⟨-, e2, -⟩ := bo_front h p ht e
  obtain ⟨Y7, hs⟩ := P_parts h p eR B1 hP
  have hX3 : 3 / 10 ≤ X := by linarith only [Y7]
  have K64 := bo_K h p hX3 g0 e2
  have A0 : 0 < A := by linarith only [h.A8]
  have x1 : 1 - X < 1 := by linarith only [p.X0]
  have hy := p.hy
  have ny := p.ny
  rw [← eys, ht] at hy
  rw [← eys] at ny
  simp only [s300, Bool.false_eq_true, ite_false, mul_one] at hy
  have S1 := srS_one A0 p.B0 p.Y0 x1 0
  have S2 : srS A (val B) (1 - X) 0 ≤ 1 / (1 - 95 / 100) := srS_le A0 p.B0 p.Y0 x1 (by norm_num) fun j _ => by
    rw [srr, div_le_iff₀ (by linarith only [p.B0, (j.cast_nonneg : (0 : ℝ) ≤ j)])]
    have := hs j
    linarith only [this]
  have hr : 2 * (A + (val B - 1) / 2) * (1 - X) ≤ val B * (1 + 1 / 2 ^ 40) * (2 - (1 - X)) := by
    have r1 : rR0 A (val B) X ≤ val B * (1 + 1 / 2 ^ 40) := by rw [eR] at hP; exact r_le h (by linarith only [B1]) hP
    have l : (A + (val B - 1) / 2) * (1 - X) = rR0 A (val B) X * (1 + X) / 2 := p.lY
    have := mul_le_mul_of_nonneg_right r1 (by linarith only [p.X0] : 0 ≤ 1 + X)
    linarith only [l, this]
  obtain ⟨κ, κ0, κ1, q, -, -, -, -, hq⟩ := seJ_spec b c8 cB Bc h.hap h.nap h.A8 (h.A1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) h.fB B1
    (le_trans (by norm_num) (h.yb rfl)) (hy.mono (by norm_num)) ny hr d g0 g1
  obtain ⟨hI, hκ⟩ := hq (2 ^ K * X ^ 8) (by rw [← e2]; ring)
  obtain ⟨S, eS⟩ : ∃ S, S = srS A (val B) (1 - X) 0 := ⟨_, rfl⟩
  rw [← eS] at S1 S2 q hI
  obtain ⟨I, eI⟩ : ∃ I, I = betainc (val B) A (1 - X) := ⟨_, rfl⟩
  rw [← eI] at hI hκ
  have re := betainc_add_betainc A0 p.B0 p.X0.le (by linarith only [p.Y0])
  rw [← eI] at re
  have G0 : 0 < G := lt_of_lt_of_le (by positivity) g0
  -- `1 - I` is not small
  have W : 1 / 640 ≤ betainc A (val B) X := by
    have t1 : betainc (val B) A (1 - X) = srT A (val B) (1 - X) * srS A (val B) (1 - X) 0 := inc_eq A0 p.B0 p.Y0 x1
    have t2 : betainc A (val B) X = srT (val B) A X * srS (val B) A X 0 := inc_eq p.B0 A0 p.X0 (by linarith only [p.Y0])
    have t3 : srT A (val B) (1 - X) * val B = srT (val B) A X * A := by
      rw [srT_dn, sub_sub_cancel, srT, div_mul_cancel₀ _ p.B0.ne', div_mul_cancel₀ _ A0.ne']
    have p1 := srT_pos p.B0 A0 p.X0 (by linarith only [p.Y0])
    have p2 := srT_pos A0 p.B0 p.Y0 x1
    have t4 := mul_le_mul_of_nonneg_left (srS_one p.B0 A0 p.X0 (by linarith only [p.Y0]) 0) p1.le
    rw [← t2] at t4
    rw [← eI, ← eS] at t1
    have t5 := mul_le_mul_of_nonneg_left S2 p2.le
    have t6 := mul_le_mul_of_nonneg_left B1 p2.le
    have t7 : A ≤ 16 := by have := h.eA; simp only [ite_true] at this; linarith only [this, h.a8 rfl]
    have t8 := mul_le_mul_of_nonneg_left t7 p1.le
    linarith only [t1, t3, t4, t5, t6, t8, re]
  obtain ⟨Z, z1, -, -, z4⟩ := x8P_spec b h.hx p.X0 (by linarith only [p.Y0])
  have eZ : Z = X := by
    rcases z4 with z | ⟨z, -⟩
    · exact z
    · linarith only [z, hX3, (by norm_num : (1 : ℝ) / 2 ^ 99 ≤ 1 / 10)]
  rw [eZ] at z1
  have X8 : 0 < X ^ 8 := by have := p.X0; positivity
  have X8' : (3 / 10 : ℝ) ^ 8 ≤ X ^ 8 := pow_le_pow_left₀ (by norm_num) hX3 8
  have X81 : X ^ 8 ≤ 1 := pow_le_one₀ p.X0.le (by linarith only [p.Y0])
  have GS0 : 1 / 2 ^ 19 * 1 ≤ G * S := mul_le_mul g0 S1 (by norm_num) G0.le
  have GS1 : G * S ≤ 2 ^ 5 * (1 / (1 - 95 / 100)) := mul_le_mul g1 S2 (by linarith only [S1]) (by norm_num)
  obtain ⟨m, -⟩ := Da.mulR b q (f := 100 / 2 ^ 100) (Y := X ^ 8) (by have := z1; unfold Dw at this; rwa [abs_of_pos X8] at this) (by positivity) (by
    positivity) (by linarith only [κ1])
    (by norm_num) (le_trans (by norm_num) GS0) (GS1.trans (by norm_num)) (le_trans (by norm_num) X8') (X81.trans (one_le_pow₀ (by norm_num)))
  have GX0 : 0 < G * S * X ^ 8 := mul_pos (lt_of_lt_of_le (by positivity) GS0) X8
  have GX1 : G * S * X ^ 8 ≤ 2 ^ 5 * (1 / (1 - 95 / 100)) * 1 := mul_le_mul GS1 X81 X8.le (by norm_num)
  have m := m.neg
  have me := m.err
  have ms := m.self
  obtain ⟨V, eV⟩ : ∃ V, V = val (pNeg (pMul b (pMul b (D.1, D.2.1) (seF b ap B ys)) (x8P b x))).1 + val
    (pNeg (pMul b (pMul b (D.1, D.2.1) (seF b ap B ys)) (x8P b x))).2 := ⟨_, rfl⟩
  rw [← eV] at me ms
  have c1 : κ / 2 ^ 53 + 100 / 2 ^ 100 + κ / 2 ^ 53 * (100 / 2 ^ 100) + 1 / 2 ^ 90 ≤ κ / 2 ^ 53 + 1 / 2 ^ 89 := by
    linarith only [mul_le_mul_of_nonneg_right κ1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53 * (100 / 2 ^ 100))]
  have me := me.trans (mul_le_mul_of_nonneg_right c1 GX0.le)
  have K0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have hI' : G * S * X ^ 8 * 2 ^ K = I := by rw [← hI]; ring
  have c2 : κ / 2 ^ 53 + 1 / 2 ^ 89 ≤ 1 / 2 := by linarith only [κ1]
  have Va : |V| ≤ 2 ^ 60 := by
    have := T me (le_refl |-(G * S * X ^ 8)|)
    rw [sub_add_cancel, abs_neg, abs_of_pos GX0] at this
    linarith only [this, mul_le_mul_of_nonneg_right c2 GX0.le, GX1]
  obtain ⟨f1, v1⟩ := d64_one
  obtain ⟨z1, z2⟩ := d64_zero
  have o : Da 0 (d64 0x3ff0000000000000, d64 0) 1 := by
    have := (Dw.single f1 z1 z2).1; unfold Dw at this; rwa [v1, zero_div, zero_mul] at this
  have w := add_sc k1 k2 K64 o ms Va (by norm_num)
  have near : |V * 2 ^ K + I| ≤ (κ / 2 ^ 53 + 1 / 2 ^ 89) * I := by
    have := mul_le_mul_of_nonneg_right me K0.le
    rw [← abs_of_pos K0, ← abs_mul, abs_of_pos K0, mul_assoc (κ / 2 ^ 53 + 1 / 2 ^ 89), hI', sub_neg_eq_add, add_mul, hI'] at this
    exact this
  have I0 : 0 < I := by rw [← hI']; exact mul_pos GX0 K0
  have VK : |V * 2 ^ K| ≤ 2 := by
    have := T near (abs_neg I ▸ (abs_of_pos I0).le)
    rw [add_neg_cancel_right] at this
    linarith only [this, mul_le_mul_of_nonneg_right c2 I0.le, re, W]
  have w := Da.to w (Y := betainc A (val B) X) (F := (κ / 2 ^ 53 + 1 / 2 ^ 89) * I) (by
    rw [show 1 + V * 2 ^ K - betainc A (val B) X = V * 2 ^ K + I by linarith only [re]]; exact near)
  refine ⟨w.mono ?_, le_trans (by norm_num) W⟩
  rw [abs_one]
  have e1 : 1 - I = betainc A (val B) X := by linarith only [re]
  rw [e1] at hκ
  linarith only [hκ, VK, W, re, (by norm_num : (1 : ℝ) / 2 ^ 930 ≤ 1 / 2 ^ 90)]

/-- With the table and the fraction. -/
theorem q_both (hSt : StOn St (4998 / 10000) 1505 eSt) (h : KIn true a B ap y x yx A X) (p : KPre b B ap y R A X) (eR : R = (lamP ap B).1 * yx)
    (hP : (if 1 < val B then val B else 1 / 2) < val R) (eys : ys = pSd y (w300 (kt R))) {D : Binary64 × Binary64 × BitVec 64} {K : ℤ} {G : ℝ}
      (hD : FrOK a B R A X D K G) :
    KOK false ((pMul b (D.1, D.2.1) (pAd2 (s8F b (t2s a B) a B x) (pMul b (kF b St B ap ys x yx) (x8P b x)))).1,
      (pMul b (D.1, D.2.1) (pAd2 (s8F b (t2s a B) a B x) (pMul b (kF b St B ap ys x yx) (x8P b x)))).2, D.2.2, false) (betainc (val a) (val B) X) ∧
    KS (1 / 2 ^ 1500) ((pMul b (D.1, D.2.1) (pAd2 (s8F b (t2s a B) a B x) (pMul b (kF b St B ap ys x yx) (x8P b x)))).1,
      (pMul b (D.1, D.2.1) (pAd2 (s8F b (t2s a B) a B x) (pMul b (kF b St B ap ys x yx) (x8P b x)))).2, D.2.2, false) (betainc (val a) (val B) X)
        (121 / 100 * betainc (val a) (val B) X + 57 / 10 * betainc A (val B) X) := by
  obtain ⟨c8, -, -, -, -⟩ := cR_spec h.fB p.B0 h.B8
  obtain ⟨k1, k2, k3, g0, g1, d, e⟩ := hD
  have ht := bo_kt h p eR
  obtain ⟨e1, e2, -⟩ := bo_front h p ht e
  have x1 : X < 1 := by linarith only [p.Y0]
  have a8 := h.a8 rfl
  have rh := rho_le c8
  have r0 : (0 : ℝ) ≤ ggRho (cN B) := Nat.cast_nonneg _
  obtain ⟨s1, -, s3⟩ := s8F_spec b h.fa h.a0 a8 h.fB h.B0 h.B8.le (h.hx.mono (by norm_num)) p.X0 x1
  rw [eR] at p eys hP
  obtain ⟨f, q, f0, f1, f2, f3, df, nf, hI, q0, q1, -⟩ := kF_spec b hSt h p eys hP
  obtain ⟨Z, z1, z2, z3, z4⟩ := x8P_spec b h.hx p.X0 x1.le
  obtain ⟨m, nm, m2⟩ := bothT_spec b (e := q + 1 / 2 ^ 16) d (by positivity) (by linarith only [rh]) g0 g1 s1 h.B0 (s8V_low h.a0 a8 p.B0 h.B8.le p.X0) s3
    (df.mono (mul_le_mul_of_nonneg_right (by linarith only) f0.le)) (by positivity) (by linarith only [q1]) f0 f3 f2 z1 (lt_of_lt_of_le (by positivity) z2) z3 p.X0 z4
  have K0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have ev : G * (s8V (val a) (val B) X + f * X ^ 8) * 2 ^ K = betainc (val a) (val B) X := by rw [e1, ← hI, ← e2]; ring
  have V0 := betainc_nonneg (a := val a) (b := val B) h.a0 p.B0 p.X0.le x1.le
  refine ⟨⟨K, k1, k2, by omega, m.fh, m.fl, m.sh, ?_, ?_, fun c => absurd c (by decide)⟩, fun K' h' => ?_⟩
  · have X8 : X ^ 8 ≤ 1 := pow_le_one₀ p.X0.le x1.le
    have s0 : 0 < s8V (val a) (val B) X := lt_of_lt_of_le (mul_pos p.B0 (by positivity)) (s8V_low h.a0 a8 p.B0 h.B8.le p.X0)
    have g : 0 < G := lt_of_lt_of_le (by positivity) g0
    have fX := mul_nonneg f0.le (pow_nonneg p.X0.le 8)
    have W0 : 0 ≤ G * (s8V (val a) (val B) X + f * X ^ 8) := mul_nonneg g.le (by linarith only [s0, fX])
    have W1 : G * (s8V (val a) (val B) X + f * X ^ 8) ≤ 2 ^ 5 * (2 ^ 42 + 2 ^ 70 * 1) :=
      mul_le_mul g1 (add_le_add s3 (mul_le_mul f2 X8 (pow_nonneg p.X0.le 8) (by positivity))) (by linarith only [s0, fX]) (by positivity)
    refine m.hb ?_ ?_ ?_ _ <;> rw [abs_of_nonneg W0]
    · exact mul_le_mul_of_nonneg_right (by linarith only [rh, q1]) W0
    · have l1 := s8V_low h.a0 a8 p.B0 h.B8.le p.X0
      have := mul_le_mul g0 (by linarith only [l1, fX, h.B0] : 1 / 2 ^ 780 / 2 ^ 18 ≤ s8V (val a) (val B) X + f * X ^ 8) (by positivity) g.le
      exact le_trans (by norm_num) this
    · exact W1.trans (by norm_num)
  · have me := mul_le_mul_of_nonneg_right m.err K0.le
    rw [← abs_of_pos K0, ← abs_mul, abs_of_pos K0, sub_mul, mul_assoc (((ggRho (cN B) + 40) / 1000 + (q + 1 / 2 ^ 16) + 1 / 2 ^ 10) / 2 ^ 53), ev] at me
    have := mul_le_mul_of_nonneg_right (by linarith only [rh, q1] : ((ggRho (cN B) + 40) / 1000 + (q + 1 / 2 ^ 16) + 1 / 2 ^ 10) / 2 ^ 53 ≤ 679 / 100 / 2 ^ 53) V0
    linarith only [me, this, (by positivity : (0 : ℝ) < 1 / 2 ^ 1500)]
  · have eK : K' = K := by have := k1.symm.trans h'; omega
    rw [eK]
    have me := mul_le_mul_of_nonneg_right m2.err K0.le
    have e8 : G * (f * X ^ 8) * 2 ^ K = betainc A (val B) X := by rw [← hI, ← e2]; ring
    have I8 := betainc_nonneg (a := A) (b := val B) (by linarith only [h.A8]) p.B0 p.X0.le x1.le
    rw [← abs_of_pos K0, ← abs_mul, abs_of_pos K0, sub_mul, ev, show ∀ r e : ℝ, (r * (G * (s8V (val a) (val B) X + f * X ^ 8)) + e * (G * (f * X ^ 8))) / 2 ^ 53 * 2 ^ K =
      (r * (G * (s8V (val a) (val B) X + f * X ^ 8) * 2 ^ K) + e * (G * (f * X ^ 8) * 2 ^ K)) / 2 ^ 53 by intros; ring, ev, e8] at me
    have a1 := mul_le_mul_of_nonneg_right (by linarith only [rh] : (ggRho (cN B) + 40 : ℝ) / 1000 + 1 / 2 ^ 10 ≤ 121 / 100) V0
    have a2 := mul_le_mul_of_nonneg_right (by linarith only [q1] : q + 1 / 2 ^ 16 ≤ 57 / 10) I8
    linarith only [me, a1, a2, (by positivity : (0 : ℝ) < 1 / 2 ^ 1500)]

/-- Exponents below the format. -/
theorem q_both0 (hSt : StOn St (4998 / 10000) 1505 eSt) (h : KIn true a B ap y x yx A X) (p : KPre b B ap y R A X) (eR : R = (lamP ap B).1 * yx)
    (hX : frX (cN B) (val a) (val B) (Real.logb 2 (lm A (val B) * (1 - X))) (1 - (1 - X) * s300 (kt R)) ≤ -1730) (hG : ggG (cN B) A (val B) ≤ 4)
    (hP : (if 1 < val B then val B else 1 / 2) < val R) : betainc (val a) (val B) X ≤ 1 / 2 ^ 1550 := by
  have ht := bo_kt h p eR
  have x1 : X < 1 := by linarith only [p.Y0]
  have A0 : 0 < A := by linarith only [h.A8]
  have q := frT_eq (cN B) (val a) h.A8 p.B0 p.X0 p.Y0 (B := val B)
  have hX' := hX
  rw [ht] at hX'
  simp only [s300, Bool.false_eq_true, ite_false, mul_one, sub_sub_cancel] at hX'
  have G0 : 0 < ggG (cN B) A (val B) := Real.exp_pos _
  have g := mul_le_mul (two_low hX') hG G0.le (by positivity)
  unfold frX lm at g
  rw [q] at g
  obtain ⟨e1, e2, e3⟩ := bo_front h p ht 
    (G' := X ^ val a * (1 - X) ^ val B * Real.Gamma (A + val B) / (Real.Gamma A * Real.Gamma (1 + val B)))
    (by rw [ht]; simp only [s300, Bool.false_eq_true, ite_false, mul_one, sub_sub_cancel])
  obtain ⟨-, -, s3⟩ := s8F_spec b h.fa h.a0 (h.a8 rfl) h.fB h.B0 h.B8.le (h.hx.mono (by norm_num)) p.X0 x1
  rw [eR] at p hP
  obtain ⟨f, -, f0, -, f2, -, -, -, hI, -⟩ := kF_spec b hSt h p rfl hP
  rw [e1, ← hI, ← e2]
  have s0 : 0 ≤ s8V (val a) (val B) X := le_trans (by have := p.B0; positivity) (s8V_low h.a0 (h.a8 rfl) p.B0 h.B8.le p.X0)
  have X8 : 0 < X ^ 8 := by have := p.X0; positivity
  have X81 : X ^ 8 ≤ 1 := pow_le_one₀ p.X0.le x1.le
  have m1 := mul_le_mul g s3 s0 (by positivity)
  have m2 := mul_le_mul (mul_le_mul g X81 X8.le (by positivity)) f2 f0.le (by positivity)
  have : (1 : ℝ) / 2 ^ 1730 * 4 * 1 * 2 ^ 70 + 1 / 2 ^ 1730 * 4 * 2 ^ 42 ≤ 1 / 2 ^ 1550 := by norm_num
  linarith only [m1, m2, this]

end Mathri.Special.BetaincReg.F64
