/-
The kernel's paths for one parameter below 8 (`ker0_one`): the small form (`kS_spec`, `q_sm`), the series (`q_ser`), the table and the fraction (`q_tab`),
and the exponents below the format (`q_zero`).
-/
module

public import Mathri.Special.BetaincReg.F64.KerE
import Mathri.Special.BetaincReg.F64.KerP
import Mathri.Special.BetaincReg.F64.KerZ
import Mathri.Special.BetaincReg.SmallLow
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {b bo : Bool} {St : StF} {a B : Binary64} {ap y x ys lS n E : Pair} {yx R : Binary64} {A X : ℝ}

/-- `R` within the slack. -/
theorem r_le (h : KIn bo a B ap y x yx A X) {g : ℝ} (g0 : 1 / 2 ≤ g) (hg : val ((lamP ap B).1 * yx) ≤ g) :
    rR0 A (val B) X ≤ g * (1 + 1 / 2 ^ 40) := by
  have := (abs_le.1 h.hR).1
  linarith only [this, hg, g0, (by norm_num : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 60)]

/-- **The small form's parts.** -/
theorem kS_spec (h : KIn bo a B ap y x yx A X) (p : KPre b B ap y R A X) (eR : R = (lamP ap B).1 * yx) (B1 : val B ≤ 1) (R5 : val R ≤ 1 / 2)
    (eys : ys = pSd y (w300 (kt R))) (elS : lS = m300 (kt R) (lg2 b (pMul b (lamP ap B) ys))) (en : n = nC b (lamP ap B)) :
    Sm A (val B) (1 - X) ∧ SmX A (val B) (1 - X) (171 / 100 / 2 ^ 53) (smX b lS (lnF b B n.1) B) ∧
      Da (69 / 100 / 2 ^ 53 * val B) (smB b (pMul b (lamP ap B) ys) ys B) (val B * smH A (val B) (1 - X) 16) ∧
      -1900 ≤ val (smX b lS (lnF b B n.1) B).1 + val (smX b lS (lnF b B n.1) B).2 := by
  have r5 : rR0 A (val B) X ≤ 1 / 2 * (1 + 1 / 2 ^ 40) := by
    rw [eR] at p R5; exact r_le h le_rfl R5
  have A0 : 0 < A := by linarith only [h.A8]
  have r0 := p.R0
  have eL : lm A (val B) = A + (val B - 1) / 2 := rfl
  have s : Sm A (val B) (1 - X) := by
    refine ⟨h.A8, p.B0, B1, p.Y0, ?_⟩
    have e : (2 * A + val B - 1) * (1 - X) = rR0 A (val B) X * (1 + X) := by have := p.lY; rw [eL] at this; linarith only [this]
    rw [e, show 2 - (1 - X) = 1 + X by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [r5]) (by linarith only [p.X0])
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 - X) * s300 (kt R) := ⟨_, rfl⟩
  have hy := p.hy
  have ny := p.ny
  have y0 := p.y0
  have y1 := p.y1
  have ty := p.ty
  have hlS := p.hlS
  have hS := p.hS
  rw [← eys] at hy ny hlS hS
  rw [← elS] at hlS
  rw [← hY] at hy y0 y1 ty hS
  have Yp : 0 < Y := lt_of_lt_of_le (by positivity) y0
  have hh : Da (69 / 100 / 2 ^ 53 * val B) (smB b (pMul b (lamP ap B) ys) ys B) (val B * smH A (val B) (1 - X) 16) := by
    cases ht : kt R with
    | false =>
      have e : Y = 1 - X := by rw [hY, ht]; simp [s300]
      rw [e] at hy hS y0
      exact (smB_spec b s h.fB h.B0 hS (hy.mono (by norm_num)) ny (by norm_num) y0).mono (mul_le_mul_of_nonneg_right (by norm_num) p.B0.le)
    | true =>
      have k := ty ht
      have s' : Sm A (val B) Y := by
        refine ⟨h.A8, p.B0, B1, Yp, ?_⟩
        have k2 := mul_le_mul_of_nonneg_right B1 Yp.le
        linarith only [k, k2, y1, Yp, (by norm_num : (1 : ℝ) / 2 ^ 290 ≤ 1 / 8)]
      have k3 : 1 - X ≤ Y := by
        have := mul_le_mul_of_nonneg_left (s300_one (kt R)) p.Y0.le
        rw [hY]; linarith only [this]
      have q : (1 : ℝ) / 2 ^ 290 ≤ 1 / 2 ^ 100 := by norm_num
      exact smB_tiny s s' (by linarith only [mul_le_mul_of_nonneg_left k3 A0.le, k, q]) (k.trans q)
        (smB_spec b s' h.fB h.B0 hS (hy.mono (by norm_num)) ny (by norm_num) y0)
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := nC_spec b p.hl (by norm_num) (by norm_num) (by linarith only [p.L7])
  rw [← en] at g1 g2 g3 g4 g5 g6
  have hx := smX_ln b s h.fB h.B0 g1 g3 g6 hlS (p.lS.trans (by norm_num))
  refine ⟨s, hx, hh, ?_⟩
  have l := (abs_le.1 (lnF_spec b h.A8 h.fB p.B0 B1 g1 g3 g6).2).1
  have q := (abs_le.1 hx.near).1
  have q2 := (abs_le.1 p.lS).1
  rw [eL] at q2
  have := mul_le_mul_of_nonneg_left (by linarith only [l, q2] : -1204 ≤ Real.logb 2 ((A + (val B - 1) / 2) * (1 - X)) + smL A (val B)) p.B0.le
  have k := mul_le_mul_of_nonneg_right B1 (by norm_num : (0 : ℝ) ≤ 171 / 100 / 2 ^ 53)
  linarith only [this, q, k, B1]

private theorem k0 : ((2048#64 : BitVec 64).toNat : ℤ) = 0 + 2048 := by decide

/-- Nothing, for a value below the format. -/
theorem kZ {co P : Bool} {V : ℝ} (V0 : 0 ≤ V) (V1 : V ≤ 1 / 2 ^ 1550) : KOK co (d64 0, d64 0, 2048#64, P) V := by
  obtain ⟨z1, z2⟩ := d64_zero
  have e : (1 : ℝ) / 2 ^ 1550 ≤ 1 / 2 ^ 1500 := by norm_num
  have e2 : (1 : ℝ) / 2 ^ 1500 ≤ 1 := by norm_num
  have e3 : (1 : ℝ) / 2 ^ 1550 ≤ 1 / 2 := by norm_num
  refine ⟨0, k0, by norm_num, by norm_num, z1, z1, by simp [z2], hb_zero z2, ?_, fun _ => ?_⟩
  · simp only [z2, add_zero, zero_mul, zero_sub, abs_neg, abs_of_nonneg V0]; linarith only [V0, V1, e]
  · simp only [z2, add_zero, zero_mul, zero_sub, abs_neg, abs_of_nonneg V0]; exact ⟨by
      linarith only [V1, e3, (by norm_num : (1 : ℝ) / 2 ^ 40 ≤ 1 / 4)], by linarith only [V0, V1, e, e2], fun h => by linarith only [h, V1, e3]⟩

theorem q_sm (h : KIn bo a B ap y x yx A X) (p : KPre b B ap y R A X) (eR : R = (lamP ap B).1 * yx) (B1 : val B ≤ 1) (R5 : val R ≤ 1 / 2)
    (eys : ys = pSd y (w300 (kt R))) (elS : lS = m300 (kt R) (lg2 b (pMul b (lamP ap B) ys))) (en : n = nC b (lamP ap B)) {x' h' : Pair}
    (ex : x' = smX b lS (lnF b B n.1) B) (eh : h' = smB b (pMul b (lamP ap B) ys) ys B) :
    (val x'.1 < -28 → KOK true ((smI b x' h').1, (smI b x' h').2.1, (smI b x' h').2.2, true) (betainc (val B) A (1 - X))) ∧
      (-28 ≤ val x'.1 → KOK true ((smW b x' h').1, (smW b x' h').2, 2048#64, false) (betainc A (val B) X)) := by
  obtain ⟨s, hx, hh, lo⟩ := kS_spec h p eR B1 R5 eys elS en
  rw [← ex] at hx lo
  rw [← eh] at hh
  have A0 : 0 < A := by linarith only [h.A8]
  have x1 : 1 - X ≤ 1 := by linarith only [p.X0]
  have re := betainc_add_betainc A0 p.B0 p.X0.le (by linarith only [p.Y0])
  have I0 := betainc_nonneg (a := val B) (b := A) p.B0 A0 p.Y0.le x1
  have W0 := betainc_nonneg (a := A) (b := val B) A0 p.B0 p.X0.le (by linarith only [p.Y0])
  have sh := hx.own.sh
  have e15 : (0 : ℝ) < 1 / 2 ^ 1500 := by positivity
  refine ⟨fun c => ?_, fun c => ?_⟩
  · obtain ⟨K, k1, k2, k3, k4, k5, d⟩ := smI_ln b s hx lo hh
    have K0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
    have e : |(val (smI b x' h').1 + val (smI b x' h').2.1) * 2 ^ K - betainc (val B) A (1 - X)| ≤ 26 / 5 / 2 ^ 53 * betainc (val B) A (1 - X) := by
      have := mul_le_mul_of_nonneg_right d.err K0.le
      rw [← abs_of_pos K0, ← abs_mul, abs_of_pos K0, sub_mul, div_mul_cancel₀ _ K0.ne', mul_assoc, div_mul_cancel₀ _ K0.ne'] at this
      exact this
    have Q := d.hb (by rw [abs_of_pos (by linarith only [k4])]; exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [k4]))
      (by rw [abs_of_pos (by linarith only [k4])]; exact le_trans (by norm_num) k4)
      (by rw [abs_of_pos (by linarith only [k4])]; exact k5.trans (by norm_num)) K
    refine ⟨K, k1, k2, by omega, d.fh, d.fl, d.sh, Q, by linarith only [e, I0, e15], fun _ => ?_⟩
    -- the value is small
    have q := (abs_le.1 hx.near).1
    have w : val x'.1 + val x'.2 ≤ -27 := by
      rw [abs_of_neg (by linarith only [c] : val x'.1 < 0)] at sh
      linarith only [(abs_le.1 sh).2, c]
    have k := mul_le_mul_of_nonneg_right B1 (by norm_num : (0 : ℝ) ≤ 171 / 100 / 2 ^ 53)
    have tw : tT (val B) A (1 - X) ≤ 1 / 2 ^ 26 := by
      rw [← sm_T2 s]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [q, w, k] : _ ≤ (-26 : ℝ))).trans (le_of_eq ?_)
      rw [Real.rpow_neg (by norm_num), show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    have := inc_T p.B0 A0 p.Y0 (by linarith only [s.y1])
    exact ⟨by linarith only [this, tw, (by norm_num : (2048 : ℝ) / 1023 * (1 / 2 ^ 26) + 1 / 2 ^ 40 ≤ 1)], by
      linarith only [e, this, tw, e15], fun h => by linarith only [this, tw, h, (by norm_num : (2048 : ℝ) / 1023 * (1 / 2 ^ 26) ≤ 1 / 100)]⟩
  · have w : -29 ≤ val x'.1 + val x'.2 := by
      have := hx.neg
      have sh := abs_le.1 sh
      rcases le_total 0 (val x'.1) with d | d
      · rw [abs_of_nonneg d] at sh; linarith only [sh.1, d]
      · rw [abs_of_nonpos d] at sh; linarith only [sh.1, c, d]
    have tw : 1 / 2 ^ 30 ≤ tT (val B) A (1 - X) := by
      have q := (abs_le.1 hx.near).2
      have k := mul_le_mul_of_nonneg_right B1 (by norm_num : (0 : ℝ) ≤ 171 / 100 / 2 ^ 53)
      rw [← sm_T2 s]
      refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [q, w, k] : (-30 : ℝ) ≤ _))
      rw [Real.rpow_neg (by norm_num), show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    have W1 : 1 / 2 ^ 890 ≤ betainc A (val B) X := by
      have t := sm_T s
      have m := mul_le_mul h.B0 tw (by positivity) p.B0.le
      rw [show 1 - betainc (val B) A (1 - X) = betainc A (val B) X by linarith only [re]] at t
      linarith only [t, m, (by norm_num : (13 : ℝ) / 5 * (1 / 2 ^ 890) ≤ 1 / 2 ^ 780 * (1 / 2 ^ 30))]
    have I30 : 1 / 2 ^ 40 ≤ betainc (val B) A (1 - X) := by
      have r := (abs_le.1 (sm_ser s)).1
      obtain ⟨h1, -⟩ := smH_16 s
      have T0 : 0 < tT (val B) A (1 - X) := lt_of_lt_of_le (by positivity) tw
      have t1 := mul_nonneg (mul_pos T0 p.B0).le (by linarith only [h1] : 0 ≤ smH A (val B) (1 - X) 16 + 3 / 5)
      have t2 := mul_le_mul_of_nonneg_left B1 T0.le
      linarith only [r, t1, t2, tw]
    have d := smW_ln b s h.B0 hx hh
    have d2 := smW_co b s h.B0 hx hh w x1
    have eV : 1 - betainc (val B) A (1 - X) = betainc A (val B) X := by linarith only [re]
    have eV' : 1 - betainc A (val B) X = betainc (val B) A (1 - X) := by linarith only [re]
    rw [eV] at d d2
    refine ⟨0, k0, by norm_num, by norm_num, d.fh, d.fl, d.sh, d.hb (by rw [abs_of_nonneg W0]; exact mul_le_mul_of_nonneg_right (by norm_num) W0) (by rw [abs_of_nonneg W0]; exact W1)
      (by rw [abs_of_nonneg W0]; linarith only [re, I0, (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 300)]) 0, ?_, fun _ => ?_⟩
    · rw [zpow_zero, mul_one]; linarith only [d.err, W0, e15]
    · rw [zpow_zero, mul_one, eV']; exact ⟨I30, by linarith only [d2, I0, e15], fun _ => by linarith only [d2, I0, e15]⟩

/-- What the front factor's product is. -/
def FrOK (a B : Binary64) (R : Binary64) (A X : ℝ) (D : Binary64 × Binary64 × BitVec 64) (K : ℤ) (G : ℝ) : Prop :=
  (D.2.2.toNat : ℤ) = K + 2048 ∧ -1902 ≤ K ∧ K ≤ 1001 ∧ 1 / 2 ^ 19 ≤ G ∧ G ≤ 2 ^ 5 ∧ Da ((ggRho (cN B) + 40) / 1000 / 2 ^ 53 * G) (D.1, D.2.1) G ∧
    G * 2 ^ K = (1 - (1 - X) * s300 (kt R)) ^ val a * (1 - X) ^ val B * Real.Gamma (A + val B) / (Real.Gamma A * Real.Gamma (1 + val B))

theorem kZ_s {P : Bool} {V d : ℝ} (V0 : 0 ≤ V) (V1 : V ≤ 1 / 2 ^ 1550) (d0 : 0 ≤ d) : KS (1 / 2 ^ 1500) (d64 0, d64 0, 2048#64, P) V d := by
  obtain ⟨z1, z2⟩ := d64_zero
  intro K _
  simp only [z2, add_zero, zero_mul, zero_sub, abs_neg, abs_of_nonneg V0]
  have : 0 ≤ d / 2 ^ 53 := by positivity
  linarith only [this, V1, (by norm_num : (1 : ℝ) / 2 ^ 1550 ≤ 1 / 2 ^ 1500)]

theorem q_ser (h : KIn false a B ap y x yx A X) (p : KPre b B ap y R A X) (eR : R = (lamP ap B).1 * yx) (B1 : 1 ≤ val B) (hP : val R ≤ val B)
    (eys : ys = pSd y (w300 (kt R))) {D : Binary64 × Binary64 × BitVec 64} {K : ℤ} {G : ℝ} (hD : FrOK a B R A X D K G) :
    KOK true ((pMul b (D.1, D.2.1) (seF b ap B ys)).1, (pMul b (D.1, D.2.1) (seF b ap B ys)).2, D.2.2, true) (betainc (val B) A (1 - X)) ∧
      KS (1 / 2 ^ 1500) ((pMul b (D.1, D.2.1) (seF b ap B ys)).1, (pMul b (D.1, D.2.1) (seF b ap B ys)).2, D.2.2, true) (betainc (val B) A (1 - X)) (401 / 100 * dn (val B) A (1 - X)) ∧
        betainc (val B) A (1 - X) ≤ 14 * dn (val B) A (1 - X) := by
  obtain ⟨c8, -, -, cB, Bc⟩ := cR_spec h.fB p.B0 h.B8
  obtain ⟨k1, k2, k3, g0, g1, d, e⟩ := hD
  have eA : val a = A := by have := h.eA; simp only [Bool.false_eq_true, ite_false, add_zero] at this; exact this.symm
  rw [eA] at e
  have A0 : 0 < A := by linarith only [h.A8]
  have hy := p.hy
  have ny := p.ny
  rw [← eys] at hy ny
  have x1 : 1 - X < 1 := by linarith only [p.X0]
  have hr : 2 * (A + (val B - 1) / 2) * ((1 - X) * s300 (kt R)) ≤ val B * (1 + 1 / 2 ^ 40) * (2 - (1 - X) * s300 (kt R)) := by
    cases ht : kt R with
    | false =>
      have r1 : rR0 A (val B) X ≤ val B * (1 + 1 / 2 ^ 40) := by rw [eR] at p hP; exact r_le h (by linarith only [B1]) hP
      simp only [s300, Bool.false_eq_true, ite_false, mul_one]
      have l : (A + (val B - 1) / 2) * (1 - X) = rR0 A (val B) X * (1 + X) / 2 := p.lY
      have := mul_le_mul_of_nonneg_right r1 (by linarith only [p.X0] : 0 ≤ 1 + X)
      linarith only [l, this]
    | true =>
      have k := p.ty ht
      have y1 := p.y1
      rw [ht] at k y1
      have Yp : 0 < (1 - X) * s300 true := mul_pos p.Y0 (s300_pos _)
      have k2 := mul_le_mul_of_nonneg_right h.B8.le Yp.le
      have k3 := mul_le_mul_of_nonneg_right h.A8 Yp.le
      have k4 := mul_le_mul_of_nonneg_right B1 (by linarith only [y1] : 0 ≤ (1 + 1 / 2 ^ 40) * (2 - (1 - X) * s300 true))
      linarith only [k, k2, k3, k4, y1, Yp, (by norm_num : (1 : ℝ) / 2 ^ 290 ≤ 1 / 100)]
  obtain ⟨f1, f2, f3, f6, f4, f5, f7, f8, f9⟩ := kerP_spec b (kt R) c8 cB Bc h.hap h.nap h.A8 (h.A1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) h.fB B1 p.Y0 x1
    (le_trans (by norm_num) p.y0) (hy.mono (by norm_num)) ny hr p.ty d g0 g1 e
  have I0 := betainc_nonneg (a := val B) (b := A) p.B0 A0 p.Y0.le x1.le
  have I1 := betainc_le_one (a := val B) (b := A) p.B0 A0 p.Y0.le x1.le
  have e15 : (0 : ℝ) < 1 / 2 ^ 1500 := by positivity
  refine ⟨⟨K, k1, k2, by omega, f1, f2, f3.sh, f6, by linarith only [f4, I0, e15], fun _ => ⟨f7, by linarith only [f5, I1, e15], fun _ => by linarith only [f5, I1, e15]⟩⟩,
    fun K' h => ?_, f9⟩
  have e : K' = K := by have := k1.symm.trans h; omega
  rw [e]; linarith only [f8, e15]

/-- `R > 1/2`: nothing is scaled. -/
theorem kt_no (fR : Fin64 R) (h : 1 / 2 < val R) : kt R = false := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x1a70000000000000) (q := 1 / 2 ^ 600) (by decide +kernel)
  push_cast at v1
  refine decide_eq_false fun k => ?_
  have := (lt_iff fR f1).1 k
  rw [v1] at this
  linarith only [this, h, (by norm_num : (1 : ℝ) / 2 ^ 600 ≤ 1 / 2)]

theorem q_tab (hSt : StOn St (4998 / 10000) 1505 eSt) (h : KIn false a B ap y x yx A X) (p : KPre b B ap y R A X) (eR : R = (lamP ap B).1 * yx)
    (hP : (if 1 < val B then val B else 1 / 2) < val R) (eys : ys = pSd y (w300 (kt R))) {D : Binary64 × Binary64 × BitVec 64} {K : ℤ} {G : ℝ}
      (hD : FrOK a B R A X D K G) :
    KOK true ((pMul b (D.1, D.2.1) (kF b St B ap ys x yx)).1, (pMul b (D.1, D.2.1) (kF b St B ap ys x yx)).2, D.2.2, false) (betainc A (val B) X) := by
  obtain ⟨c8, -, -, cB, Bc⟩ := cR_spec h.fB p.B0 h.B8
  obtain ⟨k1, k2, k3, g0, g1, d, e⟩ := hD
  have eA : val a = A := by have := h.eA; simp only [Bool.false_eq_true, ite_false, add_zero] at this; exact this.symm
  have R5 : 1 / 2 < val R := by split_ifs at hP with c <;> linarith only [hP, c]
  have t : kt R = false := kt_no (by rw [eR]; exact h.fR) R5
  have A0 : 0 < A := by linarith only [h.A8]
  rw [eA, t] at e
  simp only [s300, Bool.false_eq_true, ite_false, mul_one] at e
  have x1 : X < 1 := by linarith only [p.Y0]
  have eT : G * 2 ^ K = srT A (val B) (1 - X) := by rw [e, srT_eq A0 p.B0, mul_comm ((1 - (1 - X)) ^ A)]
  rw [eR] at p eys hP
  obtain ⟨f, e, f0, f1, f2, -, df, nf, hI, e0, e1, hco, h61⟩ := kF_spec b hSt h p eys hP
  have rh := rho_le c8
  have r0 : (0 : ℝ) ≤ ggRho (cN B) := Nat.cast_nonneg _
  obtain ⟨m1, m2, m3, m6, m4⟩ := kerT_spec b d g0 g1 df (by positivity) (by linarith only [rh]) (by positivity) (by linarith only [e1]) f2 f1
    (I := betainc A (val B) X) (K := K)
    (by rw [← hI, ← eT]; ring)
  have I0 := betainc_nonneg (a := A) (b := val B) A0 p.B0 p.X0.le x1.le
  have I1 := betainc_le_one (a := A) (b := val B) A0 p.B0 p.X0.le x1.le
  have e15 : (0 : ℝ) < 1 / 2 ^ 1500 := by positivity
  have m5 : |(val (pMul b (D.1, D.2.1) (kF b St B ap ys x yx)).1 + val (pMul b (D.1, D.2.1) (kF b St B ap ys x yx)).2) * 2 ^ K - betainc A (val B) X| ≤
      ((114 / 100 + e) / 2 ^ 53 + 1 / 2 ^ 68) * betainc A (val B) X :=
    m4.trans (mul_le_mul_of_nonneg_right (by linarith only [rh]) I0)
  refine ⟨K, k1, k2, by
    omega, m1, m2, m3.sh, m6, m5.trans ?_, fun _ => ⟨by linarith only [h61, (by norm_num : (1 : ℝ) / 2 ^ 40 ≤ 1 / 4)], m5.trans ?_, fun h => by linarith only [h, h61]⟩⟩
  · have := mul_le_mul_of_nonneg_right (by linarith only [e1] : (114 / 100 + e) / 2 ^ 53 + 1 / 2 ^ 68 ≤ 679 / 100 / 2 ^ 53) I0
    linarith only [this, e15]
  · have q : betainc A (val B) X ≤ 8 * (1 - betainc A (val B) X) := by
      have := mul_le_mul_of_nonneg_right (by linarith only [e0] : 1 ≤ 114 / 100 + e) I0
      linarith only [this, hco, I1]
    have : ((114 / 100 + e) / 2 ^ 53 + 1 / 2 ^ 68) * betainc A (val B) X = (114 / 100 + e) * betainc A (val B) X * (1 / 2 ^ 53) + 1 / 2 ^ 68 * betainc A
      (val B) X := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hco (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, q, e15, I1]

/-- `y` where the series is taken, and the ratio of its terms. -/
theorem P_parts (h : KIn bo a B ap y x yx A X) (p : KPre b B ap y R A X) (eR : R = (lamP ap B).1 * yx) (B1 : 1 ≤ val B) (hP : val R ≤ val B) :
    1 - X ≤ 7 / 10 ∧ ∀ j : ℕ, (A + val B + j) * (1 - X) ≤ 95 / 100 * (val B + 1 + j) := by
  have B0 := p.B0
  have B8 := h.B8
  have r1 : rR0 A (val B) X ≤ val B * (1 + 1 / 2 ^ 40) := by rw [eR] at hP; exact r_le h (by linarith only [B1]) hP
  have l : (A + (val B - 1) / 2) * (1 - X) = rR0 A (val B) X * (1 + X) / 2 := p.lY
  have m := mul_le_mul_of_nonneg_right r1 (by linarith only [p.X0] : 0 ≤ 1 + X)
  have y0 := p.Y0
  obtain ⟨Y, e⟩ : ∃ Y, Y = 1 - X := ⟨_, rfl⟩
  rw [← e] at l y0 ⊢
  rw [show X = 1 - Y by rw [e]; ring] at m l
  have m2 := mul_pos B0 y0
  have m3 := mul_le_mul_of_nonneg_right h.A8 y0.le
  have Y7 : Y ≤ 7 / 10 := by
    by_contra c
    have m6 := mul_le_mul_of_nonneg_left (not_le.1 c).le B0.le
    linarith only [m, l, m3, m2, m6, B8, B0, not_le.1 c]
  refine ⟨Y7, fun j => ?_⟩
  have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have m4 := mul_nonneg j0 y0.le
  have m5 := mul_le_mul_of_nonneg_left Y7 j0
  linarith only [m, l, m2, m5, Y7, B8, B0, j0]

/-- **Exponents below the format.** -/
theorem q_zero (hSt : StOn St (4998 / 10000) 1505 eSt) (h : KIn false a B ap y x yx A X) (p : KPre b B ap y R A X) (eR : R = (lamP ap B).1 * yx)
    (hX : frX (cN B) (val a) (val B) (Real.logb 2 (lm A (val B) * (1 - X))) (1 - (1 - X) * s300 (kt R)) ≤ -1730) (hG : ggG (cN B) A (val B) ≤ 4) :
    ((if 1 < val B then val B else 1 / 2) < val R → betainc A (val B) X ≤ 1 / 2 ^ 1550) ∧ (1 < val B → val R ≤ val B → betainc (val B) A (1 - X) ≤ 1 / 2 ^ 1550) := by
  have eA : val a = A := by have := h.eA; simp only [Bool.false_eq_true, ite_false, add_zero] at this; exact this.symm
  have A0 : 0 < A := by linarith only [h.A8]
  have x1 : X < 1 := by linarith only [p.Y0]
  rw [eA] at hX
  refine ⟨fun hP => ?_, fun B1 hP => ?_⟩
  · have R5 : 1 / 2 < val R := by split_ifs at hP with c <;> linarith only [hP, c]
    rw [kt_no (by rw [eR]; exact h.fR) R5] at hX
    simp only [s300, Bool.false_eq_true, ite_false, mul_one, sub_sub_cancel] at hX
    rw [eR] at p hP
    obtain ⟨f, e, f0, f1, f2, -, df, nf, hI, -⟩ := kF_spec b hSt h p rfl hP
    rw [← hI]
    exact (low_T h.A8 p.B0 p.X0 x1 hG hX f0.le f2).trans (by norm_num)
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 - X) * s300 (kt R) := ⟨_, rfl⟩
    have y1 := p.y1
    have ty := p.ty
    rw [← hY] at hX y1 ty
    have s0 := s300_pos (kt R)
    have Yp : 0 < Y := by rw [hY]; exact mul_pos p.Y0 s0
    have i := inc_scaled (kt R) (by linarith only [h.A8] : 1 ≤ A) p.B0 h.B8.le p.Y0 (by linarith only [p.X0]) (by rw [← hY]; exact ty)
    rw [← hY] at i
    have T : srT A (val B) Y / s300 (kt R) ^ val B ≤ 1 / 2 ^ 1730 * 4 := by
      have q := frT_eq (cN B) A h.A8 p.B0 (by linarith only [y1] : 0 < 1 - Y) p.Y0 (B := val B)
      have G0 : 0 < ggG (cN B) A (val B) := Real.exp_pos _
      have := mul_le_mul (two_low hX) hG G0.le (by positivity)
      unfold frX lm at this
      rw [q] at this
      refine le_trans (le_of_eq ?_) this
      rw [srT_eq A0 p.B0, hY, Real.mul_rpow p.Y0.le s0.le]
      have := (Real.rpow_pos_of_pos s0 (val B)).ne'
      field_simp
    have S : srS A (val B) Y 0 ≤ 1 / (1 - 95 / 100) := by
      refine srS_le A0 p.B0 Yp y1 (by norm_num) fun j _ => ?_
      have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
      have B0 := p.B0
      have B8 := h.B8
      rw [srr, div_le_iff₀ (by linarith only [B0, j0])]
      cases ht : kt R with
      | false =>
        have e : Y = 1 - X := by rw [hY, ht]; simp [s300]
        rw [e]; exact (P_parts h p eR B1.le hP).2 j
      | true =>
        have k := ty ht
        have m3 := mul_le_mul_of_nonneg_right h.A8 Yp.le
        have m2 := mul_le_mul_of_nonneg_right B8.le Yp.le
        have Y7 : Y ≤ 7 / 10 := by linarith only [m3, k, (by norm_num : (1 : ℝ) / 2 ^ 290 ≤ 1)]
        have m5 := mul_le_mul_of_nonneg_left Y7 j0
        linarith only [k, m2, m3, m5, Yp, j0, B0, (by norm_num : (1 : ℝ) / 2 ^ 290 ≤ 1 / 100)]
    have S0 : 0 ≤ srS A (val B) Y 0 := le_trans zero_le_one (srS_one A0 p.B0 Yp y1 0)
    have e : betainc (val B) A Y / s300 (kt R) ^ val B ≤ 1 / 2 ^ 1730 * 4 * (1 / (1 - 95 / 100)) := by
      rw [inc_eq A0 p.B0 Yp y1, mul_div_right_comm]; exact mul_le_mul T S S0 (by positivity)
    have I0 := betainc_nonneg (a := val B) (b := A) p.B0 A0 p.Y0.le (by linarith only [p.X0])
    have q : (1 : ℝ) / 2 ^ 1730 * 4 * (1 / (1 - 95 / 100)) ≤ 1 / 2 * (1 / 2 ^ 1550) := by norm_num
    linarith only [(abs_le.1 i).1, e, I0, q, (by norm_num : (1 : ℝ) / 2 ^ 285 ≤ 1 / 2)]

end Mathri.Special.BetaincReg.F64
