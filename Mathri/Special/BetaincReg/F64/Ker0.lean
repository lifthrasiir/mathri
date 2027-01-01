/-
**The kernel for a parameter below 8**, `A` at most `2^834` (`ker0_spec`): all paths joined.
-/
module

public import Mathri.Special.BetaincReg.F64.KerW
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {b bo : Bool} {St : StF} {a B : Binary64} {ap y x : Pair} {yx : Binary64} {A X : ℝ} {R : Binary64}

/-- What the kernel's flag says. -/
noncomputable def kV (bo P : Bool) (a B : Binary64) (A X : ℝ) : ℝ :=
  if bo then betainc (val a) (val B) X else if P then betainc (val B) A (1 - X) else betainc A (val B) X

/-- What the paths give beyond `KOK`: the series against the slope, and two parameters below 8 with the eight terms before the rest. -/
def KE (t e δ : ℝ) (bo : Bool) (r : KR) (a B : Binary64) (A X : ℝ) : Prop :=
  (bo = false → r.2.2.2 = true → 1 < val B → KS t r (betainc (val B) A (1 - X)) (e * dn (val B) A (1 - X)) ∧ betainc (val B) A (1 - X) ≤ (10 + e) * dn (val B) A (1 - X) + t) ∧
    (bo = true → 1 ≤ val a → X ≤ 1 / 2 → KS t r (betainc (val a) (val B) X) (121 / 100 * betainc (val a) (val B) X + 57 / 10 * betainc A (val B) X)) ∧
      -- the side of the mean that the flag tells
      (bo = false → r.2.2.2 = false → 1 < val B → val B * (1 - δ) ≤ (A + val B) * (1 - X)) ∧
        (bo = false → r.2.2.2 = true → val B ≤ 1 → (A + val B) * (1 - X) ≤ 9 / 10)

private theorem mean_hi (h : KIn false a B ap y x yx A X) (B1 : 1 < val B) (hP : val B < val R) (eR : R = (lamP ap B).1 * yx) :
    val B * (1 - 1 / 2 ^ 30) ≤ (A + val B) * (1 - X) := by
  have hR := (abs_le.1 h.hR).2
  rw [← eR] at hR
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) h.X0
  have r : val B * (1 - 1 / 2 ^ 35) ≤ rR0 A (val B) X := by
    linarith only [hR, hP, B1, (by norm_num : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 50), (by norm_num : (1 : ℝ) / 2 ^ 42 * (1 - 1 / 2 ^ 35) + 1 / 2 ^ 50 ≤ 1 / 2 ^ 35)]
  unfold rR0 lm at r
  rw [le_div_iff₀ (by linarith only [X0])] at r
  have Y0 : 0 < 1 - X := lt_of_lt_of_le (by positivity) h.Y0
  linarith only [r, X0, B1, mul_pos (by linarith only [B1] : 0 < val B) Y0, Y0]

private theorem mean_lo (h : KIn false a B ap y x yx A X) (B1 : val B ≤ 1) (hP : val R ≤ 1 / 2) (eR : R = (lamP ap B).1 * yx) :
    (A + val B) * (1 - X) ≤ 9 / 10 := by
  have hR := (abs_le.1 h.hR).1
  rw [← eR] at hR
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) h.X0
  have Y0 : 0 < 1 - X := lt_of_lt_of_le (by positivity) h.Y0
  have B0 : 0 < val B := lt_of_lt_of_le (by positivity) h.B0
  have r : rR0 A (val B) X ≤ 51 / 100 := by
    linarith only [hR, hP, (by norm_num : (1 : ℝ) / 2 ^ 700 ≤ 1 / 1000), (by norm_num : (1 : ℝ) / 2 ^ 42 ≤ 1 / 1000)]
  unfold rR0 lm at r
  rw [div_le_iff₀ (by linarith only [X0])] at r
  have k := mul_le_mul_of_nonneg_right h.A8 Y0.le
  have k2 := mul_le_mul_of_nonneg_right B1 Y0.le
  have k3 := mul_pos B0 Y0
  linarith only [r, X0, k, k2, k3, Y0]

/-- Two parameters below 8 on the left half, the first at least 1: with the table or the fraction. -/
private theorem bo_far (h : KIn true a B ap y x yx A X) (a1 : 1 ≤ val a) (hX : X ≤ 1 / 2) (eR : R = (lamP ap B).1 * yx) :
    (if 1 < val B then val B else 1 / 2) < val R := by
  have hR := (abs_le.1 h.hR).1
  rw [← eR] at hR
  have eA := h.eA
  simp only [ite_true] at eA
  have B8 := h.B8
  have B0 : 0 < val B := lt_of_lt_of_le (by positivity) h.B0
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) h.X0
  have r : (17 + val B) / 3 ≤ rR0 A (val B) X := by
    unfold rR0 lm
    rw [eA]
    have q : 2 / 3 ≤ 2 * (1 - X) / (1 + X) := by rw [div_le_div_iff₀ (by norm_num) (by linarith only [X0])]; linarith only [hX]
    have := mul_le_mul_of_nonneg_left q (by linarith only [a1, B0] : 0 ≤ val a + 8 + (val B - 1) / 2)
    rw [show ∀ u : ℝ, 2 * u * (1 - X) / (1 + X) = u * (2 * (1 - X) / (1 + X)) by intros; ring]
    linarith only [this, a1]
  have c := (by norm_num : (1 : ℝ) / 2 ^ 700 ≤ 1 / 1000)
  split_ifs <;> linarith only [hR, r, B8, B0, c]

private theorem half : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
  have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel); push_cast at this; exact this

theorem ker0_spec (hSt : StOn St (4998 / 10000) 1505 eSt) (h : KIn bo a B ap y x yx A X) :
    KOK (!bo) (ker0 b bo St a B ap y x yx) (kV bo (ker0 b bo St a B ap y x yx).2.2.2 a B A X) ∧ KE (1 / 2 ^ 1500) (401 / 100) (1 / 2 ^ 30) bo (ker0 b bo St a B ap y x yx) a B A X := by
  have p := h.pre b
  obtain ⟨R, eR⟩ : ∃ R, R = (lamP ap B).1 * yx := ⟨_, rfl⟩
  have fR := h.fR
  have R1 := h.R1
  rw [← eR] at p fR R1
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x4097700000000000) (q := 1500) (by decide +kernel)
  push_cast at v1
  have c0 : R < d64 0x4097700000000000 := (lt_iff fR f1).2 (by rw [v1]; exact R1)
  obtain ⟨fh, vh⟩ := half
  obtain ⟨fo, vo⟩ := d64_one
  have B1' : d64 0x3ff0000000000000 < B ↔ 1 < val B := by rw [lt_iff fo h.fB, vo]
  have R5 : d64 0x3fe0000000000000 < R ↔ 1 / 2 < val R := by rw [lt_iff fh fR, vh]
  -- the pieces
  unfold ker0
  dsimp only
  rw [← eR]
  simp only [c0, ite_true]
  obtain ⟨ys, eys⟩ : ∃ ys, ys = pSd y (w300 (kt R)) := ⟨_, rfl⟩
  rw [← eys]
  obtain ⟨lS, elS⟩ : ∃ lS, lS = m300 (kt R) (lg2 b (pMul b (lamP ap B) ys)) := ⟨_, rfl⟩
  rw [← elS]
  obtain ⟨n, en⟩ : ∃ n, n = nC b (lamP ap B) := ⟨_, rfl⟩
  rw [← en]
  obtain ⟨x', ex⟩ : ∃ x', x' = smX b lS (lnF b B n.1) B := ⟨_, rfl⟩
  rw [← ex]
  obtain ⟨h', eh⟩ : ∃ h', h' = smB b (pMul b (lamP ap B) ys) ys B := ⟨_, rfl⟩
  rw [← eh]
  obtain ⟨E, eE⟩ : ∃ E, E = kExit b a B ys x lS := ⟨_, rfl⟩
  rw [← eE]
  obtain ⟨D, eD⟩ : ∃ D, D = frD b (cN B) (cR B) B n.1 n.2 E := ⟨_, rfl⟩
  rw [← eD]
  obtain ⟨q1, q2, q3, q4, fE⟩ := kD_spec b h p eys elS en eE
  rw [← eD] at q2
  obtain ⟨f2, v2⟩ := of_decodes (w := 0xc09b0c0000000000) (q := -1731) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := 0xc03c000000000000) (q := -28) (by decide +kernel)
  push_cast at v2 v3
  have E1 : E.1 < d64 0xc09b0c0000000000 ↔ val E.1 < -1731 := by rw [← v2]; exact lt_iff fE f2
  have A0 : 0 < A := by linarith only [h.A8]
  have x1 : X < 1 := by linarith only [p.Y0]
  obtain ⟨L, eL⟩ : ∃ L, L = if d64 0x3ff0000000000000 < B then B else d64 0x3fe0000000000000 := ⟨_, rfl⟩
  rw [← eL]
  have hL : Fin64 L ∧ val L = if 1 < val B then val B else 1 / 2 := by
    rw [eL]
    by_cases c : 1 < val B
    · simp only [B1'.2 c, c, ite_true]; exact ⟨h.fB, trivial⟩
    · simp only [_root_.mt B1'.1 c, c, ite_false]; exact ⟨fh, vh⟩
  have LR : L < R ↔ (if 1 < val B then val B else 1 / 2) < val R := by rw [← hL.2]; exact lt_iff hL.1 fR
  by_cases sm : ¬ 1 < val B ∧ ¬ 1 / 2 < val R
  · -- the small form
    have t1 : ¬ d64 0x3ff0000000000000 < B := fun k => sm.1 (B1'.1 k)
    have t2 : ¬ d64 0x3fe0000000000000 < R := fun k => sm.2 (R5.1 k)
    have b1 := not_lt.1 sm.1
    have r5 := not_lt.1 sm.2
    simp only [t1, t2, decide_false, Bool.not_false, Bool.and_true, Bool.true_and]
    cases bo with
    | false =>
      obtain ⟨g1, g2⟩ := q_sm h p eR b1 r5 eys elS en ex eh
      have hx := (kS_spec h p eR b1 r5 eys elS en).2.1
      rw [← ex] at hx
      have X1 : x'.1 < d64 0xc03c000000000000 ↔ val x'.1 < -28 := by rw [← v3]; exact lt_iff hx.own.fh f3
      by_cases c : val x'.1 < -28
      · simp only [X1.2 c, Bool.not_false, ite_true, kV, Bool.false_eq_true, ite_false]; exact ⟨g1 c, (fun _ _ k => absurd k (not_lt.2 b1)), (fun q => absurd q (by decide)), (fun _ q => absurd q (by simp)), fun _ _ _ => mean_lo h b1 r5 eR⟩
      · simp only [_root_.mt X1.1 c, Bool.not_false, ite_true, kV, Bool.false_eq_true, ite_false]; exact ⟨g2 (not_lt.1 c), fun _ k => absurd k (by simp), (fun q => absurd q (by decide)), (fun _ _ q => absurd q (not_lt.2 b1)), fun _ k => absurd k (by simp)⟩
    | true =>
      obtain ⟨s, hx, hh, -⟩ := kS_spec h p eR b1 r5 eys elS en
      rw [← ex] at hx
      rw [← eh] at hh
      have ht := bo_kt h p eR
      have hX3 : 3 / 10 ≤ X := by linarith only [s.y1]
      have E2 : ¬ E.1 < d64 0xc09b0c0000000000 := fun k => absurd (E1.1 k) (not_lt.2 (q3 (bo_X h p ht hX3)))
      obtain ⟨K, G, hD⟩ := q2 (q3 (bo_X h p ht hX3))
      have w := smW_ln b s h.B0 hx hh
      have re := betainc_add_betainc A0 p.B0 p.X0.le x1.le
      rw [show 1 - betainc (val B) A (1 - X) = betainc A (val B) X by linarith only [re]] at w
      have V0 := betainc_nonneg (a := A) (b := val B) A0 p.B0 p.X0.le x1.le
      -- the value is at least about `B`
      have W0 : 1 / 2 ^ 855 ≤ betainc A (val B) X := by
        have t := sm_T s
        rw [show 1 - betainc (val B) A (1 - X) = betainc A (val B) X by linarith only [re], ← sm_T2 s] at t
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := nC_spec b p.hl (by norm_num) (by norm_num) (by linarith only [p.L7])
        have l := (abs_le.1 (lnF_spec b h.A8 h.fB p.B0 b1 g1 g3 g6).2).1
        have l2 : -60 ≤ Real.logb 2 ((A + (val B - 1) / 2) * (1 - X)) := by
          have yb := h.yb rfl
          have := mul_le_mul_of_nonneg_right p.L7 p.Y0.le
          have Lp : 0 < lm A (val B) := by linarith only [p.L7]
          change -60 ≤ Real.logb 2 (lm A (val B) * (1 - X))
          rw [Real.le_logb_iff_rpow_le (by norm_num) (mul_pos Lp p.Y0), show (-60 : ℝ) = ((-60 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
          have e : (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 := by norm_num
          rw [e]; linarith only [this, yb]
        have m := mul_le_mul_of_nonneg_left (by linarith only [l, l2] : -64 ≤ Real.logb 2 ((A + (val B - 1) / 2) * (1 - X)) + smL A (val B)) p.B0.le
        have r := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by
          linarith only [m, b1] : (-64 : ℝ) ≤ val B * (Real.logb 2 ((A + (val B - 1) / 2) * (1 - X)) + smL A (val B)))
        rw [show (-64 : ℝ) = ((-64 : ℤ) : ℝ) by norm_num, Real.rpow_intCast] at r
        have q := mul_le_mul h.B0 r (by positivity) p.B0.le
        have e : (2 : ℝ) ^ (-64 : ℤ) = 1 / 2 ^ 64 := by norm_num
        rw [e] at q
        linarith only [q, t, (by norm_num : (1 : ℝ) / 2 ^ 855 ≤ 1 / 3 * (1 / 2 ^ 780 * (1 / 2 ^ 64)))]
      have k := w_sum h p ht hX3 hD (w.mono (by linarith only [V0])) W0
      simp only [E2, Bool.not_true, Bool.false_eq_true, ite_false, kR, Bool.true_or, ite_true, kV]
      exact ⟨k, fun q => absurd q (by decide), fun _ a1 hX => absurd (bo_far h a1 hX eR) (by rw [ite_eq_right sm.1]; exact not_lt.2 r5), (fun q => absurd q (by decide)), fun q => absurd q (by decide)⟩
  · -- the others
    have t : (!decide (d64 0x3ff0000000000000 < B) && !decide (d64 0x3fe0000000000000 < R)) = false := by
      by_cases c : 1 < val B
      · simp only [B1'.2 c, decide_true, Bool.not_true, Bool.false_and]
      · have c2 : 1 / 2 < val R := by_contra fun k => sm ⟨c, k⟩
        simp only [R5.2 c2, decide_true, Bool.not_true, Bool.and_false]
    simp only [t, Bool.false_and, Bool.false_eq_true, ite_false]
    by_cases P : (if 1 < val B then val B else 1 / 2) < val R
    · simp only [LR.2 P, decide_true, Bool.not_true]
      by_cases c : val E.1 < -1731
      · simp only [E1.2 c, ite_true]
        cases bo with
        | false =>
          simp only [kV, Bool.false_eq_true, ite_false, Bool.not_false]
          exact ⟨kZ (betainc_nonneg A0 p.B0 p.X0.le x1.le) ((q_zero hSt h p eR (q1 c) q4).1 P), (fun _ k => absurd k (by simp)), (fun q => absurd q (by decide)),
            (fun _ _ B1 => mean_hi h B1 (by rwa [ite_eq_left B1] at P) eR), fun _ k => absurd k (by simp)⟩
        | true =>
          simp only [kV, ite_true, Bool.not_true]
          have V0 := betainc_nonneg (a := val a) (b := val B) h.a0 p.B0 p.X0.le x1.le
          have V8 := betainc_nonneg (a := A) (b := val B) A0 p.B0 p.X0.le x1.le
          have V1 := q_both0 hSt h p eR (q1 c) q4 P
          exact ⟨kZ V0 V1, fun q => absurd q (by decide), (fun _ _ _ => kZ_s V0 V1 (by positivity)), (fun q => absurd q (by decide)), fun q => absurd q (by decide)⟩
      · obtain ⟨K, G, hD⟩ := q2 (not_lt.1 c)
        simp only [_root_.mt E1.1 c, ite_false, kR, Bool.or_self, Bool.false_eq_true]
        cases bo with
        | false =>
          simp only [kV, Bool.false_eq_true, ite_false, Bool.not_false]
          exact ⟨q_tab hSt h p eR P eys hD, (fun _ k => absurd k (by simp)), (fun q => absurd q (by decide)),
            (fun _ _ B1 => mean_hi h B1 (by rwa [ite_eq_left B1] at P) eR), fun _ k => absurd k (by simp)⟩
        | true =>
          simp only [kV, ite_true, Bool.not_true]
          obtain ⟨k1, k2⟩ := q_both hSt h p eR P eys hD
          exact ⟨k1, fun q => absurd q (by decide), (fun _ _ _ => k2), (fun q => absurd q (by decide)), fun q => absurd q (by decide)⟩
    · simp only [_root_.mt LR.1 P, decide_false, Bool.not_false]
      have c1 : 1 < val B := by
        by_contra k
        rw [ite_eq_right k] at P
        exact sm ⟨k, P⟩
      have hP : val R ≤ val B := by rw [ite_eq_left c1] at P; exact not_lt.1 P
      cases bo with
      | false =>
        by_cases c : val E.1 < -1731
        · simp only [E1.2 c, ite_true, kV, Bool.false_eq_true, ite_false, Bool.not_false]
          have V0 := betainc_nonneg (a := val B) (b := A) p.B0 A0 p.Y0.le (by linarith only [p.X0])
          have V1 := (q_zero hSt h p eR (q1 c) q4).2 c1 hP
          have d0 := dn_pos (a := val B) (b := A) p.B0 A0 p.Y0 (by linarith only [p.X0])
          exact ⟨kZ V0 V1, fun _ _ _ => ⟨kZ_s V0 V1 (by positivity), by linarith only [d0, V1, (by norm_num : (1 : ℝ) / 2 ^ 1550 ≤ 1 / 2 ^ 1500)]⟩, (fun q => absurd q (by decide)), (fun _ q => absurd q (by simp)), fun _ _ B1 => absurd c1 (not_lt.2 B1)⟩
        · obtain ⟨K, G, hD⟩ := q2 (not_lt.1 c)
          simp only [_root_.mt E1.1 c, ite_false, kR, Bool.false_eq_true, kV, ite_true, Bool.not_false]
          obtain ⟨k1, k2, k3⟩ := q_ser h p eR c1.le hP eys hD
          exact ⟨k1, fun _ _ _ => ⟨k2, by
            have d0 := dn_pos (a := val B) (b := A) p.B0 A0 p.Y0 (by linarith only [p.X0])
            linarith only [k3, d0, (by positivity : (0 : ℝ) < 1 / 2 ^ 1500)]⟩, (fun q => absurd q (by decide)), (fun _ q => absurd q (by simp)), fun _ _ B1 => absurd c1 (not_lt.2 B1)⟩
      | true =>
        have ht := bo_kt h p eR
        have hX3 : 3 / 10 ≤ X := by linarith only [(P_parts h p eR c1.le hP).1]
        have c := q3 (bo_X h p ht hX3)
        obtain ⟨K, G, hD⟩ := q2 c
        obtain ⟨w, W0⟩ := w_ser h p eR ht c1.le hP eys hD
        have k := w_sum h p ht hX3 hD w W0
        simp only [_root_.mt E1.1 (not_lt.2 c), ite_false, kR, Bool.or_true, ite_true, Bool.false_eq_true, kV, Bool.not_true]
        exact ⟨k, fun q => absurd q (by decide), fun _ a1 hX => absurd (bo_far h a1 hX eR) (by rw [ite_eq_left c1]; exact not_lt.2 hP), (fun q => absurd q (by decide)), fun q => absurd q (by decide)⟩

end Mathri.Special.BetaincReg.F64
