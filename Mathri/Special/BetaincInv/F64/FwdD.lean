/-
The forward value against the slope (`fwd_dn`): the error of the kernels, as a relative error of the root, is below 6.95 units of `2^-53` on every path.
-/
module

public import Mathri.Special.BetaincInv.F64.Fwd
public import Mathri.Special.BetaincInv.F64.Goal
import Mathri.Special.BetaincInv.Mills
import Mathri.Special.BetaincReg.F64.DW
import Mathri.Special.BetaincReg.Loss
import Mathri.F64.Word
import Mathri.F64.Ovf
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.BetaincInv

/-- `z (a + b)`, rounded twice. -/
theorem zab_near {a b z : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fz : Fin64 z) (a0 : 0 < val a) (b0 : 0 < val b) (a1 : val a ≤ 2 ^ 300) (b1 : val b ≤ 2 ^ 300)
    (z0 : 0 < val z) (z1 : val z ≤ 1) :
    Fin64 (z * (a + b)) ∧ |val (z * (a + b)) - val z * (val a + val b)| ≤ 1 / 2 ^ 50 * (val z * (val a + val b)) + 1 / 2 ^ 1075 := by
  have p := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 302 ≤ 1000)
  have q : (2 : ℝ) ^ 302 = 4 * 2 ^ 300 := by norm_num
  have s0 : 0 < val a + val b := by positivity
  obtain ⟨f, -, -, r⟩ := add_rel fa fb (by rw [abs_of_pos s0]; linarith only [a1, b1, p, q, s0])
  rw [abs_of_pos s0] at r
  have r' := abs_le.1 r
  have m := mul_le_mul_of_nonneg_left r z0.le
  rw [← abs_of_pos z0, ← abs_mul, abs_of_pos z0, mul_sub] at m
  have t0 : 0 < val (a + b) := by linarith only [r'.1, s0]
  have P0 : 0 < val z * val (a + b) := mul_pos z0 t0
  have P1 : val z * val (a + b) ≤ 2 ^ 302 := (mul_le_of_le_one_left t0.le z1).trans (by linarith only [r'.2, a1, b1, q, s0])
  have f2 := mul_fin fz f (by
    rw [abs_of_pos P0, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast]
    exact P1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have e : |val (z * (a + b)) - val z * val (a + b)| ≤ 1 / 2 ^ 53 * (val z * val (a + b)) + 1 / 2 ^ 1075 := by
    rw [mul_val f2]
    have := roundAt_err (val z * val (a + b))
    rwa [u_eq, show η = 1 / 2 ^ 1075 by rw [one_div, ← zpow_natCast, ← zpow_neg]; rfl, abs_of_pos P0, show (9007199254740992 : ℝ) = 2 ^ 53 by norm_num] at this
  refine ⟨f2, ?_⟩
  have := (abs_sub_le (val (z * (a + b))) (val z * val (a + b)) (val z * (val a + val b))).trans (add_le_add e m)
  have m2 := (abs_le.1 m).2
  have w := mul_pos z0 s0
  linarith only [this, m2, w]

/-- The error of the forward value, all that the comparison needs. -/
structure FwD (a b x : ℝ) (V E : ℝ) (I : ℝ) : Prop where
  e0 : 0 ≤ E
  /-- As a relative error of the root. -/
  sl : E * (1 - x) ≤ 695 / 100 / 2 ^ 53 * dn a b x + 1 / 2 ^ 1479
  /-- A tiny value goes with a tiny slope. -/
  tn : V * (1 - x) ≤ 16 * dn a b x + 1 / 2 ^ 1479
  hi : E ≤ 1 / 2 ^ 13 * I + 1 / 2 ^ 1479
  hj : E ≤ 1 / 2 ^ 13 * (1 - I) + 1 / 2 ^ 1479
  /-- The other side is not much smaller. -/
  vi : V ≤ 2 ^ 45 * I + 1 / 2 ^ 1479
  vj : V ≤ 2 ^ 45 * (1 - I) + 1 / 2 ^ 1479

theorem slope_I {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) : dn a b x ≤ a * betainc a b x := by
  rw [inc_eq hb ha h0 h1, srT, ← mul_assoc, mul_div_cancel₀ _ ha.ne']
  exact le_mul_of_one_le_right (dn_pos ha hb h0 h1).le (srS_one hb ha h0 h1 0)

theorem slope_J {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) : dn a b x ≤ b * (1 - betainc a b x) := by
  have := slope_I hb ha (x := 1 - x) (by linarith only [h1]) (by linarith only [h0])
  rw [dn_symm] at this
  have co := betainc_add_betainc ha hb h0.le h1.le
  rwa [show betainc b a (1 - x) = 1 - betainc a b x by linarith only [co]] at this

/-- From a bound `E ≤ F` with `F` small against the slope. -/
private theorem fwd_of {a b x V E F I : ℝ} (e0 : 0 ≤ E) (h1 : x ≤ 1 / 2) (hE : E ≤ F) (hF : F * (1 - x) ≤ 695 / 100 / 2 ^ 53 * dn a b x + 1 / 2 ^ 1479)
    (hV : V * (1 - x) ≤ 16 * dn a b x + 1 / 2 ^ 1479) (hi : E ≤ 1 / 2 ^ 13 * I + 1 / 2 ^ 1479) (hj : E ≤ 1 / 2 ^ 13 * (1 - I) + 1 / 2 ^ 1479)
    (hv : V ≤ 2 ^ 45 * I + 1 / 2 ^ 1479 ∧ V ≤ 2 ^ 45 * (1 - I) + 1 / 2 ^ 1479) : FwD a b x V E I :=
  ⟨e0, (mul_le_mul_of_nonneg_right hE (by linarith only [h1])).trans hF, hV, hi, hj, hv.1, hv.2⟩

/-- `Fw` bounds one number. -/
theorem Fw.err {h l : Binary64} {k : BitVec 64} {V E : ℝ} {K : ℤ} (H : Fw h l k V E) (hk : (k.toNat : ℤ) = K + 2048) : |(val h + val l) * 2 ^ K - V| ≤ E := by
  obtain ⟨K', k1, -, -, -, -, -, -, r⟩ := H
  have : K' = K := by omega
  rwa [this] at r

/-- **The forward value against the slope**, left of 1/2, where the program compares it: `a > 1`, or `x (a + b)` from about 1. -/
theorem fwd_dn (f : Bool) {a b x : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fx : Fin64 x) (D : IDom (val a) (val b))
    (x0 : 0 < val x) (x1 : val x ≤ 1 / 2) (br : 1 < val a ∨ 1 < val (x * (a + b))) :
    ∃ h l k c E, fwdT f a b x = (h, l, k, c, ()) ∧ Fw h l k (sdV c (betainc (val a) (val b) (val x))) E ∧
      FwD (val a) (val b) (val x) (sdV c (betainc (val a) (val b) (val x))) E (betainc (val a) (val b) (val x)) := by
  have a0 := D.a0
  have b0 := D.b0
  have hx1 : val x < 1 := by linarith only [x1]
  have w0 : 0 < 1 - val x := by linarith only [x1]
  have am := (le_max_left _ _).trans D.hi
  have bm := (le_max_right _ _).trans D.hi
  have lo : 1 / 2 ^ 322 ≤ min (val a) (val b) := by
    refine le_trans ?_ D.mn
    have := pow_le_pow_left₀ (by positivity) (le_min D.mx (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1)) 2
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) this
    norm_num
  have p780 : (1 : ℝ) / 2 ^ 780 ≤ 1 / 2 ^ 322 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have al := lo.trans (min_le_left _ _)
  have bl := lo.trans (min_le_right _ _)
  obtain ⟨fr, er⟩ := zab_near fa fb fx a0 b0 am bm x0 hx1.le
  have er' := abs_le.1 er
  have t1075 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 322) := by norm_num
  have m0 := mul_pos x0 (by positivity : 0 < val a + val b)
  have x2 := mul_le_mul_of_nonneg_left x1 (by positivity : 0 ≤ val a + val b)
  have t29 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 60 := by norm_num
  have br2 : 1 < val (x * (a + b)) → 1 - 1 / 2 ^ 28 ≤ (val a + val b) * val x := fun h => by linarith only [h, er'.2, t29, m0]
  -- the flag of two parameters below 8
  have J1 : fJ a b x = true → val a * (1 - 1 / 2 ^ 29) ≤ (val a + val b) * val x := fun h => by
    unfold fJ at h
    split_ifs at h with c
    have := (lt_iff fa fr).1 (of_decide_eq_true h)
    linarith only [this, er'.2, t1075, al, m0]
  have J2 : val b < 8 → fJ a b x = false → val (x * (a + b)) ≤ val a := fun b8 h => by
    obtain ⟨f8, v8⟩ := of_decodes (w := 0x4020000000000000) (q := 8) (by decide +kernel)
    push_cast at v8
    unfold fJ at h
    rw [ite_eq_left (decide_eq_true ((lt_iff fb f8).2 (by rw [v8]; exact b8)))] at h
    exact not_lt.1 (_root_.mt (lt_iff fa fr).2 (of_decide_eq_false h))
  have J0 : val b < 8 → fJ a b x = false → (val a + val b) * val x ≤ val a * (1 + 1 / 2 ^ 28) := fun b8 h => by
    have := J2 b8 h
    linarith only [this, er'.1, t1075, al, m0]
  have hx60 : fJ a b x = true → 1 / 2 ^ 60 ≤ val x := fun h => by
    have h1 := J1 h
    have b8 : val b < 8 := by
      obtain ⟨f8, v8⟩ := of_decodes (w := 0x4020000000000000) (q := 8) (by decide +kernel)
      push_cast at v8
      unfold fJ at h
      split_ifs at h with c
      rw [← v8]; exact (lt_iff fb f8).1 (of_decide_eq_true c)
    have a9 : val a ≤ 9 := by linarith only [h1, x2, b8]
    have m := mul_le_mul_of_nonneg_right (by linarith only [a9, b8] : val a + val b ≤ 17) x0.le
    rcases br with q | q
    · linarith only [m, h1, q]
    · linarith only [m, br2 q]
  obtain ⟨h, l, k, c, e, W⟩ := fwd_ok f fa fb fx (p780.trans al) (p780.trans bl) x0 hx1 hx60
  obtain ⟨I, hI⟩ : ∃ I, I = betainc (val a) (val b) (val x) := ⟨_, rfl⟩
  have sI := slope_I a0 b0 x0 hx1
  have sJ := slope_J a0 b0 x0 hx1
  have D0 := dn_pos a0 b0 x0 hx1
  have I0 := betainc_nonneg a0 b0 x0.le hx1.le
  have I1 := betainc_le_one a0 b0 x0.le hx1.le
  have K1 := @kJ1 (val a) (val b) (val x) a0
  have K2 := fun h h' => @kJ2' (val a) (val b) (val x) h h' b0 x0 x1
  have K8 := fun h => @kI8 (val a) (val b) (val x) h b0 x0 x1
  have K2x := fun h h' => @kJ2 (val a) (val b) (val x) h h' x0 hx1
  have KI := fun h h' => @kIb (val a) (val b) (val x) h h' b0 x0 x1
  rw [← hI] at W sI sJ I0 I1 K1 K2 K8 K2x KI ⊢
  obtain ⟨d, hd⟩ : ∃ d, d = dn (val a) (val b) (val x) := ⟨_, rfl⟩
  rw [← hd] at sI sJ D0 K1 K2 K8 K2x KI
  have dI : val a ≤ 8 → d ≤ 8 * I := fun h => sI.trans (mul_le_mul_of_nonneg_right h I0)
  have dJ : val b ≤ 8 → d ≤ 8 * (1 - I) := fun h => sJ.trans (mul_le_mul_of_nonneg_right h (by linarith only [I1]))
  have t0 : (0 : ℝ) < 1 / 2 ^ 1490 := by positivity
  have t1 : (1 : ℝ) / 2 ^ 1490 ≤ 1 / 2 ^ 1480 := by norm_num
  have t2 : (1 : ℝ) / 2 ^ 1480 * 2 = 1 / 2 ^ 1479 := by norm_num
  have w1 : 1 - val x ≤ 1 := by linarith only [x0]
  have w2 : 1 / 2 ≤ 1 - val x := by linarith only [x1]
  -- `1 - I` from about the mean on
  have JJ : val a * (1 - 1 / 2 ^ 28) ≤ (val a + val b) * val x → 1 - 1 / 2 ^ 28 ≤ (val a + val b) * val x → val a ≤ 8 → (1 - val x) * (1 - I) ≤ 102 / 100 * d := fun h h' h8 => by
    rcases le_total (val a) 2 with q | q
    · exact K1 q b0 x0 x1 h h'
    · exact K2 q h8 h
  refine ⟨h, l, k, c, ?_⟩
  -- the error itself
  have fin : ∀ F, Fw h l k (sdV c I) F → (∀ E, (∀ G, Fw h l k (sdV c I) G → E ≤ G) → 0 ≤ E → FwD (val a) (val b) (val x) (sdV c I) E I) →
      ∃ E, fwdT f a b x = (h, l, k, c, ()) ∧ Fw h l k (sdV c I) E ∧ FwD (val a) (val b) (val x) (sdV c I) E I := fun F H g => by
    obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ := H
    exact ⟨_, e, ⟨K, k1, k2, k3, k4, k5, k6, k7, le_rfl⟩, g _ (fun G hG => hG.err k1) (abs_nonneg _)⟩
  rcases lt_or_ge (val a) 8 with a8 | a8 <;> rcases lt_or_ge (val b) 8 with b8 | b8
  · obtain ⟨ec, W1⟩ := W.lo a8 b8
    refine fin _ W1 fun E hE E0 => ?_
    have e1 := hE _ W1
    cases J : fJ a b x with
    | true =>
      rw [J] at ec
      subst ec
      simp only [sdV, ite_true] at e1 ⊢
      have j1 := J1 J
      have k := JJ (by linarith only [j1, a0]) (br.elim (fun q => by linarith only [q, j1]) br2) a8.le
      have dd := dI a8.le
      have k' := mul_le_mul_of_nonneg_right w2 (by linarith only [I1] : 0 ≤ 1 - I)
      exact fwd_of E0 x1 e1 (by rw [← hd]; linarith only [k, D0, w1, t0, t1, t2, mul_le_mul_of_nonneg_right w1 t0.le]) (by
        rw [← hd]; linarith only [k, D0, t0, t1, t2]) (by linarith only [e1, k, k', dd, t0, t1, t2, I0]) (by linarith only [e1, I1, t0, t1, t2])
        ⟨by linarith only [k, k', dd, t0, t1, t2, I0], by linarith only [I1, t0, t1, t2]⟩
    | false =>
      rw [J] at ec
      subst ec
      simp only [sdV, Bool.false_eq_true, ite_false] at e1 hE ⊢
      have a1 : 1 ≤ val a := br.elim le_of_lt fun q => q.le.trans (J2 b8 J)
      have e2 := hE _ (W.l8 a8 b8 J a1 x1)
      have k := KI a1 a8.le (J0 b8 J)
      have I8 := betainc_nonneg (a := val a + 8) (b := val b) (by positivity) b0 x0.le hx1.le
      have dd := dJ b8.le
      have iw := mul_le_mul_of_nonneg_left w1 I0
      exact fwd_of E0 x1 e2 (by
        rw [← hd]
        have := mul_le_mul_of_nonneg_left w1 (by positivity : 0 ≤ (121 / 100 * I + 57 / 10 * betainc (val a + 8) (val b) (val x)) / 2 ^ 53 + 1 / 2 ^ 1490)
        linarith only [this, k, D0, t0, t1, t2]) (by rw [← hd]; linarith only [iw, k, I8, D0, t0, t1, t2])
        (by linarith only [e1, I0, t0, t1, t2]) (by linarith only [e2, k, dd, D0, I1, t0, t1, t2])
        ⟨by linarith only [I0, t0, t1, t2], by linarith only [k, I8, dd, I1, t0, t1, t2]⟩
  · obtain ⟨W0, W1, W2, -⟩ := W.mid (.inl ⟨a8, b8⟩)
    obtain ⟨s1, s2, s3⟩ := W.sm a8 b8
    rw [← hd] at s1
    refine fin _ W1 fun E hE E0 => ?_
    have e1 := hE _ W1
    have e2 := hE _ W2
    cases c with
    | true =>
      simp only [sdV, ite_true] at e1 e2 W0 ⊢
      have k : (1 - val x) * (1 - I) ≤ 102 / 100 * d := by
        rcases lt_or_ge 1 (val a) with q | q
        · have := s2 rfl q
          exact JJ (by linarith only [this, a0]) (by linarith only [this, q]) a8.le
        · have := br2 (br.resolve_left (not_lt.2 q))
          exact JJ (by linarith only [this, q]) this a8.le
      exact fwd_of E0 x1 e1 (by rw [← hd]; linarith only [k, D0, w1, t0, t1, t2, mul_le_mul_of_nonneg_right w1 t0.le]) (by
        rw [← hd]; linarith only [k, D0, t0, t1, t2]) (by linarith only [e2, I0, t0, t1, t2]) (by linarith only [e1, I1, t0, t1, t2])
        ⟨by linarith only [W0, I0, I1, t0, t1, t2], by linarith only [W0, I0, I1, t0, t1, t2]⟩
    | false =>
      simp only [sdV, Bool.false_eq_true, ite_false] at e1 e2 hE W0 ⊢
      have q : 1 < val a := by
        by_contra q
        have := br2 (br.resolve_left q)
        linarith only [this, s3 rfl (not_lt.1 q)]
      obtain ⟨m1, m2⟩ := s1 rfl q
      have iw := mul_le_mul_of_nonneg_left w1 I0
      exact fwd_of E0 x1 (hE _ m1) (by
        rw [← hd]
        have := mul_le_mul_of_nonneg_left w1 (by positivity : 0 ≤ 43 / 10 * d / 2 ^ 53 + 1 / 2 ^ 1490)
        linarith only [this, D0, t0, t1, t2]) (by rw [← hd]; linarith only [iw, m2, D0, t0, t1, t2])
        (by linarith only [e1, I0, t0, t1, t2]) (by linarith only [e2, I1, t0, t1, t2])
        ⟨by linarith only [W0, I0, I1, t0, t1, t2], by linarith only [W0, I0, I1, t0, t1, t2]⟩
  · obtain ⟨W0, W1, W2, -⟩ := W.mid (.inr ⟨a8, b8⟩)
    obtain ⟨s1, s2⟩ := W.lg a8 b8
    rw [← hd] at s1
    refine fin _ W1 fun E hE E0 => ?_
    have e1 := hE _ W1
    have e2 := hE _ W2
    cases c with
    | true =>
      simp only [sdV, ite_true] at e1 e2 hE W0 ⊢
      have q : 1 < val b := by
        by_contra q
        have := mul_le_mul_of_nonneg_left w2 (by positivity : 0 ≤ val a + val b)
        linarith only [this, s2 rfl (not_lt.1 q), a8, b0]
      obtain ⟨m1, m2⟩ := s1 rfl q
      have iw := mul_le_mul_of_nonneg_left w1 (by linarith only [I1] : 0 ≤ 1 - I)
      exact fwd_of E0 x1 (hE _ m1) (by
        rw [← hd]
        have := mul_le_mul_of_nonneg_left w1 (by positivity : 0 ≤ 43 / 10 * d / 2 ^ 53 + 1 / 2 ^ 1490)
        linarith only [this, D0, t0, t1, t2]) (by rw [← hd]; linarith only [iw, m2, D0, t0, t1, t2])
        (by linarith only [e2, I0, t0, t1, t2]) (by linarith only [e1, I1, t0, t1, t2])
        ⟨by linarith only [W0, I0, I1, t0, t1, t2], by linarith only [W0, I0, I1, t0, t1, t2]⟩
    | false =>
      simp only [sdV, Bool.false_eq_true, ite_false] at e1 e2 W0 ⊢
      have k := K8 a8 (by linarith only [x2, a8, b8])
      exact fwd_of E0 x1 e1 (by rw [← hd]; linarith only [k, D0, w1, t0, t1, t2, mul_le_mul_of_nonneg_right w1 t0.le]) (by
        rw [← hd]; linarith only [k, D0, t0, t1, t2]) (by linarith only [e1, I0, t0, t1, t2]) (by linarith only [e2, I1, t0, t1, t2])
        ⟨by linarith only [W0, I0, I1, t0, t1, t2], by linarith only [W0, I0, I1, t0, t1, t2]⟩
  · obtain ⟨V5, W1⟩ := W.hi a8 b8
    refine fin _ W1 fun E hE E0 => ?_
    have e1 := hE _ W1
    -- beyond the mean, `1 - I`; before it `I`
    have hm : (1 - val x) * (1 - I) ≤ 1 / 2 * d ∨ (1 - val x) * I ≤ 71 / 100 * d := by
      rcases le_total (val a) ((val a + val b) * val x) with q | q
      · left
        refine (K2x (by linarith only [a8]) (by linarith only [q, x2]) q).trans (mul_le_mul_of_nonneg_right ?_ D0.le)
        refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
        rw [div_le_iff₀ a0]; linarith only [a8, x0]
      · exact .inr (K8 a8 (by linarith only [q]))
    have V0 : 0 ≤ sdV c I := by unfold sdV; split_ifs <;> linarith only [I0, I1]
    have k : (1 - val x) * sdV c I ≤ 91 / 100 * d := by
      have g : ∀ {u v : ℝ}, u ≤ 56 / 100 → v = 1 - u → (1 - val x) * u ≤ 128 / 100 * ((1 - val x) * v) := fun {u v} h1 h2 => by
        have := mul_le_mul_of_nonneg_left (by linarith only [h1, h2] : u ≤ 128 / 100 * v) w0.le
        linarith only [this]
      cases c with
      | true =>
        simp only [sdV, ite_true] at V5 ⊢
        rcases hm with q | q
        · linarith only [q, D0]
        · linarith only [q, D0, g V5 (by ring : I = 1 - (1 - I))]
      | false =>
        simp only [sdV, Bool.false_eq_true, ite_false] at V5 ⊢
        rcases hm with q | q
        · linarith only [q, D0, g V5 rfl]
        · linarith only [q, D0]
    have hh : E ≤ 1 / 2 ^ 13 * I + 1 / 2 ^ 1479 ∧ E ≤ 1 / 2 ^ 13 * (1 - I) + 1 / 2 ^ 1479 := by
      cases c with
      | true => simp only [sdV, ite_true] at V5 V0 e1; exact ⟨by linarith only [V5, V0, e1, t2, t0, t1], by linarith only [V5, V0, e1, t2, t0, t1]⟩
      | false => simp only [sdV, Bool.false_eq_true, ite_false] at V5 V0 e1; exact ⟨by linarith only [V5, V0, e1, t2, t0, t1], by linarith only [V5, V0, e1, t2, t0, t1]⟩
    exact fwd_of E0 x1 e1 (by
      rw [← hd]; linarith only [k, D0, w1, t0, t1, t2, mul_le_mul_of_nonneg_right w1 (t0.le.trans t1)]) (by
      rw [← hd]; linarith only [k, D0, t0, t1, t2]) hh.1 hh.2 (by
        cases c with
        | true => simp only [sdV, ite_true] at V5 V0 ⊢; exact ⟨by linarith only [V5, V0, t2, t0, t1], by linarith only [V0, t2, t0, t1]⟩
        | false => simp only [sdV, Bool.false_eq_true, ite_false] at V5 V0 ⊢; exact ⟨by linarith only [V0, t2, t0, t1], by linarith only [V5, V0, t2, t0, t1]⟩)

end Mathri.Special.BetaincInv.F64
