/-
The forward value in the inverse (`fwd_ok`): `I` or `1 - I` at the point, from the kernels of the binary64 `betainc_reg`, with the errors against either
side that they give.
-/
module

public import Mathri.Special.BetaincInv.F64.IrC
public import Mathri.Special.BetaincReg.F64.Side
import Mathri.Special.BetaincReg.F64.KerK
import Mathri.Special.BetaincReg.Loss
import Mathri.Special.BetaincReg.F64.Ker2
import Mathri.Special.BetaincReg.F64.Low5
import Mathri.Special.BetaincReg.F64.Dif
import Mathri.Special.F64.EllMain
import Mathri.F64.Ovf
import Mathri.F64.Word
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.BetaincInv

/-- The value that the flag `c` names: `1 - I` for `true`. -/
noncomputable def sdV (c : Bool) (I : ℝ) : ℝ := if c then 1 - I else I

/-- The number `(h + l) 2^(k - 2048)` with its ranges, within `E` of `V`. -/
def Fw (h l : Binary64) (k : BitVec 64) (V E : ℝ) : Prop :=
  ∃ K : ℤ, (k.toNat : ℤ) = K + 2048 ∧ -1902 ≤ K ∧ K ≤ 1010 ∧ Fin64 h ∧ Fin64 l ∧ |val l| ≤ |val h| / 2 ^ 50 ∧ Hb K (val h) ∧
    |(val h + val l) * 2 ^ K - V| ≤ E

/-- Above the mean: the flag of two parameters below 8. -/
def fJ (a b x : Binary64) : Bool :=
  if decide (b < (d64 0x4020000000000000)) = true then (decide (a < (x * (a + b)))) else false

/-- The kernels' contract: `c` is the flag, `V` its value, with the error against `V`, and against `1 - V`. -/
structure FwOk (a b x h l : Binary64) (k : BitVec 64) (c : Bool) (I : ℝ) : Prop where
  lo : val a < 8 → val b < 8 → c = fJ a b x ∧ Fw h l k (sdV c I) (681 / 100 / 2 ^ 53 * sdV c I + 1 / 2 ^ 1490)
  mid : (val a < 8 ∧ 8 ≤ val b ∨ 8 ≤ val a ∧ val b < 8) → 1 / 2 ^ 41 ≤ 1 - sdV c I ∧ Fw h l k (sdV c I) (681 / 100 / 2 ^ 53 * sdV c I + 1 / 2 ^ 1490) ∧
    Fw h l k (sdV c I) (705 / 100 / 2 ^ 53 * (1 - sdV c I) + 1 / 2 ^ 1490) ∧
    (5 / 8 ≤ sdV c I → Fw h l k (sdV c I) (650 / 100 / 2 ^ 53 * (1 - sdV c I) + 1 / 2 ^ 1490))
  hi : 8 ≤ val a → 8 ≤ val b → sdV c I ≤ 56 / 100 ∧ Fw h l k (sdV c I) (6985 / 1000 / 2 ^ 53 * sdV c I + 1 / 2 ^ 1480)
  /-- Two parameters below 8, up to the mean: the eight terms and the rest apart. -/
  l8 : val a < 8 → val b < 8 → fJ a b x = false → 1 ≤ val a → val x ≤ 1 / 2 →
    Fw h l k I ((121 / 100 * I + 57 / 10 * betainc (val a + 8) (val b) (val x)) / 2 ^ 53 + 1 / 2 ^ 1490)
  /-- The first one below 8: the series against the slope, and the side of the mean. -/
  sm : val a < 8 → 8 ≤ val b →
    (c = false → 1 < val a → Fw h l k I (43 / 10 * dn (val a) (val b) (val x) / 2 ^ 53 + 1 / 2 ^ 1490) ∧ I ≤ 15 * dn (val a) (val b) (val x) + 1 / 2 ^ 1490) ∧
    (c = true → 1 < val a → val a * (1 - 1 / 2 ^ 29) ≤ (val a + val b) * val x) ∧ (c = false → val a ≤ 1 → (val a + val b) * val x ≤ 9 / 10)
  /-- The second one below 8. -/
  lg : 8 ≤ val a → val b < 8 →
    (c = true → 1 < val b → Fw h l k (1 - I) (43 / 10 * dn (val a) (val b) (val x) / 2 ^ 53 + 1 / 2 ^ 1490) ∧ 1 - I ≤ 15 * dn (val a) (val b) (val x) + 1 / 2 ^ 1490) ∧
    (c = true → val b ≤ 1 → (val a + val b) * (1 - val x) ≤ 9 / 10)

/-- The number of `KOK1` with another bound. -/
private theorem fw_of {co : Bool} {r : KR} {V V' d : ℝ} (h : KOK1 co r V') (s : KS (1 / 2 ^ 1490) r V d) : Fw r.1 r.2.1 r.2.2.1 V (d / 2 ^ 53 + 1 / 2 ^ 1490) := by
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, -⟩ := h
  exact ⟨K, k1, k2, k3, k4, k5, k6, k7, s K k1⟩

private theorem pos_min {x : Binary64} (fx : Fin64 x) (x0 : 0 < val x) : 1 / 2 ^ 1074 ≤ val x := by
  obtain ⟨m, e, h, -, he⟩ := onGrid_val fx
  have p : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  rw [h] at x0 ⊢
  have m0 : (0 : ℝ) < m := pos_of_mul_pos_left x0 p.le
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (by exact_mod_cast m0 : (0 : ℤ) < m)
  have q : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
  rw [show (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 by norm_num] at q
  exact q.trans (le_mul_of_one_le_left p.le m1)

/-- The three bounds of a kernel for one large parameter. -/
private theorem kok_mid {h l : Binary64} {k : BitVec 64} {c : Bool} {V : ℝ} (r : KOK1 true (h, l, k, c) V) : 1 / 2 ^ 41 ≤ 1 - V ∧
    Fw h l k V (681 / 100 / 2 ^ 53 * V + 1 / 2 ^ 1490) ∧ Fw h l k V (705 / 100 / 2 ^ 53 * (1 - V) + 1 / 2 ^ 1490) ∧
    (5 / 8 ≤ V → Fw h l k V (650 / 100 / 2 ^ 53 * (1 - V) + 1 / 2 ^ 1490)) := by
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := r
  obtain ⟨c0, c1, c2⟩ := k9 rfl
  exact ⟨c0, ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩, ⟨K, k1, k2, k3, k4, k5, k6, k7, c1⟩, fun h => ⟨K, k1, k2, k3, k4, k5, k6, k7, c2 h⟩⟩

/-- `sm` from the kernel's paths. -/
private theorem sm_of {a b x : Binary64} {I V' : ℝ} {co : Bool} {k : KR} (a0 : 0 < val a) (b0 : 0 < val b) (x0 : 0 < val x) (x1 : val x < 1)
    (hI : I = betainc (val a) (val b) (val x)) (r : KOK1 co k V')
    (s1 : false = false → k.2.2.2 = true → 1 < val a → KS (1 / 2 ^ 1490) k (betainc (val a) (val b) (1 - (1 - val x))) (43 / 10 * dn (val a) (val b) (1 - (1 - val x))) ∧
      betainc (val a) (val b) (1 - (1 - val x)) ≤ (10 + 43 / 10) * dn (val a) (val b) (1 - (1 - val x)) + 1 / 2 ^ 1490)
    (s3 : false = false → k.2.2.2 = false → 1 < val a → val a * (1 - 1 / 2 ^ 29) ≤ (val b + val a) * (1 - (1 - val x)))
    (s4 : false = false → k.2.2.2 = true → val a ≤ 1 → (val b + val a) * (1 - (1 - val x)) ≤ 9 / 10) :
    ((if k.2.2.2 = true then false else true) = false → 1 < val a → Fw k.1 k.2.1 k.2.2.1 I (43 / 10 * dn (val a) (val b) (val x) / 2 ^ 53 + 1 / 2 ^ 1490) ∧
      I ≤ 15 * dn (val a) (val b) (val x) + 1 / 2 ^ 1490) ∧
    ((if k.2.2.2 = true then false else true) = true → 1 < val a → val a * (1 - 1 / 2 ^ 29) ≤ (val a + val b) * val x) ∧
      ((if k.2.2.2 = true then false else true) = false → val a ≤ 1 → (val a + val b) * val x ≤ 9 / 10) := by
  rw [sub_sub_cancel] at s1 s3 s4
  rw [← hI] at s1
  have d0 := dn_pos a0 b0 x0 x1
  cases c : k.2.2.2 with
  | true =>
    refine ⟨fun _ h1 => ?_, fun h => absurd h (by decide), fun _ h1 => ?_⟩
    · obtain ⟨m1, m2⟩ := s1 rfl c h1
      exact ⟨fw_of r m1, by linarith only [m2, d0]⟩
    · have := s4 rfl c h1
      rwa [add_comm (val b)] at this
  | false =>
    refine ⟨fun h => absurd h (by decide), fun _ h1 => ?_, fun h => absurd h (by decide)⟩
    have := s3 rfl c h1
    rwa [add_comm (val b)] at this

/-- `lg` from the kernel's paths. -/
private theorem lg_of {a b x : Binary64} {I V' : ℝ} {co : Bool} {k : KR} (a0 : 0 < val a) (b0 : 0 < val b) (x0 : 0 < val x) (x1 : val x < 1)
    (hI : betainc (val b) (val a) (1 - val x) = 1 - I) (r : KOK1 co k V')
    (s1 : false = false → k.2.2.2 = true → 1 < val b → KS (1 / 2 ^ 1490) k (betainc (val b) (val a) (1 - val x)) (43 / 10 * dn (val b) (val a) (1 - val x)) ∧
      betainc (val b) (val a) (1 - val x) ≤ (10 + 43 / 10) * dn (val b) (val a) (1 - val x) + 1 / 2 ^ 1490)
    (s4 : false = false → k.2.2.2 = true → val b ≤ 1 → (val a + val b) * (1 - val x) ≤ 9 / 10) :
    (k.2.2.2 = true → 1 < val b → Fw k.1 k.2.1 k.2.2.1 (1 - I) (43 / 10 * dn (val a) (val b) (val x) / 2 ^ 53 + 1 / 2 ^ 1490) ∧
      1 - I ≤ 15 * dn (val a) (val b) (val x) + 1 / 2 ^ 1490) ∧ (k.2.2.2 = true → val b ≤ 1 → (val a + val b) * (1 - val x) ≤ 9 / 10) := by
  rw [hI, dn_symm] at s1
  have d0 := dn_pos a0 b0 x0 x1
  refine ⟨fun c h1 => ?_, fun c h1 => s4 rfl c h1⟩
  obtain ⟨m1, m2⟩ := s1 rfl c h1
  exact ⟨fw_of r m1, by linarith only [m2, d0]⟩

/-- **The forward value.** -/
theorem fwd_ok (f : Bool) {a b x : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fx : Fin64 x) (a0 : 1 / 2 ^ 780 ≤ val a) (b0 : 1 / 2 ^ 780 ≤ val b)
    (x0 : 0 < val x) (x1 : val x < 1) (hx : fJ a b x = true → 1 / 2 ^ 60 ≤ val x) : ∃ h l k c, fwdT f a b x = (h, l, k, c, ()) ∧ FwOk a b x h l k c (betainc (val a) (val b) (val x)) := by
  have p780 : (0 : ℝ) < 1 / 2 ^ 780 := by positivity
  have a0' := lt_of_lt_of_le p780 a0
  have b0' := lt_of_lt_of_le p780 b0
  have lx := pos_min fx x0
  have y53 : 1 / 2 ^ 53 ≤ 1 - val x := by
    have := lt_one_le fx (by rw [abs_of_pos x0]; exact x1)
    rw [abs_of_pos x0] at this
    linarith only [this]
  have ly : 1 / 2 ^ 1074 ≤ 1 - val x := le_trans (by norm_num) y53
  obtain ⟨f8, v8⟩ := of_decodes (w := 0x4020000000000000) (q := 8) (by decide +kernel)
  push_cast at v8
  obtain ⟨fz, vz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at vz
  have hX := Dw.single (a := x) fx fz vz
  have hY : Dw 0 (t2s (d64 0x3ff0000000000000) (-x)) (1 - val x) ∧ Nm (t2s (d64 0x3ff0000000000000) (-x)) := by
    have fn := neg_fin fx
    have b : (1 : ℝ) ≤ 2 ^ 899 := one_le_pow₀ (by norm_num)
    obtain ⟨g1, g2, ts⟩ := t2s_x d64_one.1 fn (by rw [d64_one.2, abs_one]; exact b) (by rw [val_neg fx, abs_neg, abs_of_pos x0]; exact x1.le.trans b)
    have s := ts.sum
    rw [d64_one.2, val_neg fx, ← sub_eq_add_neg] at s
    exact ⟨⟨g1, g2, ts.err.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by norm_num)), by rw [s, sub_self, abs_zero]; positivity⟩, ts.err⟩
  have la : decide (a < d64 0x4020000000000000) = true ↔ val a < 8 := by rw [decide_eq_true_iff, ← v8]; exact lt_iff fa f8
  have lb : decide (b < d64 0x4020000000000000) = true ↔ val b < 8 := by rw [decide_eq_true_iff, ← v8]; exact lt_iff fb f8
  have nf : ∀ {p : Bool} {q : Prop}, (p = true ↔ q) → p = false → ¬q := fun h h' q => by rw [h.2 q] at h'; exact absurd h' (by decide)
  have h2 := k2_low f a b x fa fb fx
  have co := betainc_add_betainc a0' b0' x0.le x1.le
  have e1 : (1 : ℝ) - (1 - val x) = val x := by ring
  have E0 : ∀ (y : Pair) (a8 b8 : Bool), t2s (d64 0x3ff0000000000000) (-x) = y → decide (a < d64 0x4020000000000000) = a8 → decide (b < d64 0x4020000000000000) = b8 →
      ∀ (bo J sw : Bool), (if a8 = true then b8 else false) = bo →
        (if b8 = true then (decide (a < (x * (a + b)))) else false) = J →
        (if bo = true then J else a8) = sw →
      fwdT f a b x =
        let r := if (if a8 = true then true else b8) = true then ker1 f bo (kSt f) (if sw = true then b else a) (if sw = true then a else b)
          (if sw = true then x else y.1, if sw = true then d64 0 else y.2) (if sw = true then y.1 else x, if sw = true then y.2 else d64 0) else K2 f a b x (y.1, y.2)
        (r.1, r.2.1, r.2.2.1, if (if a8 = true then true else b8) = true then (if bo = true then J else (if sw = true then (if r.2.2.2 = true then false else true) else r.2.2.2)) else r.2.2.2, ()) := by
    rintro _ _ _ rfl rfl rfl _ _ _ rfl rfl rfl
    unfold fwdT nearT bothT
    dsimp only [Mathri.Special.GammaInc.F64.bnd]
    split_ifs <;> rfl
  obtain ⟨y, hy⟩ : ∃ y, t2s (d64 0x3ff0000000000000) (-x) = y := ⟨_, rfl⟩
  rw [hy] at hY h2
  have hJ : ∀ {b8}, decide (b < d64 0x4020000000000000) = b8 →
      (if b8 = true then (decide (a < (x * (a + b)))) else false) = fJ a b x := by
    rintro _ rfl; rfl
  obtain ⟨I, hI⟩ : ∃ I, I = betainc (val a) (val b) (val x) := ⟨_, rfl⟩
  have co' : betainc (val b) (val a) (1 - val x) = 1 - I := by rw [hI]; linarith only [co]
  rw [← hI]
  cases p : decide (a < d64 0x4020000000000000) with
  | true =>
    have ka := la.1 p
    cases q : decide (b < d64 0x4020000000000000) with
    | true =>
      have kb := lb.1 q
      have n8 : ¬ 8 ≤ val a := not_le.2 ka
      have n9 : ¬ 8 ≤ val b := not_le.2 kb
      cases J : fJ a b x with
      | false =>
        have kr : KRaw true a b y (x, d64 0) (val x) :=
          ⟨fa, a0', ka.le, fb, b0, kb, hY.1, hY.2, hX.1, hX.2, lx, ly, fun _ => le_trans (by norm_num) y53⟩
        have r := ker1_ok f kr
        have s := (ker1_ext f kr).2.1 rfl
        simp only [ite_true] at s
        rw [← hI] at s
        have s2 := fun h1 h2 => fw_of r (s h1 h2)
        have e := E0 y true true hy p q true false false rfl ((hJ q).trans J) rfl
        refine ⟨_, _, _, _, e, ⟨fun _ _ => ⟨J.symm, ?_⟩, fun h => (h.elim (fun h => n9 h.2) fun h => n8 h.1).elim, fun h => (n8 h).elim, fun _ _ _ h1 h2 => s2 h1 h2,
          fun _ h => (n9 h).elim, fun h => (n8 h).elim⟩⟩
        obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8, -⟩ := r
        change |_ - betainc (val a) (val b) (val x)| ≤ _ * betainc (val a) (val b) (val x) + _ at k8
        rw [← hI] at k8
        exact ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩
      | true =>
        have r := ker1_ok f (bo := true) (a := b) (B := a) (y := (x, d64 0)) (x := y) (X := 1 - val x)
          ⟨fb, b0', kb.le, fa, a0, ka, by rw [e1]; exact hX.1, hX.2, hY.1, hY.2, ly, by rw [e1]; exact lx, fun _ => ?_⟩
        · have e := E0 y true true hy p q true true true rfl ((hJ q).trans J) rfl
          refine ⟨_, _, _, _, e, ⟨fun _ _ => ⟨J.symm, ?_⟩, fun h => (h.elim (fun h => n9 h.2) fun h => n8 h.1).elim, fun h => (n8 h).elim,
            fun _ _ h => absurd (J.symm.trans h) (by decide), fun _ h => (n9 h).elim, fun h => (n8 h).elim⟩⟩
          obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8, -⟩ := r
          change |_ - betainc (val b) (val a) (1 - val x)| ≤ _ * betainc (val b) (val a) (1 - val x) + _ at k8
          rw [co'] at k8
          exact ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩
        · rw [e1]; exact hx J
    | false =>
      have kb := not_lt.1 (nf lb q)
      have n8 : ¬ 8 ≤ val a := not_le.2 ka
      have n9 : ¬ val b < 8 := not_lt.2 kb
      have kr : KRaw false b a (x, d64 0) y (1 - val x) :=
        ⟨fb, b0', kb, fa, a0, ka, by rw [e1]; exact hX.1, hX.2, hY.1, hY.2, ly, by rw [e1]; exact lx, fun c => absurd c (by decide)⟩
      have r := ker1_ok f kr
      have s := ker1_ext f kr
      have e := E0 y true false hy p q false _ true rfl (hJ q) rfl
      refine ⟨_, _, _, _, e, ⟨fun _ h => (n9 h).elim, fun _ => ?_, fun h => (n8 h).elim, fun _ h => (n9 h).elim, fun _ _ => ?_, fun h => (n8 h).elim⟩⟩
      swap
      · rw [show (val b + if false = true then (8 : ℝ) else 0) = val b by simp] at s
        obtain ⟨s1, -, s3, s4⟩ := s
        exact sm_of a0' b0' x0 x1 hI r s1 s3 s4
      have r : KOK1 true (ker1 f false (kSt f) b a (x, d64 0) y) (sdV (if (ker1 f false (kSt f) b a (x, d64 0) y).2.2.2 = true then false else true) I) := by
        generalize ker1 f false (kSt f) b a (x, d64 0) y = k at r
        cases c : k.2.2.2 with
        | true =>
          rw [c] at r
          have r : KOK1 true k (betainc (val a) (val b + 0) (1 - (1 - val x))) := r
          rw [e1, add_zero, ← hI] at r; exact r
        | false =>
          rw [c] at r
          have r : KOK1 true k (betainc (val b + 0) (val a) (1 - val x)) := r
          rw [add_zero, co'] at r; exact r
      exact kok_mid r
  | false =>
    have ka := not_lt.1 (nf la p)
    cases q : decide (b < d64 0x4020000000000000) with
    | true =>
      have kb := lb.1 q
      have n8 : ¬ val a < 8 := not_lt.2 ka
      have n9 : ¬ 8 ≤ val b := not_le.2 kb
      have kr : KRaw false a b y (x, d64 0) (val x) :=
        ⟨fa, a0', ka, fb, b0, kb, hY.1, hY.2, hX.1, hX.2, lx, ly, fun c => absurd c (by decide)⟩
      have r := ker1_ok f kr
      have s := ker1_ext f kr
      have e := E0 y false true hy p q false _ false rfl (hJ q) rfl
      refine ⟨_, _, _, _, e, ⟨fun h => (n8 h).elim, fun _ => ?_, fun _ h => (n9 h).elim, fun h => (n8 h).elim, fun h => (n8 h).elim, fun _ _ => ?_⟩⟩
      swap
      · rw [show (val a + if false = true then (8 : ℝ) else 0) = val a by simp] at s
        obtain ⟨s1, -, -, s4⟩ := s
        exact lg_of a0' b0' x0 x1 co' r s1 s4
      have r : KOK1 true (ker1 f false (kSt f) a b y (x, d64 0)) (sdV (ker1 f false (kSt f) a b y (x, d64 0)).2.2.2 I) := by
        generalize ker1 f false (kSt f) a b y (x, d64 0) = k at r
        cases c : k.2.2.2 with
        | true =>
          rw [c] at r
          have r : KOK1 true k (betainc (val b) (val a + 0) (1 - val x)) := r
          rw [add_zero, co'] at r; exact r
        | false =>
          rw [c] at r
          have r : KOK1 true k (betainc (val a + 0) (val b) (val x)) := r
          rw [add_zero, ← hI] at r; exact r
      exact kok_mid r
    | false =>
      have kb := not_lt.1 (nf lb q)
      have r := h2 ka kb x0 x1
      rw [← hI] at r
      have e := E0 y false false hy p q false _ false rfl (hJ q) rfl
      refine ⟨_, _, _, _, e, ⟨fun h => (not_lt.2 ka h).elim, fun h => (h.elim (fun h => not_lt.2 ka h.1) fun h => not_lt.2 kb h.2).elim, fun _ _ => ?_,
        fun h => (not_lt.2 ka h).elim, fun h => (not_lt.2 ka h).elim, fun _ h => (not_lt.2 kb h).elim⟩⟩
      obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8, k9, -⟩ := r
      exact ⟨k8, K, k1, k2, k3, k4, k5, k6, k7, k9⟩

end Mathri.Special.BetaincInv.F64
