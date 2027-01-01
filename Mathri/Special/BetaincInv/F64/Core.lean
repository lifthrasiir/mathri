/-
The binary64 `betainc_reg_inv` and `betaincc_reg_inv` from what is asked of `invT` (`fnT_spec`): the ends, the pairs of `v` and `1 - v`, and the result decoded.
-/
module

public import Mathri.Special.BetaincInv.Spec64
public import Mathri.Special.BetaincInv.F64.Goal
import Mathri.Special.BetaincInv.F64.ScL
import Mathri.Special.GammaIncInv.F64.Asm
import Mathri.Special.GammaIncInv.F64.Word
import Mathri.F64.FastSum
import Mathri.F64.Exact
import Mathri.Special.BetaincInv.F64.Pow2
import Mathri.F64.Interval
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.BetaincInv
open Mathri.Special.GammaInc.F64 (bnd)
open Mathri.Special.Beta (Pos64 Zero64 Neg64)

set_option exponentiation.threshold 2000

private theorem bw (x : Binary64) : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x

/-- **The result decoded.** -/
theorem dec_ok {z : Binary64} {x : ℝ} (h : EncF z x) (x0 : 0 < x) (x1 : x < 1) :
    let r := (if (decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z)).toNat < (0x8000000000000000#64).toNat)) = true then z else ((d64 0x3ff0000000000000) + z))
    Fin64 r ∧ |val r - x| ≤ 8 * ulp x := by
  intro r
  have hw : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  obtain ⟨fz, ⟨s, -, e⟩ | ⟨s, z0, e, e2⟩⟩ := h
  · have : r = z := by
      unfold signBit at s
      rw [decide_eq_false_iff_not, not_le] at s
      exact ite_eq_left (by rw [decide_eq_true_eq, bw, hw]; exact s)
    rw [this]; exact ⟨fz, e⟩
  · have : r = (d64 0x3ff0000000000000) + z := by
      unfold signBit at s
      rw [decide_eq_true_eq] at s
      exact ite_eq_right (by rw [decide_eq_true_eq, bw, hw]; exact not_lt.2 s)
    rw [this]
    obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    push_cast at v1
    have U0 := ulp_pos64 x
    have ux : ulp x ≤ 1 / 2 ^ 53 := (ulp_le_of_lt x0.ne' (E := 0) (by norm_num) (by rw [abs_of_pos x0]; norm_num; exact x1)).trans (le_of_eq (by norm_num))
    have e' := abs_le.1 e
    have zl : -(5 / 4) ≤ val z := by linarith only [e'.1, x0, ux]
    have f := add_fin f1 fz (by rw [v1, abs_le]; norm_num; constructor <;> linarith only [zl, z0])
    refine ⟨f, ?_⟩
    have w := add_val f
    rw [v1] at w
    by_cases c : val z ≤ -(1 / 2)
    · have g := sterbenz onGrid_one (onGrid_val (neg_fin fz)) (by rw [val_neg fz]; linarith only [c]) (by rw [val_neg fz]; linarith only [zl])
      rw [val_neg fz, sub_neg_eq_add] at g
      rw [w, g]
      linarith only [e, U0]
    · have c := not_le.1 c
      rcases z0.lt_or_eq with z1 | z1
      · have b : |val ((d64 0x3ff0000000000000) + z) - (1 + val z)| ≤ 1 / 2 ^ 54 := by
          rw [w]
          refine (Model.abs_roundAt_sub_le fmt _).trans ?_
          have e3 : Model.halfUlpAt fmt (1 + val z) = ulp (1 + val z) / 2 := by unfold Model.halfUlpAt ulp; ring
          rw [e3]
          have := ulp_le_of_lt (v := 1 + val z) (by linarith only [c]) (E := 0) (by norm_num) (by rw [abs_of_pos (by linarith only [c])]; norm_num; exact z1)
          exact (div_le_div_of_nonneg_right this (by norm_num)).trans (le_of_eq (by norm_num))
        have b := abs_le.1 b
        obtain ⟨k, -, ek, -, hk⟩ := ulp_spec x
        by_cases h2 : x < 1 / 2
        · have e2 := abs_le.1 (e2 h2)
          have := hk (-2) (by rw [abs_of_pos x0]; norm_num; linarith only [e2.2, c, ux])
          have u2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (-54 : ℤ) ≤ k)
          rw [← ek] at u2
          norm_num at u2 b
          rw [abs_le]; constructor <;> linarith only [b.1, b.2, e2.1, e2.2, u2]
        · have := hk (-1) (by rw [abs_of_pos x0]; norm_num; linarith only [not_lt.1 h2])
          have u2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (-53 : ℤ) ≤ k)
          rw [← ek] at u2
          norm_num at u2 b
          rw [abs_le]; constructor <;> linarith only [b.1, b.2, e'.1, e'.2, u2]
      · rw [w, z1, add_zero, roundAt_of_onGrid onGrid_one]
        rw [z1, add_zero] at e
        linarith only [e, U0]

/-- The pairs of `v` and `1 - v`. -/
theorem pair_v {v : Binary64} (fv : Fin64 v) (v0 : 0 < val v) (v1 : val v < 1) :
    PQ (val v) v (d64 0x0) ((d64 0x3ff0000000000000) - v) (((d64 0x3ff0000000000000) - ((d64 0x3ff0000000000000) - v)) - v) := by
  obtain ⟨fz, vz⟩ := of_decodes (w := 0x0) (q := 0) (by decide +kernel)
  obtain ⟨f1, vo⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at vz vo
  have gv := onGrid_val fv
  have v2 : val v ≤ 1 - 1 / 2 ^ 53 := by
    by_contra c
    have := grid_eq_pow gv (j := 0) (by rw [zpow_zero, one_mul]; exact not_le.1 c) (by rw [zpow_zero, one_mul]; exact v1.trans (by norm_num))
    rw [zpow_zero] at this; linarith only [this, v1]
  obtain ⟨K, S⟩ := Mathri.Special.GammaIncInv.F64.pair_ok fv v0 v2
  have fo : Fin64 ((d64 0x3ff0000000000000) - v) := K.fh
  have vv : val ((d64 0x3ff0000000000000) - v) = Model.roundAt fmt (1 - val v) := by rw [sub_val fo, vo]
  have ex : 1 / 2 ≤ val v → val ((d64 0x3ff0000000000000) - v) = 1 - val v := fun h => by
    rw [vv]; exact sterbenz onGrid_one gv (by linarith only [h]) (by linarith only [v1])
  have er : |Model.roundAt fmt (1 - val v) - (1 - val v)| ≤ 1 / 2 ^ 54 := by
    refine (Model.abs_roundAt_sub_le fmt _).trans ?_
    have e3 : Model.halfUlpAt fmt (1 - val v) = ulp (1 - val v) / 2 := by unfold Model.halfUlpAt ulp; ring
    rw [e3]
    have := ulp_le_of_lt (v := 1 - val v) (by linarith only [v1]) (E := 0) (by norm_num) (by rw [abs_of_pos (by linarith only [v1])]; norm_num; exact v0)
    exact (div_le_div_of_nonneg_right this (by norm_num)).trans (le_of_eq (by norm_num))
  rw [← vv] at er
  have er' := abs_le.1 er
  have lo : val v < 1 / 2 → 1 / 2 ≤ val ((d64 0x3ff0000000000000) - v) := fun h => by
    by_contra c
    have h1 := grid_eq_pow gv (j := -1) (by norm_num at er' ⊢; linarith only [er'.1, not_le.1 c]) (by norm_num; linarith only [h])
    norm_num at h1
    linarith only [h1, h]
  have S' : val ((d64 0x3ff0000000000000) - v) + val (((d64 0x3ff0000000000000) - ((d64 0x3ff0000000000000) - v)) - v) = 1 - val v := S
  have sh : |val (((d64 0x3ff0000000000000) - ((d64 0x3ff0000000000000) - v)) - v)| ≤ |val ((d64 0x3ff0000000000000) - v)| / 2 ^ 53 := by
    rw [show val (((d64 0x3ff0000000000000) - ((d64 0x3ff0000000000000) - v)) - v) = 1 - val v - val ((d64 0x3ff0000000000000) - v) by linarith only [S'], abs_sub_comm]
    rcases lt_or_ge (val v) (1 / 2) with h | h
    · rw [abs_of_pos (by linarith only [lo h] : 0 < val ((d64 0x3ff0000000000000) - v))]
      exact er.trans (by linarith only [lo h])
    · rw [ex h, sub_self, abs_zero]; positivity
  refine ⟨⟨fv, fo, fun h => ⟨rfl, ?_⟩, fun h => ?_⟩, fz, K.fl, ?_, sh, by rw [vz, add_zero], S', ?_, ?_⟩
  · by_contra c
    have := ex (not_le.1 c).le
    linarith only [this, h, not_le.1 c]
  · have : 1 / 2 ≤ val v := by
      by_contra c
      linarith only [lo (not_le.1 c), h, not_le.1 c]
    exact ⟨ex this, this⟩
  · show |val (d64 _)| ≤ _
    rw [vz, abs_zero]; positivity
  · have := ge_least fv v0
    exact le_trans (by norm_num) this
  · exact le_trans (by norm_num) (by linarith only [v2] : 1 / 2 ^ 53 ≤ 1 - val v)

/-- 1 for the inverse of `1 - I`. -/
def cw (c : Bool) : BitVec 32 := if c then 1#32 else 0#32

/-- **The core** within 8 ulp. -/
theorem core_ok (f c : Bool) (I : InvOk f) {a b v : Binary64} {x : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fv : Fin64 v) (a0 : 0 < val a) (b0 : 0 < val b)
    (v0 : 0 < val v) (v1 : val v < 1) (R : Root (val a) (val b) (if c = true then 1 - val v else val v) x) :
    Fin64 (coreT f a b v (cw c)) ∧ |val (coreT f a b v (cw c)) - x| ≤ 8 * ulp x := by
  have pr := pair_v fv v0 v1
  obtain ⟨ph, pl, qh, ql, H, e⟩ : ∃ ph pl qh ql, PQ (if c = true then 1 - val v else val v) ph pl qh ql ∧ ∀ lg z,
      (if (decide ((d64 0x52b0000000000000) < (if (decide (b < a)) = true then a else b))) = true then true else (if (if (decide ((if (decide (b < a)) = true then b else a) < (d64 0x4020000000000000))) = true then
        (decide ((d64 0x4590000000000000) < (if (decide (b < a)) = true then a else b))) else false) = true then true else (if (decide ((if (decide (b < a)) = true then b else a) < (d64 0x4770000000000000))) = true then false else true))) = lg →
      (if lg = true then (scLT f a b ph pl qh ql) else (invST f a b ph pl qh ql)) = z → coreT f a b v (cw c) =
        (if (decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z)).toNat < (0x8000000000000000#64).toNat)) = true then z else ((d64 0x3ff0000000000000) + z)) := by
    cases c
    · exact ⟨_, _, _, _, pr, by rintro _ _ rfl rfl; rfl⟩
    · exact ⟨_, _, _, _, pr.symm, by rintro _ _ rfl rfl; rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, (if (decide (b < a)) = true then a else b) = X := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, (if (decide (b < a)) = true then b else a) = m := ⟨_, rfl⟩
  have XM : Fin64 X ∧ val X = max (val a) (val b) ∧ val m = min (val a) (val b) ∧ Fin64 m := by
    by_cases c : val b < val a
    · rw [ite_eq_left (decide_eq_true ((lt_iff fb fa).2 c))] at hX hm
      subst hX hm
      exact ⟨fa, (max_eq_left c.le).symm, (min_eq_right c.le).symm, fb⟩
    · rw [ite_eq_right (by rw [decide_eq_true_eq, lt_iff fb fa]; exact c)] at hX hm
      subst hX hm
      exact ⟨fb, (max_eq_right (not_lt.1 c)).symm, (min_eq_left (not_lt.1 c)).symm, fa⟩
  obtain ⟨fX, vX, vm, fm⟩ := XM
  rw [hX, hm] at e
  obtain ⟨f20, v20⟩ := of_decodes (w := 0x4770000000000000) (q := 2 ^ 120) (by decide +kernel)
  obtain ⟨f8, v8⟩ := of_decodes (w := 0x4020000000000000) (q := 8) (by decide +kernel)
  obtain ⟨f90, v90⟩ := of_decodes (w := 0x4590000000000000) (q := 2 ^ 90) (by decide +kernel)
  obtain ⟨f300, v300⟩ := of_decodes (w := 0x52b0000000000000) (q := 2 ^ 300) (by decide +kernel)
  push_cast at v20 v8 v90 v300
  have d1 := (lt_iff f300 fX).trans (by rw [v300])
  have d2 := (lt_iff fm f8).trans (by rw [v8])
  have d3 := (lt_iff f90 fX).trans (by rw [v90])
  have d4 := (lt_iff fm f20).trans (by rw [v20])
  by_cases L : 2 ^ 300 < val X ∨ val m < 8 ∧ 2 ^ 90 < val X ∨ 2 ^ 120 ≤ val m
  · rw [e true _ (by
      by_cases c1 : 2 ^ 300 < val X
      · rw [ite_eq_left (decide_eq_true (d1.2 c1))]
      · rw [ite_eq_right (by rw [decide_eq_true_eq, d1]; exact c1)]
        by_cases c2 : val m < 8 ∧ 2 ^ 90 < val X
        · have t : (if decide (m < (d64 0x4020000000000000)) = true then decide ((d64 0x4590000000000000) < X) else false) = true := by
            rw [ite_eq_left (decide_eq_true (d2.2 c2.1))]; exact decide_eq_true (d3.2 c2.2)
          rw [ite_eq_left t]
        · have c3 := (L.resolve_left c1).resolve_left c2
          have : ¬ (if decide (m < (d64 0x4020000000000000)) = true then decide ((d64 0x4590000000000000) < X) else false) = true := by
            rw [ite_eq_right (by rw [decide_eq_true_eq, d2]; exact not_lt.2 (le_trans (by norm_num) c3))]; decide
          rw [ite_eq_right this, ite_eq_right (by rw [decide_eq_true_eq, d4]; exact not_lt.2 c3)]) (ite_eq_left rfl)]
    exact dec_ok (scL_spec f I fa fb a0 b0 (by rw [← vX, ← vm]; exact L) R H) R.1 R.2.1
  · rw [not_or, not_or, not_lt, not_and, not_lt, not_le] at L
    obtain ⟨l1, l2, l3⟩ := L
    rw [e false _ (by
      rw [ite_eq_right (by rw [decide_eq_true_eq, d1]; exact not_lt.2 l1)]
      have : ¬ (if decide (m < (d64 0x4020000000000000)) = true then decide ((d64 0x4590000000000000) < X) else false) = true := by
        by_cases c2 : val m < 8
        · rw [ite_eq_left (decide_eq_true (d2.2 c2)), decide_eq_true_eq, d3]; exact not_lt.2 (l2 c2)
        · rw [ite_eq_right (by rw [decide_eq_true_eq, d2]; exact c2)]; decide
      rw [ite_eq_right this, ite_eq_left (decide_eq_true (d4.2 l3))]) (ite_eq_right (by decide))]
    have z0 : |x - x| = 0 := by rw [sub_self, abs_zero]
    exact dec_ok (invS_spec f I fa fb a0 b0 (by rw [← vX]; exact l1) (by rw [← vX, ← vm]; exact fun h => (l2 h).trans (by norm_num)) (by rw [← vm]; exact l3) R H
      ⟨by rw [z0]; exact mul_nonneg (by positivity) R.1.le, by rw [z0]; exact mul_nonneg (by positivity) (by linarith only [R.2.1])⟩ (.inl rfl)).1 R.1 R.2.1

/-! ## The ends -/

/-- The word of `v`, `-0` as `0`. -/
private theorem v0_w (x : Binary64) : (if decide (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x8000000000000000#64) = true then 0#64 else
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = if ExecFloat.Binary.toNatBits x = 2 ^ 63 then 0 else ExecFloat.Binary.toNatBits x := by
  have e : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x8000000000000000#64 ↔ ExecFloat.Binary.toNatBits x = 2 ^ 63 := by
    rw [← BitVec.toNat_inj, bw]; rfl
  by_cases h : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x8000000000000000#64
  · rw [ite_eq_left (decide_eq_true h), ite_eq_left (e.1 h)]; rfl
  · rw [ite_eq_right (by rwa [decide_eq_true_iff]), ite_eq_right fun k => h (e.2 k), bw]

private theorem sub1 (u : BitVec 64) (n : ℕ) (hn : n < 2 ^ 64 - 1) : (u - 1#64).toNat < n ↔ 0 < u.toNat ∧ u.toNat ≤ n := by
  rw [BitVec.toNat_sub]; have := u.isLt; change (2 ^ 64 - 1 + u.toNat) % 2 ^ 64 < n ↔ _
  omega

/-- A parameter in the domain. -/
private def okP (a : Binary64) : Prop := 0 < ExecFloat.Binary.toNatBits a ∧ ExecFloat.Binary.toNatBits a < 0x7ff0000000000000

private theorem okP_iff (a : Binary64) : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) - 1#64).toNat < (0x7fefffffffffffff#64).toNat ↔ okP a := by
  have := sub1 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) 0x7fefffffffffffff (by norm_num)
  rw [bw] at this
  exact this.trans ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by have := h.2; omega⟩⟩

/-- The ends by the words. -/
private theorem ends_cases (f c : Bool) {a b v : Binary64} {w : ℕ}
    (hw : (if ExecFloat.Binary.toNatBits v = 2 ^ 63 then 0 else ExecFloat.Binary.toNatBits v) = w) :
    (¬ okP a ∨ ¬ okP b ∨ 0x3ff0000000000000 < w → endsT f a b v (cw c) = d64 9221120237041090560) ∧
      (okP a → okP b → w = 0 → endsT f a b v (cw c) = at0D c) ∧ (okP a → okP b → w = 0x3ff0000000000000 → endsT f a b v (cw c) = at0D (!c)) := by
  have h0 := v0_w v
  rw [hw] at h0
  have E : ∀ (m : BitVec 64) (ga : Bool), (if decide (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) = 0x8000000000000000#64) = true then 0x0#64 else
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)) = m →
      (if (decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) - (0x1#64)).toNat < (0x7fefffffffffffff#64).toNat)) = true then
        (if (decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b) - (0x1#64)).toNat < (0x7fefffffffffffff#64).toNat)) = true then
        (if (decide ((0x3ff0000000000000#64).toNat < m.toNat)) = true then false else true) else false) else false) = ga →
      endsT f a b v (cw c) = if ga = true then (if (decide (m = (0x0#64))) = true then at0D c else at0D (!c)) else (d64 9221120237041090560) := by
    rintro _ _ rfl rfl; cases c <;> rfl
  generalize (if decide (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) = 0x8000000000000000#64) = true then 0x0#64 else
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)) = m at h0 E
  have e4 : (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 := rfl
  have e1 : m = 0#64 ↔ w = 0 := by rw [← BitVec.toNat_inj, h0]; rfl
  have G : okP a → okP b → w ≤ 0x3ff0000000000000 → endsT f a b v (cw c) = if (decide (m = (0x0#64))) = true then at0D c else at0D (!c) := fun ha hb hv => by
    rw [E m true rfl (by
      rw [ite_eq_left (decide_eq_true ((okP_iff a).2 ha)), ite_eq_left (decide_eq_true ((okP_iff b).2 hb)), ite_eq_right (by rw [decide_eq_true_eq, h0, e4]; omega)]), ite_eq_left rfl]
  refine ⟨fun h => ?_, fun ha hb hv => ?_, fun ha hb hv => ?_⟩
  · rw [E m false rfl (by
      by_cases ha : okP a
      · rw [ite_eq_left (decide_eq_true ((okP_iff a).2 ha))]
        by_cases hb : okP b
        · rw [ite_eq_left (decide_eq_true ((okP_iff b).2 hb)), ite_eq_left (decide_eq_true (by rw [h0, e4]; exact (h.resolve_left (not_not.2 ha)).resolve_left (not_not.2 hb)))]
        · rw [ite_eq_right (by rw [decide_eq_true_eq, okP_iff]; exact hb)]
      · rw [ite_eq_right (by rw [decide_eq_true_eq, okP_iff]; exact ha)])]
    exact ite_eq_right (by decide)
  · rw [G ha hb (by omega), ite_eq_left (decide_eq_true (e1.2 hv))]
  · rw [G ha hb (by omega), ite_eq_right (by rw [decide_eq_true_eq, e1]; omega)]

private theorem w_bad {x : Binary64} (h : ¬ Pos64 x) : ¬ okP x := fun k => h (Mathri.Special.GammaIncInv.F64.pos_of_word k.1 k.2)

private theorem v_bad {p : Binary64} (h : ExecFloat.Binary.isNaN p = true ∨ Neg64 p ∨ p = inf64 ∨ Fin64 p ∧ 1 < val p) :
    0x3ff0000000000000 < ExecFloat.Binary.toNatBits p ∧ ExecFloat.Binary.toNatBits p ≠ 2 ^ 63 := by
  rcases h with h | (rfl | ⟨f, h⟩) | rfl | ⟨f, h⟩
  · have := sp64_nan_word h; omega
  · rw [show ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 from sp64_ninf_val]; norm_num
  · obtain ⟨h1, -, -, h4⟩ := val_word_sign p f
    have a : ¬ ExecFloat.Binary.toNatBits p < 2 ^ 63 := fun j => absurd (h1 j) (not_le.2 h)
    have b : ¬ ExecFloat.Binary.toNatBits p % 2 ^ 63 = 0 := fun j => absurd (h4 j) h.ne
    omega
  · rw [show ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 from sp64_inf_val]; norm_num
  · have h0 : Pos64 p := ⟨f, by linarith only [h]⟩
    have h1 : 0 < ExecFloat.Binary.toNatBits p ∧ ExecFloat.Binary.toNatBits p < 0x7ff0000000000000 := word_pos h0.1 h0.2
    refine ⟨?_, by omega⟩
    by_contra k
    have := (Mathri.Special.GammaIncInv.F64.wT (w := 0x3ff0000000000000) (q := 1) (by decide +kernel) (by norm_num) h0).2.2 (not_lt.1 k)
    push_cast at this; exact absurd this (not_le.2 h)

/-- Which arguments run the core. -/
private theorem fn_cases (f : Bool) (a b v : Binary64) (w : BitVec 32) :
    (okP a → okP b → 0 < ExecFloat.Binary.toNatBits v → ExecFloat.Binary.toNatBits v < 0x3ff0000000000000 → fnT f a b v w = coreT f a b v w) ∧
      (¬ (okP a ∧ okP b ∧ 0 < ExecFloat.Binary.toNatBits v ∧ ExecFloat.Binary.toNatBits v < 0x3ff0000000000000) → fnT f a b v w = endsT f a b v w) := by
  have E : ∀ ok : Bool, (if (decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) - (0x1#64)).toNat < (0x7fefffffffffffff#64).toNat)) = true then
      (if (decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b) - (0x1#64)).toNat < (0x7fefffffffffffff#64).toNat)) = true then
      (decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) - (0x1#64)).toNat < (0x3fefffffffffffff#64).toNat)) else false) else false) = ok →
      fnT f a b v w = if ok = true then coreT f a b v w else endsT f a b v w := by rintro _ rfl; rfl
  have k : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) - 1#64).toNat < (0x3fefffffffffffff#64).toNat ↔
      0 < ExecFloat.Binary.toNatBits v ∧ ExecFloat.Binary.toNatBits v < 0x3ff0000000000000 := by
    have := sub1 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)) 0x3fefffffffffffff (by norm_num)
    rw [bw] at this
    exact this.trans ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
  constructor
  · intro ha hb h1 h2
    rw [E true (by rw [ite_eq_left (decide_eq_true ((okP_iff a).2 ha)), ite_eq_left (decide_eq_true ((okP_iff b).2 hb))]; exact decide_eq_true (k.2 ⟨h1, h2⟩)), ite_eq_left rfl]
  · intro h
    rw [E false (by
      by_cases ha : okP a
      · rw [ite_eq_left (decide_eq_true ((okP_iff a).2 ha))]
        by_cases hb : okP b
        · rw [ite_eq_left (decide_eq_true ((okP_iff b).2 hb)), decide_eq_false_iff_not, k]; exact fun h' => h ⟨ha, hb, h'⟩
        · rw [ite_eq_right (by rw [decide_eq_true_eq, okP_iff]; exact hb)]
      · rw [ite_eq_right (by rw [decide_eq_true_eq, okP_iff]; exact ha)])]
    exact ite_eq_right (by decide)

/-- **`betainc_reg_inv` and `betaincc_reg_inv` within 8 ulp**, with their ends. -/
theorem fnT_spec (f c : Bool) (I : InvOk f) : Spec64 c (fun a b v => fnT f a b v (cw c)) 3 := by
  have wv : ∀ {p : Binary64}, Pos64 p → okP p := fun h => word_pos h.1 h.2
  refine ⟨fun a b v ha hb hv v1 => ?_, fun a b p h => ?_, fun a b p h => ?_, fun a b p ha hb hp => ?_, fun a b p ha hb hp => ?_⟩ <;> dsimp only
  · have P : 0 < (if c = true then 1 - val v else val v) ∧ (if c = true then 1 - val v else val v) < 1 := by
      have := hv.2
      cases c
      · exact ⟨this, v1⟩
      · exact ⟨by rw [ite_eq_left rfl]; linarith only [v1], by rw [ite_eq_left rfl]; linarith only [this]⟩
    obtain ⟨x, R⟩ := Root.exists ha.2 hb.2 P.1 P.2
    refine ⟨x, R.1, R.2.1, fun y y0 y1 => ⟨fun h => ?_, ?_⟩, .inl ?_⟩
    · refine Root.unique ha.2 hb.2 (p := if c = true then 1 - val v else val v) ⟨y0, y1, ?_⟩ R
      rw [← h]; unfold tailR; cases c
      · rfl
      · simp only [ite_true]; ring
    · rintro rfl
      have := R.2.2
      unfold tailR; cases c
      · exact this
      · simp only [ite_true] at this ⊢; rw [this]; ring
    · have w1 : ExecFloat.Binary.toNatBits v < 0x3ff0000000000000 := by
        by_contra k
        have := (Mathri.Special.GammaIncInv.F64.wT (w := 0x3ff0000000000000) (q := 1) (by decide +kernel) (by norm_num) hv).2.1 (not_lt.1 k)
        push_cast at this; exact absurd v1 (not_lt.2 this)
      rw [(fn_cases f a b v _).1 (wv ha) (wv hb) (wv hv).1 w1, show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
      exact core_ok f c I ha.1 hb.1 hv.1 ha.2 hb.2 hv.2 v1 R
  · have k : ¬ okP a ∨ ¬ okP b := h.imp w_bad w_bad
    rw [(fn_cases f a b p _).2 (fun h => k.elim (fun k => k h.1) fun k => k h.2.1), (ends_cases f c rfl).1 (k.imp_right .inl)]; decide
  · have := v_bad h
    rw [(fn_cases f a b p _).2 (fun h => by have := h.2.2.2; omega), (ends_cases f c rfl).1 (.inr (.inr (by rw [ite_eq_right this.2]; exact this.1)))]; decide
  · have h1 := word_zero hp.1 hp.2
    have h2 := toNatBits_lt64 p
    exact ((fn_cases f a b p _).2 (fun h => by have := h.2.2; omega)).trans ((ends_cases f c rfl).2.1 (wv ha) (wv hb) (by split_ifs <;> omega))
  · have h1 : ExecFloat.Binary.toNatBits p = 0x3ff0000000000000 := by rw [hp]; decide +kernel
    exact ((fn_cases f a b p _).2 (fun h => by have := h.2.2; omega)).trans ((ends_cases f c rfl).2.2 (wv ha) (wv hb) (by rw [h1]; norm_num))

end Mathri.Special.BetaincInv.F64
