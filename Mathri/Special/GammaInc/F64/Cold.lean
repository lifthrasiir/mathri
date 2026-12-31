/-
`pqF` on finite positive arguments (`pqF_pos`): the joined programs in their range, a tiny `x` scaled, a tiny `a` through `Q(a·2^k)·2^-k`,
and 0, 1/2 and 1 beyond `2^498`.
-/
module

public import Mathri.Special.GammaInc.F64.Fn
public import Mathri.Special.GammaInc.F64.Main
public import Mathri.Special.GammaInc.F64.MainS
public import Mathri.Special.GammaInc.Spec64
import Mathri.Special.GammaInc.F64.Half
import Mathri.Special.GammaInc.Vanish
import Mathri.Special.GammaInc.TinyA
import Mathri.F64.Interval
import Mathri.F64.Word
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Beta (Pos64)

set_option exponentiation.threshold 2000

/-- **Both programs**, `2^-460 ≤ a ≤ 2^498`. -/
theorem ker_any (b : Bool) {K : Ker64} (hK : ChKerGood K) {D : SC} {R : Rows} (HB : R.Big b K) (HR : R.Small b D) (c : Bool) {a x xN : Binary64} {off : ℕ} (fa : Fin64 a)
    (fx : Fin64 x) (fN : Fin64 xN) (a0 : 1 / 2 ^ 460 ≤ val a) (a2 : val a ≤ 2 ^ 498) (x0 : 1 / 2 ^ 1074 ≤ val x) (x2 : val x ≤ 2 ^ 498) (hN : val xN = val x * 2 ^ off)
    (n1 : 1 / 2 ^ 500 ≤ val xN) (n2 : val xN ≤ 2 ^ 498) (ho : off ≤ 600) (h : 1 / 2 ^ 460 ≤ val x ∨ val a ≤ 3) :
    Close64 (kerF b K R c a x xN (BitVec.ofNat 64 off)) (pqR c (val a) (val x)) 3 := by
  rcases lt_or_ge (val a) 1 with a1 | a1
  · exact (ker_small b hK HR c fa fx fN a0 a1 x0 x2 hN n1 n2 ho).1
  have ap : 0 < val a := by linarith only [a1]
  refine ker_big b HB c fa fx fN a1 a2 (lt_of_lt_of_le (by positivity) x0) x2 hN n1 n2 ho ?_ ?_
  · rw [le_div_iff₀ ap]
    rcases h with h | h
    · exact (mul_le_mul_of_nonneg_left a2 (by positivity)).trans (le_trans (by norm_num) h)
    · exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_trans (by norm_num) x0)
  · exact h.imp (fun h => le_trans (by norm_num) h) fun h => by linarith only [h]

/-! ## The words -/

private theorem wT {w : ℕ} {q : ℚ} (h : decodes w q = true) (hw : w < 2 ^ 63) (hb : ExecFloat.Binary.toNatBits (d64 w) = w) {x : Binary64} (hx : Pos64 x) :
    (ExecFloat.Binary.toNatBits x < w → val x ≤ q) ∧ (w ≤ ExecFloat.Binary.toNatBits x → (q : ℝ) ≤ val x) := by
  obtain ⟨f, v⟩ := of_decodes h
  have p := word_pos hx.1 hx.2
  rw [← v]
  refine ⟨fun i => not_lt.1 fun j => ?_, fun i => not_lt.1 fun j => ?_⟩
  · have := word_lt_of_val f hx.1 (by change ExecFloat.Binary.toNatBits (d64 w) < _; rw [hb]; exact hw) (by omega) j
    change ExecFloat.Binary.toNatBits (d64 w) < _ at this; omega
  · have := word_lt_of_val hx.1 f (by omega) (by change ExecFloat.Binary.toNatBits (d64 w) < _; rw [hb]; exact hw) j
    change _ < ExecFloat.Binary.toNatBits (d64 w) at this; omega

private theorem t460 {x : Binary64} (hx : Pos64 x) : (ExecFloat.Binary.toNatBits x < w2m460.toNat → val x ≤ 1 / 2 ^ 460) ∧ (w2m460.toNat ≤ ExecFloat.Binary.toNatBits x → 1 / 2 ^ 460 ≤ val x) := by
  have := wT (w := w2m460.toNat) (q := 1 / 2 ^ 460) (by decide +kernel) (by decide) (by decide +kernel) hx; push_cast at this; exact this

private theorem t498 {x : Binary64} (hx : Pos64 x) : (ExecFloat.Binary.toNatBits x < w2p498.toNat + 1 → val x ≤ 2 ^ 498) ∧ (w2p498.toNat + 1 ≤ ExecFloat.Binary.toNatBits x → 2 ^ 498 < val x) := by
  have h := wT (w := w2p498.toNat) (q := 2 ^ 498) (by decide +kernel) (by decide) (by decide +kernel) hx
  have h' := wT (w := w2p498.toNat + 1) (q := 2 ^ 498 + 2 ^ 446) (by decide +kernel) (by decide) (by decide +kernel) hx
  push_cast at h h'
  refine ⟨fun i => ?_, fun i => lt_of_lt_of_le (by norm_num) (h'.2 i)⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 i with i | i
  · exact h.1 i
  · obtain ⟨f, v⟩ := of_decodes (w := w2p498.toNat) (q := 2 ^ 498) (by decide +kernel)
    push_cast at v
    rw [← v]
    exact not_lt.1 fun j => by
      have := word_lt_of_val f hx.1 (by decide +kernel) (by rw [i]; decide) j
      rw [i] at this
      exact absurd this (by decide +kernel)

private theorem t3 {x : Binary64} (hx : Pos64 x) : (ExecFloat.Binary.toNatBits x < (0x4008000000000000#64).toNat → val x ≤ 3) ∧ ((0x4008000000000000#64).toNat ≤ ExecFloat.Binary.toNatBits x → 3 ≤ val x) := by
  have := wT (w := (0x4008000000000000#64).toNat) (q := 3) (by decide +kernel) (by decide) (by decide +kernel) hx; push_cast at this; exact this

private theorem t770 {x : Binary64} (hx : Pos64 x) : (ExecFloat.Binary.toNatBits x < (0x0fd0000000000000#64).toNat → val x ≤ 1 / 2 ^ 770) ∧ ((0x0fd0000000000000#64).toNat ≤ ExecFloat.Binary.toNatBits x → 1 / 2 ^ 770 ≤ val x) := by
  have := wT (w := (0x0fd0000000000000#64).toNat) (q := 1 / 2 ^ 770) (by decide +kernel) (by decide) (by decide +kernel) hx; push_cast at this; exact this

/-- The least positive double. -/
theorem val_min {x : Binary64} (hx : Pos64 x) : 1 / 2 ^ 1074 ≤ val x := by
  obtain ⟨m, e, h1, -, h3⟩ := onGrid_val hx.1
  have p := hx.2
  rw [h1] at p ⊢
  have P : (0 : ℝ) < 2 ^ e := by positivity
  have m1 : (1 : ℝ) ≤ m := by
    have : (0 : ℝ) < m := by by_contra h; exact absurd p (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) P.le))
    exact_mod_cast (Int.add_one_le_iff.2 (by exact_mod_cast this) : (0 : ℤ) + 1 ≤ m)
  have := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) h3
  rw [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div] at this
  exact this.trans (le_mul_of_one_le_left P.le m1)

private theorem word_inj {a x : Binary64} (ha : Pos64 a) (hx : Pos64 x) (h : val x = val a) : ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits a := by
  have p := word_pos hx.1 hx.2
  have q := word_pos ha.1 ha.2
  rw [val_eq_wordVal hx.1 (by omega), val_eq_wordVal ha.1 (by omega)] at h
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) (ExecFloat.Binary.toNatBits a) with i | i | i
  · exact absurd h (wordVal_lt i).ne
  · exact i
  · exact absurd h (wordVal_lt i).ne'

/-! ## Outside the range -/

/-- `x - a·ln x ≥ 744` for `a ≤ 1` and `x ≥ 1500`. -/
private theorem W_1500 {a x : ℝ} (a1 : a ≤ 1) (hx : 1500 ≤ x) : 744 ≤ x - a * Real.log x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x / 2 by linarith only [hx])
  rw [Real.log_div (by linarith only [hx]) (by norm_num)] at h
  have l := mul_le_mul_of_nonneg_right a1 (Real.log_nonneg (by linarith only [hx] : 1 ≤ x))
  linarith only [h, l, hx, Real.log_two_lt_d9]

/-- `P` or `Q` is negligible. -/
private theorem pq_le {a x : Binary64} (ha : Pos64 a) (hx : Pos64 x) (h : 2 ^ 498 < val a ∨ 2 ^ 498 < val x ∨ 3 ≤ val a ∧ val x ≤ 1 / 2 ^ 460) :
    (val a < val x → igammac (val a) (val x) ≤ 1 / 2 ^ 1071) ∧ (val x < val a → igamma (val a) (val x) ≤ 1 / 2 ^ 1071) := by
  have W : val x ≠ val a → 1 ≤ val a → 744 ≤ val a * phi (val x / val a) := fun hne a1 => by
    rcases h with h | h | h
    · exact W_wide (onGrid_val ha.1) (onGrid_val hx.1) a1 hx.2 (.inl h) hne
    · exact W_wide (onGrid_val ha.1) (onGrid_val hx.1) a1 hx.2 (.inr h) hne
    · exact W_tiny h.1 hx.2 h.2
  constructor
  · intro l
    rcases le_total 1 (val a) with a1 | a1
    · have w := W l.ne' a1
      have := Q_le_exp a1 l (by linarith only [w])
      linarith only [this, exp_744 w, Real.exp_pos (-(val a * phi (val x / val a)))]
    · have x5 : 1500 ≤ val x := by
        rcases h with h | h | h
        · exact absurd (h.trans_le a1) (by norm_num)
        · exact le_trans (by norm_num) h.le
        · linarith only [h.1, a1]
      have w := W_1500 a1 x5
      have q := Q_small ha.2 a1 (by linarith only [x5])
      have X := Real.exp_pos (-(val x - val a * Real.log (val x)))
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a1 (by norm_num : (0 : ℝ) ≤ 272 / 100)) X.le
      linarith only [q, this, exp_744 w, X]
  · intro l
    have a1 : 1 ≤ val a := by
      rcases h with h | h | h
      · exact le_trans (by norm_num) h.le
      · exact le_trans (by norm_num) (h.trans l).le
      · linarith only [h.1]
    have w := W l.ne a1
    have := P_le_exp a1 hx.2 l (by linarith only [w])
    linarith only [this, exp_744 w, Real.exp_pos (-(val a * phi (val x / val a)))]

/-- 0 or 1 there. -/
private theorem far_ok (c : Bool) {a x : Binary64} (ha : Pos64 a) (hx : Pos64 x) (h : 2 ^ 498 < val a ∨ 2 ^ 498 < val x ∨ 3 ≤ val a ∧ val x ≤ 1 / 2 ^ 460) :
    (val a < val x → Close64 (if c then d64 0 else one) (pqR c (val a) (val x)) 3) ∧ (val x < val a → Close64 (if c then one else d64 0) (pqR c (val a) (val x)) 3) := by
  obtain ⟨h1, h2⟩ := pq_le ha hx h
  constructor
  · intro l
    have := far_pick (gt := true) (c := c) (igammac_pos ha.2 hx.2.le).le (h1 l)
    cases c <;> exact this
  · intro l
    have := far_pick (gt := false) (c := c) (igamma_pos ha.2 hx.2).le (h2 l)
    cases c <;> exact this

private theorem half_ok (c : Bool) {a : ℝ} (h : 2 ^ 498 < a) : Close64 (d64 4602678819172646912) (pqR c a a) 3 := by
  obtain ⟨f, v⟩ := of_decodes (w := 4602678819172646912) (q := 1 / 2) (by decide +kernel)
  have k := abs_le.1 (half_near h.le)
  have g : |1 / 2 - pqR c a a| ≤ 1 / 2 ^ 58 ∧ 1 / 4 ≤ pqR c a a := by
    have n : (1 : ℝ) / 2 ^ 58 ≤ 1 / 8 := by norm_num
    cases c
    · have e : pqR false a a = 1 - igammac a a := by unfold pqR igammac; simp
      rw [e, abs_le]; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith only [k.1, k.2, n]
    · have e : pqR true a a = igammac a a := by unfold pqR; simp
      rw [e, abs_le]; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith only [k.1, k.2, n]
  refine .inl ⟨f, ?_⟩
  change |val (ExecFloat.Binary.ofNatBits 4602678819172646912 : Binary64) - _| ≤ _
  rw [v]; push_cast
  refine g.1.trans ?_
  have u := ulp_ge (pqR c a a)
  rw [abs_of_nonneg (by linarith only [g.2])] at u
  have := mul_le_mul_of_nonneg_left g.2 (by positivity : (0 : ℝ) ≤ 2 ^ (-53 : ℤ))
  norm_num at this u ⊢
  linarith only [this, u]

/-! ## A tiny `a` -/

private theorem one_ok {a x : ℝ} (a0 : 0 < a) (a1 : a ≤ 1 / 2 ^ 460) (hx : 1 / 2 ^ 1074 ≤ x) : Close64 one (igamma a x) 3 := by
  have q := Q_tiny a0 (a1.trans (by norm_num)) (le_trans (by norm_num) hx)
  have q0 := igammac_pos a0 (le_trans (by positivity) hx)
  have q1 : igammac a x ≤ 1 / 2 ^ 440 := by
    have : (746 : ℝ) * (1 / 2 ^ 460) ≤ 1 / 2 ^ 440 := by norm_num
    linarith only [this, q, a1]
  have e : igamma a x = 1 - igammac a x := by unfold igammac; ring
  refine .inl ⟨one_val.1, ?_⟩
  rw [one_val.2, e, sub_sub_cancel, abs_of_pos q0]
  have u := ulp_ge (1 - igammac a x)
  have n : (1 : ℝ) / 2 ^ 440 ≤ 1 / 2 ^ 53 * (1 / 2) := by norm_num
  have n2 : (1 : ℝ) / 2 ^ 440 ≤ 1 / 2 := by norm_num
  rw [abs_of_nonneg (by linarith only [q1, n2])] at u
  have := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - igammac a x by linarith only [q1, n2]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
  norm_num at this u n q1 ⊢
  linarith only [this, u, n, q1]

/-- **`Q` for a tiny `a`**, from `a' = a·2^k`. -/
private theorem tiny_ok (b : Bool) {K : Ker64} (hK : ChKerGood K) {D : SC} {R : Rows} (HR : R.Small b D) {a a' x xN s : Binary64} {off k : ℕ} (k1 : 310 ≤ k) (k2 : k ≤ 620)
    (ha : Pos64 a) (fa' : Fin64 a') (va : val a' = val a * 2 ^ k) (lo : 1 / 2 ^ 460 ≤ val a') (hi : val a' ≤ 1 / 2 ^ 150) (fs : Fin64 s) (vs : val s = 1 / 2 ^ k)
    (hx : Pos64 x) (x2 : val x ≤ 2 ^ 498) (fN : Fin64 xN) (hN : val xN = val x * 2 ^ off) (n1 : 1 / 2 ^ 500 ≤ val xN) (n2 : val xN ≤ 2 ^ 498) (ho : off ≤ 600) :
    Close64 (kerF b K R true a' x xN (BitVec.ofNat 64 off) * s) (pqR true (val a) (val x)) 3 := by
  have a0 := ha.2
  have P : (0 : ℝ) < 2 ^ k := by positivity
  have k3 : (1 : ℝ) / 2 ^ k ≤ 1 / 2 ^ 310 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two k1)
  have ae : val a = val a' * (1 / 2 ^ k) := by rw [va]; field_simp
  have x0 := val_min hx
  have a1' : val a' < 1 := hi.trans_lt (by norm_num)
  have hi' : val a ≤ 1 / 2 ^ 150 := by
    have := le_mul_of_one_le_right a0.le (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ k); linarith only [this, va, hi]
  have ap : 0 < val a' := lt_of_lt_of_le (by positivity) lo
  obtain ⟨h1, h2⟩ := ker_small b hK HR true fa' hx.1 fN lo a1' x0 x2 hN n1 n2 ho
  have h2 := h2 rfl hi
  generalize kerF b K R true a' x xN (BitVec.ofNat 64 off) = v at *
  change Close64 v (igammac (val a') (val x)) 3 at h1
  change Close64 _ (igammac (val a) (val x)) 3
  have Q0 := igammac_pos a0 hx.2.le
  have Q0' := igammac_pos ap hx.2.le
  rcases le_total (val x) 1500 with x5 | x5
  · have r1 := Q_ratio a0 hi' ap hi (le_trans (by norm_num) x0) x5
    have r2 := Q_ratio ap hi a0 hi' (le_trans (by norm_num) x0) x5
    rw [va] at r1 r2
    rw [← va] at r1 r2
    have V0 : 0 < igammac (val a) (val x) * 2 ^ k := mul_pos Q0 P
    have q1 : igammac (val a) (val x) * 2 ^ k ≤ (1 + 1 / 2 ^ 130) * igammac (val a') (val x) := by
      refine le_of_mul_le_mul_left ?_ a0
      rw [va] at r1 ⊢; rw [← va] at r1 ⊢
      rw [show val a * (igammac (val a) (val x) * 2 ^ k) = igammac (val a) (val x) * val a' by rw [va]; ring]
      linarith only [r1]
    have q2 : igammac (val a') (val x) ≤ (1 + 1 / 2 ^ 130) * (igammac (val a) (val x) * 2 ^ k) := by
      refine le_of_mul_le_mul_left ?_ a0
      rw [show val a * ((1 + 1 / 2 ^ 130) * (igammac (val a) (val x) * 2 ^ k)) = (1 + 1 / 2 ^ 130) * (val a' * igammac (val a) (val x)) by rw [va]; ring]
      linarith only [r2]
    have V1 : igammac (val a) (val x) * 2 ^ k ≤ 1 := by
      have t := Q_tiny a0 (hi'.trans (by norm_num)) (le_trans (by norm_num) x0)
      have := mul_le_mul_of_nonneg_right t P.le
      have n : (746 : ℝ) * (1 / 2 ^ 150) ≤ 1 := by norm_num
      linarith only [this, va, hi, n]
    have w : |igammac (val a) (val x) * 2 ^ k - igammac (val a') (val x)| ≤ 1 / 2 ^ 129 * igammac (val a') (val x) := by
      have m := mul_le_mul_of_nonneg_left q1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 130)
      have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 130 * (1 + 1 / 2 ^ 130) ≤ 1 / 2 ^ 129) Q0'.le
      have n' := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 130 ≤ 1 / 2 ^ 129) Q0'.le
      rw [abs_le]; constructor <;> linarith only [q1, q2, m, n, n']
    obtain ⟨c1, c2⟩ := h2 _ V0 V1 w
    have := back_near k2 k1 fs vs V0 V1 c1 c2
    rwa [show igammac (val a) (val x) * 2 ^ k * (1 / 2 ^ k) = igammac (val a) (val x) by field_simp] at this
  · -- 0
    have small : ∀ {y : ℝ}, 0 < y → y ≤ 1 / 2 ^ 150 → igammac y (val x) ≤ 1 / 2 ^ 1073 := fun {y} y0 y1 => by
      have q := Q_small y0 (y1.trans (by norm_num)) (by linarith only [x5] : 1 ≤ val x)
      have e := exp_744 (W_1500 (y1.trans (by norm_num)) x5)
      have X := Real.exp_pos (-(val x - y * Real.log (val x)))
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left y1 (by norm_num : (0 : ℝ) ≤ 272 / 100)) X.le
      have n := mul_le_mul_of_nonneg_right (by norm_num : (272 : ℝ) / 100 * (1 / 2 ^ 150) ≤ 1 / 4 * 3) X.le
      have m : (1 : ℝ) / 4 * (1 / 2 ^ 1071) = 1 / 2 ^ 1073 := by norm_num
      linarith only [q, this, n, e, m]
    have q := small ap hi
    have u : (2 : ℝ) ^ (3 : ℤ) * ulp (igammac (val a') (val x)) ≤ 1 / 2 ^ 1071 := by
      have := ulp_le_of_lt (E := -1021) Q0'.ne' le_rfl (by
        rw [abs_of_pos Q0', show (-1021 : ℤ) = -((1021 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
        exact q.trans_lt (by norm_num))
      rw [show (-1021 - 53 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div] at this
      exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (by norm_num)
    have fv : Fin64 v ∧ |val v| ≤ 1 / 2 ^ 1000 := by
      have n : (1 : ℝ) / 2 ^ 1071 + 1 / 2 ^ 1073 ≤ 1 / 2 ^ 1000 := by norm_num
      rcases h1 with ⟨f, h⟩ | ⟨-, h⟩
      · have h := abs_le.1 (h.trans u)
        refine ⟨f, ?_⟩
        rw [abs_le]; constructor <;> linarith only [h.1, h.2, q, Q0', n]
      · exfalso
        rw [abs_of_pos Q0'] at h
        have m : (4 : ℝ) ≤ max64 := by rw [max64_def]; norm_num
        linarith only [h, u, q, m, (by norm_num : (1 : ℝ) / 2 ^ 1071 + 1 / 2 ^ 1073 ≤ 1)]
    have p : |val v * val s| ≤ 1 / 2 ^ 1074 := by
      rw [abs_mul, vs, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ k)]
      exact (mul_le_mul fv.2 k3 (by positivity) (by positivity)).trans (by norm_num)
    obtain ⟨f, w, -⟩ := op_mul fv.1 fs (p.trans (by norm_num))
    have p := abs_le.1 p
    have g := onGrid_pow 1074 le_rfl
    have g' : OnGrid (-(1 / 2 ^ 1074)) := onGrid_neg g
    have w1 := rn_le g p.2
    have w2 := rn_ge g' p.1
    rw [← w] at w1 w2
    have q := small a0 hi'
    refine .inl ⟨f, le_trans (abs_le.2 ⟨?_, ?_⟩) (show (1 : ℝ) / 2 ^ 1071 ≤ _ from ?_)⟩
    · linarith only [w2, q, (by norm_num : (1 : ℝ) / 2 ^ 1074 + 1 / 2 ^ 1073 ≤ 1 / 2 ^ 1071)]
    · linarith only [w1, Q0, (by norm_num : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 1071)]
    · obtain ⟨c, hc, e, -⟩ := ulp_spec (igammac (val a) (val x))
      rw [e]
      have := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hc
      rw [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div] at this
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left this (by positivity))

/-! ## The whole of it -/

private theorem sc_val {w : ℕ} {k : ℕ} (h : decodes w (2 ^ k) = true) : Fin64 (d64 w) ∧ val (d64 w) = 2 ^ k := by
  have := of_decodes h; push_cast at this; exact this

private theorem si_val {w : ℕ} {k : ℕ} (h : decodes w (1 / 2 ^ k) = true) : Fin64 (d64 w) ∧ val (d64 w) = 1 / 2 ^ k := by
  have := of_decodes h; push_cast at this; exact this

theorem okW_iff (u v : BitVec 64) : okW u v = true ↔
    (w2m460.toNat ≤ u.toNat ∧ u.toNat < w2p498.toNat + 1) ∧ w2m460.toNat ≤ v.toNat ∧ v.toNat < w2p498.toNat + 1 := by
  have key : ∀ w : BitVec 64, (w - w2m460).toNat < (0x3be0000000000001#64).toNat ↔ w2m460.toNat ≤ w.toNat ∧ w.toNat < w2p498.toNat + 1 := fun w => by
    have := w.isLt
    rw [BitVec.toNat_sub, show w2m460.toNat = 0x2330000000000000 from rfl, show w2p498.toNat = 0x5f10000000000000 from rfl, show (0x3be0000000000001#64).toNat = 0x3be0000000000001 from rfl]
    omega
  unfold okW
  by_cases h : (u - w2m460).toNat < (0x3be0000000000001#64).toNat
  · rw [ite_eq_left h, decide_eq_true_eq, ← key, ← key]; exact ⟨fun k => ⟨h, k⟩, fun k => k.2⟩
  · rw [ite_eq_right h, ← key]; exact ⟨fun k => absurd k Bool.false_ne_true, fun k => absurd k.1 h⟩

/-- **`P` and `Q` on finite positive arguments.** -/
theorem pqF_pos (b : Bool) {K : Ker64} (hK : ChKerGood K) {D : SC} {R : Rows} (HB : R.Big b K) (HR : R.Small b D) (c : Bool) {a x : Binary64} (ha : Pos64 a) (hx : Pos64 x) :
    Close64 (pqF b K R c a x) (pqR c (val a) (val x)) 3 := by
  have pa := word_pos ha.1 ha.2
  have px := word_pos hx.1 hx.2
  have a0 := val_min ha
  have x0 := val_min hx
  have ea := sp64_bits a
  have ex := sp64_bits x
  have inj : bits64 a = bits64 x → ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits a := fun h => by rw [← ea, ← ex, h]
  have ne' : ∀ y : Binary64, Pos64 y → bits64 y ≠ 0x8000000000000000#64 ∧ bits64 y ≠ 0#64 := fun y hy => by
    have p := word_pos hy.1 hy.2
    constructor <;> intro h <;> have := congrArg BitVec.toNat h <;> rw [sp64_bits] at this <;> simp at this <;> omega
  -- in the range
  have inr : 1 / 2 ^ 460 ≤ val a → val a ≤ 2 ^ 498 → 1 / 2 ^ 460 ≤ val x → val x ≤ 2 ^ 498 → Close64 (kerF b K R c a x x 0#64) (pqR c (val a) (val x)) 3 := fun h1 h2 h3 h4 =>
    ker_any b hK HB HR c (off := 0) ha.1 hx.1 hx.1 h1 h2 x0 h4 (by rw [pow_zero, mul_one]) (le_trans (by norm_num) h3) h4 (by norm_num) (.inl h3)
  unfold pqF
  by_cases ok : okW (bits64 a) (bits64 x) = true
  · rw [ite_eq_left ok]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (okW_iff _ _).1 ok
    rw [ea] at h1 h2; rw [ex] at h3 h4
    exact inr ((t460 ha).2 h1) ((t498 ha).1 h2) ((t460 hx).2 h3) ((t498 hx).1 h4)
  rw [ite_eq_right ok]
  clear ok
  unfold coldF magW
  simp only [(ne' a ha).1, (ne' x hx).1, (ne' a ha).2, (ne' x hx).2, ite_false]
  have i1 : ¬ wInf.toNat < (bits64 a).toNat := by rw [ea, show wInf.toNat = 0x7ff0000000000000 from rfl]; omega
  have i2 : ¬ wInf.toNat < (bits64 x).toNat := by rw [ex, show wInf.toNat = 0x7ff0000000000000 from rfl]; omega
  have i3 : ¬ bits64 a = wInf := fun h => by have := congrArg BitVec.toNat h; rw [ea, show wInf.toNat = 0x7ff0000000000000 from rfl] at this; omega
  simp only [i1, i2, i3, ite_false, decide_false, ite_self, Bool.false_eq_true]
  rw [ea, ex]
  by_cases big : w2p498.toNat < ExecFloat.Binary.toNatBits a ∨ w2p498.toNat < ExecFloat.Binary.toNatBits x
  · -- beyond `2^498`
    rw [ite_eq_left (by by_cases h : w2p498.toNat < ExecFloat.Binary.toNatBits a <;> simp [h, big.resolve_left])]
    have big' : 2 ^ 498 < val a ∨ 2 ^ 498 < val x := big.imp (fun h => (t498 ha).2 h) fun h => (t498 hx).2 h
    by_cases e : bits64 a = bits64 x
    · rw [ite_eq_left e]
      have v : val x = val a := by
        rw [val_eq_wordVal hx.1 (by omega), val_eq_wordVal ha.1 (by omega), inj e]
      rw [v] at big' ⊢
      exact half_ok c (big'.elim id id)
    rw [ite_eq_right e]
    have ne : val x ≠ val a := fun h => e (by apply BitVec.eq_of_toNat_eq; rw [ea, ex, word_inj ha hx h])
    have F := far_ok c ha hx (big'.imp_right .inl)
    by_cases l : ExecFloat.Binary.toNatBits x < ExecFloat.Binary.toNatBits a
    · have l' : val x < val a := by
        rw [val_eq_wordVal hx.1 (by omega), val_eq_wordVal ha.1 (by omega)]; exact wordVal_lt l
      have := F.2 l'
      cases c <;> simpa [l] using this
    · have l' : val a < val x := lt_of_le_of_ne (not_lt.1 fun j => l (word_lt_of_val hx.1 ha.1 (by omega) (by omega) j)) ne.symm
      have := F.1 l'
      cases c <;> simpa [l] using this
  have big1 := (not_or.1 big).1
  have big2 := (not_or.1 big).2
  rw [ite_eq_right (by simp [big1, big2])]
  have a2 := (t498 ha).1 (by omega)
  have x2 := (t498 hx).1 (by omega)
  -- the scaled `x`
  have key : ∀ (t : Bool), t = decide (ExecFloat.Binary.toNatBits x < w2m460.toNat) → ∃ off : ℕ, (if t = true then 600#64 else 0#64) = BitVec.ofNat 64 off ∧ off ≤ 600 ∧
      Fin64 (if t = true then x * d64 0x6570000000000000 else x) ∧ val (if t = true then x * d64 0x6570000000000000 else x) = val x * 2 ^ off ∧
      1 / 2 ^ 500 ≤ val x * 2 ^ off ∧ val x * 2 ^ off ≤ 2 ^ 498 := fun t ht => by
    by_cases h : ExecFloat.Binary.toNatBits x < w2m460.toNat
    · rw [decide_eq_true h] at ht; subst ht
      have x1 := (t460 hx).1 h
      have P : (0 : ℝ) < 2 ^ 600 := by positivity
      have up := mul_le_mul_of_nonneg_right x1 P.le
      have lw := mul_le_mul_of_nonneg_right x0 P.le
      obtain ⟨fs, vs⟩ := sc_val (w := 0x6570000000000000) (k := 600) (by decide +kernel)
      obtain ⟨f, v⟩ := mul_pow_val hx.1 fs vs (by rw [abs_of_pos (mul_pos hx.2 P)]; exact up.trans (by norm_num))
      exact ⟨600, rfl, le_rfl, f, v, le_trans (by norm_num) lw, up.trans (by norm_num)⟩
    · rw [decide_eq_false h] at ht; subst ht
      have x1 := (t460 hx).2 (not_lt.1 h)
      refine ⟨0, rfl, by norm_num, hx.1, by simp, ?_, ?_⟩ <;> rw [pow_zero, mul_one]
      exacts [le_trans (by norm_num) x1, x2]
  by_cases tb : (if decide (ExecFloat.Binary.toNatBits x < w2m460.toNat) = true then decide ((0x4008000000000000#64).toNat ≤ ExecFloat.Binary.toNatBits a) else false) = true
  · rw [ite_eq_left tb]
    have h : ExecFloat.Binary.toNatBits x < w2m460.toNat ∧ (0x4008000000000000#64).toNat ≤ ExecFloat.Binary.toNatBits a := by
      split_ifs at tb with h
      exact ⟨of_decide_eq_true h, of_decide_eq_true tb⟩
    have h1 := (t460 hx).1 h.1
    have h3 := (t3 ha).2 h.2
    exact (far_ok c ha hx (.inr (.inr ⟨h3, h1⟩))).2 (lt_of_le_of_lt h1 (lt_of_lt_of_le (by norm_num) h3))
  rw [ite_eq_right tb]
  have h3 : 1 / 2 ^ 460 ≤ val x ∨ val a ≤ 3 := by
    by_cases h : ExecFloat.Binary.toNatBits x < w2m460.toNat
    · rw [ite_eq_left (decide_eq_true h)] at tb
      exact .inr ((t3 ha).1 (not_le.1 fun j => tb (decide_eq_true j)))
    · exact .inl ((t460 hx).2 (not_lt.1 h))
  clear tb
  obtain ⟨off, e1, e2, e3, e4, e5, e6⟩ := key _ rfl
  rw [e1]
  generalize (if decide (ExecFloat.Binary.toNatBits x < w2m460.toNat) = true then x * d64 0x6570000000000000 else x) = xN at *
  rw [← e4] at e5 e6
  by_cases ta : ExecFloat.Binary.toNatBits a < w2m460.toNat
  · rw [ite_eq_left ta]
    have a1 := (t460 ha).1 ta
    cases c
    · simp only [Bool.false_eq_true, ite_false]
      exact one_ok ha.2 a1 x0
    simp only [ite_true]
    by_cases tp : ExecFloat.Binary.toNatBits a < (0x0fd0000000000000#64).toNat
    · simp only [tp, decide_true, ite_true]
      have a3 := (t770 ha).1 tp
      have P : (0 : ℝ) < 2 ^ 620 := by positivity
      have up := mul_le_mul_of_nonneg_right a3 P.le
      have lw := mul_le_mul_of_nonneg_right a0 P.le
      obtain ⟨fs, vs⟩ := sc_val (w := 0x66b0000000000000) (k := 620) (by decide +kernel)
      obtain ⟨fi, vi⟩ := si_val (w := 0x1930000000000000) (k := 620) (by decide +kernel)
      obtain ⟨f, v⟩ := mul_pow_val ha.1 fs vs (by rw [abs_of_pos (mul_pos ha.2 P)]; exact up.trans (by norm_num))
      exact tiny_ok b hK HR (by norm_num) (by norm_num) ha f v (by rw [v]; exact le_trans (by norm_num) lw) (by rw [v]; exact up.trans (by norm_num)) fi vi hx x2 e3 e4 e5 e6 e2
    · simp only [tp, decide_false, Bool.false_eq_true, ite_false]
      have a3 := (t770 ha).2 (not_lt.1 tp)
      have P : (0 : ℝ) < 2 ^ 310 := by positivity
      have up := mul_le_mul_of_nonneg_right a1 P.le
      have lw := mul_le_mul_of_nonneg_right a3 P.le
      obtain ⟨fs, vs⟩ := sc_val (w := 0x5350000000000000) (k := 310) (by decide +kernel)
      obtain ⟨fi, vi⟩ := si_val (w := 0x2c90000000000000) (k := 310) (by decide +kernel)
      obtain ⟨f, v⟩ := mul_pow_val ha.1 fs vs (by rw [abs_of_pos (mul_pos ha.2 P)]; exact up.trans (by norm_num))
      exact tiny_ok b hK HR (by norm_num) (by norm_num) ha f v (by rw [v]; exact le_trans (by norm_num) lw) (by rw [v]; exact up.trans (by norm_num)) fi vi hx x2 e3 e4 e5 e6 e2
  · rw [ite_eq_right ta]
    exact ker_any b hK HB HR c ha.1 hx.1 e3 ((t460 ha).2 (not_lt.1 ta)) a2 x0 x2 e4 e5 e6 e2 h3

end Mathri.Special.GammaInc.F64
