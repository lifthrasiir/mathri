/-
**The ends of `asinpi_in` for `4·2^-1074 ≤ |x| < 2^-1021`** (`Mathri.Atanpi.subSlowF`) enclose, without an axiom.
-/
module

public import Mathri.Atanpi.F64.IN.SubFn
public import Mathri.Atanpi.Spec
public import Mathri.F64.Directed
import Mathri.Atanpi.F64.AnyMode.RowTinySpec
import Mathri.F64.EndsX
import Mathri.F64.EndsZ
import Mathri.F64.Exact
import Mathri.F64.Interval
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Pow.F64.SelKer

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.Atanpi.F64.AnyMode.RowTiny

set_option exponentiation.threshold 2000

private theorem g474 : (0 : ℝ) < 2 ^ (-474 : ℤ) ∧ (2 : ℝ) ^ (-474 : ℤ) ≤ 1 / 2 ^ 60 := by
  refine ⟨by positivity, ?_⟩
  rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- An integer next to a real below `2^53 - 1`. -/
private theorem int_lt {z : ℝ} {N : ℤ} (h : |z - N| ≤ 1 / 2) (hz : |z| ≤ 2 ^ 53 - 2) : |N| < 2 ^ 53 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨h3, h4⟩ := abs_le.1 hz
  have e1 : (N : ℝ) < ((2 ^ 53 : ℤ) : ℝ) := by push_cast; linarith only [h1, h4]
  have e2 : ((-2 ^ 53 : ℤ) : ℝ) < (N : ℝ) := by push_cast; linarith only [h2, h3]
  exact abs_lt.2 ⟨Int.cast_lt.1 e2, Int.cast_lt.1 e1⟩

private theorem int_range {t : ℝ} {N : ℤ} (h : |t - N| ≤ 1 / 2) (t0 : 1 ≤ t) (t1 : t ≤ 2 ^ 52 - 2) :
    0 < N ∧ N < 2 ^ 52 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have e1 : (N : ℝ) < ((2 ^ 52 : ℤ) : ℝ) := by push_cast; linarith only [h1, t1]
  have e2 : ((0 : ℤ) : ℝ) < (N : ℝ) := by push_cast; linarith only [h2, t0]
  exact ⟨Int.cast_lt.1 e2, Int.cast_lt.1 e1⟩

/-- `y = ±(2^52 + k)·2^-474`, `k` a nearest integer to `c·w`. -/
private theorem y_spec {x : Binary64} (h4 : 4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53) :
    ∃ k : ℕ, 1 ≤ k ∧ k < 2 ^ 52 ∧
      |(5734161139222659 : ℝ) / 2 ^ 54 * (ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) - k| ≤ 1 / 2 ∧
      val (subIY x) = sg (decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x)) * ((2 ^ 52 + k : ℕ) : ℝ) *
        2 ^ (-474 : ℤ) := by
  have v := sub_val .nearest hw vC (by norm_num) (by norm_num)
  change val (subIY x) = _ at v
  obtain ⟨g0, -⟩ := g474
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 63
  generalize decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x) = s at *
  have w0 : (4 : ℝ) ≤ w := by exact_mod_cast h4
  have w1 : (w : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hw.le
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 5734161139222659 / 2 ^ 54 * w := ⟨_, rfl⟩
  rw [← ht] at v ⊢
  have t0 : 1 ≤ t := by rw [ht]; norm_num; linarith only [w0]
  have t1 : t ≤ 2 ^ 52 - 2 := by
    have := mul_le_mul_of_nonneg_left w1 (show (0 : ℝ) ≤ 5734161139222659 / 2 ^ 54 by positivity)
    rw [ht]; norm_num at this ⊢; linarith only [this]
  have a1 : |(sg s : ℝ)| = 1 := by cases s <;> simp [sg]
  have ss : (sg s : ℝ) * sg s = 1 := by cases s <;> simp [sg]
  have ssz : sg s * sg s = 1 := by cases s <;> simp [sg]
  have pz : (0 : ℝ) < 2 ^ 52 + t := by positivity
  rw [round_step .nearest (cexp_B (by rw [abs_mul, a1, one_mul, abs_of_pos pz]; linarith only [t0])
    (by rw [abs_mul, a1, one_mul, abs_of_pos pz]; linarith only [t1]))] at v
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = roundingFunction .nearest ((sg s : ℝ) * (2 ^ 52 + t)) := ⟨_, rfl⟩
  rw [← hN] at v
  -- `N` is a nearest integer
  have e : |(N : ℝ) - sg s * (2 ^ 52 + t)| ≤ 1 / 2 := by
    have r := abs_sub_round ((sg s : ℝ) * (2 ^ 52 + t))
    have hg : OnGrid (((round ((sg s : ℝ) * (2 ^ 52 + t)) : ℤ) : ℝ) * 2 ^ (-474 : ℤ)) := by
      refine onGrid_of_int _ _ ?_ (by norm_num)
      have c : |(sg s : ℝ) * (2 ^ 52 + t)| ≤ 2 ^ 53 - 2 := by
        rw [abs_mul, a1, one_mul, abs_of_pos pz]; linarith only [t1]
      exact int_lt r c
    have h := round_nearest hg ((sg s : ℝ) * (2 ^ 52 + t) * 2 ^ (-474 : ℤ))
    rw [round_step .nearest (cexp_B (by rw [abs_mul, a1, one_mul, abs_of_pos pz]; linarith only [t0])
      (by rw [abs_mul, a1, one_mul, abs_of_pos pz]; linarith only [t1])), ← hN, ← sub_mul, ← sub_mul, abs_mul,
      abs_mul] at h
    have := le_of_mul_le_mul_right h (abs_pos.2 g0.ne')
    exact this.trans (by rw [abs_sub_comm]; exact r)
  have e2 : |t - ((sg s * N - 2 ^ 52 : ℤ) : ℝ)| ≤ 1 / 2 := by
    have : t - ((sg s * N - 2 ^ 52 : ℤ) : ℝ) = -(sg s * (N - sg s * (2 ^ 52 + t))) := by
      push_cast; linear_combination (-(2 ^ 52 + t)) * ss
    rw [this, abs_neg, abs_mul, a1, one_mul]; exact e
  obtain ⟨k0, k1⟩ := int_range e2 t0 t1
  have ck : (((sg s * N - 2 ^ 52).toNat : ℕ) : ℤ) = sg s * N - 2 ^ 52 := Int.toNat_of_nonneg k0.le
  have ckr : (((sg s * N - 2 ^ 52).toNat : ℕ) : ℝ) = ((sg s * N - 2 ^ 52 : ℤ) : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) ck
    rwa [Int.cast_natCast] at this
  refine ⟨(sg s * N - 2 ^ 52).toNat, by omega, by omega, by rw [ckr]; exact e2, ?_⟩
  rw [v, Nat.cast_add, ckr]
  congr 1
  push_cast
  linear_combination (-(N : ℝ)) * ss

/-- `y`'s word less `B`'s is that of `±k·2^-1074`. -/
private theorem word_spec {y : Binary64} {s : Bool} {k : ℕ} (k1 : k < 2 ^ 52)
    (hy : val y = sg s * ((2 ^ 52 + k : ℕ) : ℝ) * 2 ^ (-474 : ℤ)) :
    Fin64 (.ofNatBits (bits64 y - wB).toNat : Binary64) ∧
      val (.ofNatBits (bits64 y - wB).toNat : Binary64) = sg s * (k : ℝ) * 2 ^ (-1074 : ℤ) := by
  have sgr : (if s = true then (-1 : ℝ) else 1) = sg s := by cases s <;> simp [sg]
  obtain ⟨-, vg⟩ := val_ofNatBits_grid s 600 (2 ^ 52 + k) (by omega) (by norm_num) (.inr (by omega))
  rw [sgr] at vg
  have ey : y = d64 ((if s = true then 2 ^ 63 else 0) + 600 * 2 ^ 52 + (2 ^ 52 + k)) := by
    refine Mathri.Pow.F64.Sel.eq_of_val (by rw [hy, vg]; norm_num) ?_
    rw [vg]
    have a : (sg s : ℝ) ≠ 0 := by cases s <;> simp [sg]
    have b : ((2 ^ 52 + k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 2 ^ 52 + k ≠ 0 by omega)
    exact mul_ne_zero (mul_ne_zero a b) (by positivity)
  have ew : (bits64 y - wB).toNat = (if s = true then 2 ^ 63 else 0) + 0 * 2 ^ 52 + k := by
    have hl : (if s = true then 2 ^ 63 else 0) + 600 * 2 ^ 52 + (2 ^ 52 + k) < 2 ^ 64 := by split_ifs <;> omega
    rw [ey, BitVec.toNat_sub, sp64_bits, toNatBits_ofNatBits_lt _ hl,
      show wB.toNat = 0x2590000000000000 from rfl]
    split_ifs <;> omega
  rw [ew]
  obtain ⟨fr, vr⟩ := val_ofNatBits_grid s 0 k (by omega) (by norm_num) (.inl rfl)
  rw [sgr, Nat.cast_zero, zero_sub] at vr
  exact ⟨fr, vr⟩

/-- A binary64 value is a multiple of `2^-1074`. -/
private theorem grid_int {z : Binary64} (fz : Fin64 z) : ∃ n : ℤ, val z = n * 2 ^ (-1074 : ℤ) := by
  obtain ⟨m, e, h, -, he⟩ := onGrid_val fz
  refine ⟨m * 2 ^ (e + 1074).toNat, ?_⟩
  rw [h]; push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2; omega

/-- Where the test passes, `y - B` is next to `asinpi x`, on the side that `r1` tells. -/
private theorem ends {x : Binary64} (h4 : 4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53) (ht : subIOK x) :
    EndsOK (.ofNatBits (bits64 (subIY x) - wB).toNat) (bits64 (subIR wC x)) (asinpiR (val x)) := by
  obtain ⟨k, k0, k1, k2, vy⟩ := y_spec h4 hw
  obtain ⟨fc, vc⟩ := word_spec k1 vy
  obtain ⟨⟨fX, vX⟩, ⟨fB, vB⟩, vx⟩ := sub_args .nearest hw
  change Fin64 (subIX x) at fX
  change val (subIX x) = _ at vX
  change Fin64 (subIB x) at fB
  change val (subIB x) = _ at vB
  obtain ⟨g0, g1⟩ := g474
  have u0 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 63
  generalize decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x) = s at *
  generalize (.ofNatBits (bits64 (subIY x) - wB).toNat : Binary64) = c at *
  have a1 : |(sg s : ℝ)| = 1 := by cases s <;> simp [sg]
  have w0 : (4 : ℝ) ≤ w := by exact_mod_cast h4
  have w1 : (w : ℝ) < 2 ^ 53 := by exact_mod_cast hw
  have kr : (k : ℝ) ≤ 2 ^ 52 := by exact_mod_cast k1.le
  have kp : (1 : ℝ) ≤ k := by exact_mod_cast k0
  have fy : Fin64 (subIY x) := fma_fin vC.1 fX fB (le_trans (by
    rw [vC.2, vX, vB, show (5734161139222659 : ℝ) / 2 ^ 54 * (sg s * w * 2 ^ (-474 : ℤ)) +
      sg s * 2 ^ 52 * 2 ^ (-474 : ℤ) = sg s * (5734161139222659 / 2 ^ 54 * w + 2 ^ 52) * 2 ^ (-474 : ℤ) by ring,
      abs_mul, abs_mul, a1, one_mul, abs_of_pos g0, abs_of_pos (by positivity)]
    have := mul_le_mul (show (5734161139222659 : ℝ) / 2 ^ 54 * w + 2 ^ 52 ≤ 2 ^ 54 by
      have := mul_le_mul_of_nonneg_left w1.le (show (0 : ℝ) ≤ 5734161139222659 / 2 ^ 54 by positivity)
      norm_num at this ⊢; linarith only [this]) g1 g0.le (by positivity)
    exact this.trans (by norm_num : _ ≤ (2 : ℝ) ^ 64)) two64_le)
  -- `B - y = -±k·2^-474`
  have ed : val (subIB x) - val (subIY x) = ((-(sg s * k) : ℤ) : ℝ) * 2 ^ (-474 : ℤ) := by
    rw [vB, vy]; push_cast; ring
  obtain ⟨fd, vd⟩ := sub_ex fB fy (by
    rw [ed]; refine onGrid_of_int _ _ ?_ (by norm_num)
    cases s <;> simp only [sg, ite_true, Bool.false_eq_true, ite_false] <;> rw [abs_lt] <;> omega) (by
    rw [ed]; push_cast
    rw [abs_mul, abs_neg, abs_mul, a1, one_mul, abs_of_pos g0, abs_of_nonneg (by positivity)]
    exact (mul_le_mul kr g1 g0.le (by positivity)).trans (by norm_num))
  rw [ed] at vd
  -- the two residuals
  have hr : ∀ {c : ℕ} {C : ℝ}, Fin64 (d64 c) ∧ val (d64 c) = C → 0 ≤ C → C ≤ 1 →
      Fin64 (subIR c x) ∧
        val (subIR c x) = Model.roundAt fmt (sg s * (C * w - k) * 2 ^ (-474 : ℤ)) := by
    intro c C hc c0 c1
    have es : val (d64 c) * val (subIX x) + val (subIB x - subIY x) = sg s * (C * w - k) * 2 ^ (-474 : ℤ) := by
      rw [hc.2, vX, vd]; push_cast; ring
    have f : Fin64 (subIR c x) := fma_fin hc.1 fX fd (le_trans (by
      rw [es, abs_mul, abs_mul, a1, one_mul, abs_of_pos g0]
      have b : |C * w - k| ≤ 2 ^ 54 := by
        have := mul_le_mul c1 w1.le (by linarith only [w0]) (by norm_num)
        have := mul_nonneg c0 (by linarith only [w0] : (0 : ℝ) ≤ w)
        rw [abs_le]; constructor <;> linarith
      exact (mul_le_mul b g1 g0.le (by positivity)).trans (by norm_num : _ ≤ (2 : ℝ) ^ 64)) two64_le)
    exact ⟨f, by rw [← es]; exact fma_val f⟩
  obtain ⟨f0, v0⟩ := hr vC0 (by norm_num) (by norm_num)
  obtain ⟨f1, v1⟩ := hr vC (by norm_num) (by norm_num)
  have pos : ∀ {z : ℝ}, 0 < Model.roundAt fmt z → 0 < z := fun {z} h => by
    by_contra hn
    have := Model.roundAt_mono fmt (not_lt.1 hn)
    rw [roundAt_of_onGrid onGrid_zero] at this; linarith only [this, h]
  have neg : ∀ {z : ℝ}, Model.roundAt fmt z < 0 → z < 0 := fun {z} h => by
    by_contra hn
    have := Model.roundAt_mono fmt (not_lt.1 hn)
    rw [roundAt_of_onGrid onGrid_zero] at this; linarith only [this, h]
  have hprod : 0 < val (subIR wC0 x) * val (subIR wC x) := by
    unfold subIOK at ht
    have small : ∀ {z : ℝ}, |z| ≤ 1 → |Model.roundAt fmt z| ≤ 1 := fun {z} h => by
      obtain ⟨b1, b2⟩ := abs_le.1 h
      have h1 := Model.roundAt_mono fmt b2
      have h2 := Model.roundAt_mono fmt b1
      rw [roundAt_of_onGrid onGrid_one] at h1
      rw [roundAt_of_onGrid (onGrid_neg onGrid_one)] at h2
      exact abs_le.2 ⟨h2, h1⟩
    have bd : ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 → |(sg s : ℝ) * (C * w - k) * 2 ^ (-474 : ℤ)| ≤ 1 := by
      intro C c0 c1
      rw [abs_mul, abs_mul, a1, one_mul, abs_of_pos g0]
      have b : |C * w - k| ≤ 2 ^ 54 := by
        have := mul_le_mul c1 w1.le (by linarith only [w0]) (by norm_num)
        have := mul_nonneg c0 (by linarith only [w0] : (0 : ℝ) ≤ w)
        rw [abs_le]; constructor <;> linarith
      exact (mul_le_mul b g1 g0.le (by positivity)).trans (by norm_num)
    have b0 : |val (subIR wC0 x)| ≤ 1 := by rw [v0]; exact small (bd (by norm_num) (by norm_num))
    have b1 : |val (subIR wC x)| ≤ 1 := by rw [v1]; exact small (bd (by norm_num) (by norm_num))
    obtain ⟨fp, vp⟩ := mul_ok f0 f1 (by
      rw [abs_mul]; exact (mul_le_mul b0 b1 (abs_nonneg _) (by norm_num)).trans (by norm_num))
    obtain ⟨fz, vz⟩ := sp64_zero64
    have := (lt_iff fz fp).1 ht
    rw [vz, vp] at this
    exact pos this
  -- `asinpi x = ±T·2^-1074`
  have X0 : 0 < (w : ℝ) * 2 ^ (-1074 : ℤ) := mul_pos (by linarith only [w0]) u0
  have X1 : (w : ℝ) * 2 ^ (-1074 : ℤ) < 1 / 2 ^ 32 := by
    have h2 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 2 ^ 90 := by
      rw [show (1 : ℝ) / 2 ^ 90 = 2 ^ (-90 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact (mul_lt_mul w1 h2 u0 (by positivity)).trans_le (by norm_num)
  obtain ⟨b1, b2⟩ := sub_between X0 X1
  obtain ⟨T, hT⟩ : ∃ T, T = asinpiR ((w : ℝ) * 2 ^ (-1074 : ℤ)) / 2 ^ (-1074 : ℤ) := ⟨_, rfl⟩
  have hTu : asinpiR ((w : ℝ) * 2 ^ (-1074 : ℤ)) = T * 2 ^ (-1074 : ℤ) := by rw [hT, div_mul_cancel₀ _ u0.ne']
  rw [hTu, ← mul_assoc] at b1 b2
  have t1 := lt_of_mul_lt_mul_right b1 u0.le
  have t2 := lt_of_mul_lt_mul_right b2 u0.le
  have hv : asinpiR (val x) = sg s * T * 2 ^ (-1074 : ℤ) := by
    rw [vx]
    cases s
    · simp only [sg, Bool.false_eq_true, ite_false, Int.cast_one, one_mul]; exact hTu
    · simp only [sg, ite_true, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      rw [← hTu]; unfold asinpiR; rw [Real.arcsin_neg, neg_div]
  -- `T - k` has the sign of both residuals, and is below 1
  rw [v0, v1] at hprod
  have near := abs_le.1 k2
  have wid : (5734161139222659 : ℝ) / 2 ^ 54 * w - 5734161139222658 / 2 ^ 54 * w ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left w1.le (show (0 : ℝ) ≤ 1 / 2 ^ 54 by positivity)
    norm_num at this ⊢; linarith only [this]
  have D : val (subIR wC x) ≠ 0 ∧ (0 < val (subIR wC x) → 0 < (sg s : ℝ) * (T - k)) ∧
      (val (subIR wC x) < 0 → (sg s : ℝ) * (T - k) < 0) ∧ |T - k| < 1 ∧ T ≠ k := by
    rw [v1]
    generalize (5734161139222659 : ℝ) / 2 ^ 54 * w = q at *
    generalize (5734161139222658 : ℝ) / 2 ^ 54 * w = p at *
    have sgn : ∀ {z : ℝ}, 0 < (sg s : ℝ) * z * 2 ^ (-474 : ℤ) → 0 < (sg s : ℝ) * z := fun h =>
      pos_of_mul_pos_left h g0.le
    have sgn' : ∀ {z : ℝ}, (sg s : ℝ) * z * 2 ^ (-474 : ℤ) < 0 → (sg s : ℝ) * z < 0 := fun h => by
      by_contra hn; exact absurd (mul_nonneg (not_lt.1 hn) g0.le) (not_le.2 h)
    rcases lt_or_gt_of_ne (show Model.roundAt fmt (sg s * (q - k) * 2 ^ (-474 : ℤ)) ≠ 0 from fun h => by
      rw [h, mul_zero] at hprod; exact lt_irrefl _ hprod) with h | h
    · have h0 : Model.roundAt fmt (sg s * (p - k) * 2 ^ (-474 : ℤ)) < 0 := by
        by_contra hn
        exact absurd (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hn) h.le) (not_le.2 hprod)
      have e1 := sgn' (neg h)
      have e0 := sgn' (neg h0)
      refine ⟨h.ne, fun c => absurd c (not_lt.2 h.le), fun _ => ?_, ?_, ?_⟩ <;> cases s <;>
        simp only [sg, Bool.false_eq_true, ite_false, ite_true, Int.cast_one, Int.cast_neg, one_mul, neg_mul] at e0 e1 ⊢
      · linarith only [t2, e1]
      · linarith only [t1, e0]
      · rw [abs_lt]; constructor <;> linarith only [t1, t2, near.1, near.2, wid]
      · rw [abs_lt]; constructor <;> linarith only [t1, t2, near.1, near.2, wid]
      · exact fun c => by linarith only [t2, e1, c]
      · exact fun c => by linarith only [t1, e0, c]
    · have h0 : 0 < Model.roundAt fmt (sg s * (p - k) * 2 ^ (-474 : ℤ)) := by
        by_contra hn
        exact absurd (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) h.le) (not_le.2 hprod)
      have e1 := sgn (pos h)
      have e0 := sgn (pos h0)
      refine ⟨h.ne', fun _ => ?_, fun c => absurd c (not_lt.2 h.le), ?_, ?_⟩ <;> cases s <;>
        simp only [sg, Bool.false_eq_true, ite_false, ite_true, Int.cast_one, Int.cast_neg, one_mul, neg_mul] at e0 e1 ⊢
      · linarith only [t1, e0]
      · linarith only [t2, e1]
      · rw [abs_lt]; constructor <;> linarith only [t1, t2, near.1, near.2, wid]
      · rw [abs_lt]; constructor <;> linarith only [t1, t2, near.1, near.2, wid]
      · exact fun c => by linarith only [t1, e0, c]
      · exact fun c => by linarith only [t2, e1, c]
  obtain ⟨d0, dp, dn, d1, dk⟩ := D
  have hvc : asinpiR (val x) - val c = (sg s : ℝ) * (T - k) * 2 ^ (-1074 : ℤ) := by rw [hv, vc]; ring
  have hstep : |asinpiR (val x) - val c| < 2 ^ (-1074 : ℤ) := by
    rw [hvc, abs_mul, abs_mul, a1, one_mul, abs_of_pos u0]
    exact mul_lt_of_lt_one_left u0 d1
  have hne : asinpiR (val x) ≠ val c := fun h => by
    have : (sg s : ℝ) * (T - k) * 2 ^ (-1074 : ℤ) = 0 := by rw [← hvc, h, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rw [h, abs_zero] at a1; norm_num at a1
      · exact dk (sub_eq_zero.1 h)
    · exact u0.ne' h
  obtain ⟨nc, hnc⟩ := grid_int fc
  have hs := abs_lt.1 hstep
  have up : ∀ z : Binary64, Fin64 z → val c < val z → val c + 2 ^ (-1074 : ℤ) ≤ val z := fun z fz h => by
    obtain ⟨nz, hnz⟩ := grid_int fz
    rw [hnc, hnz] at h ⊢
    have : nc < nz := by exact_mod_cast lt_of_mul_lt_mul_right h u0.le
    have h2 : ((nc + 1 : ℤ) : ℝ) ≤ nz := by exact_mod_cast this
    have := mul_le_mul_of_nonneg_right h2 u0.le
    push_cast at this; linarith only [this]
  have dow : ∀ z : Binary64, Fin64 z → val z < val c → val z ≤ val c - 2 ^ (-1074 : ℤ) := fun z fz h => by
    obtain ⟨nz, hnz⟩ := grid_int fz
    rw [hnc, hnz] at h ⊢
    have : nz < nc := by exact_mod_cast lt_of_mul_lt_mul_right h u0.le
    have h2 : ((nz + 1 : ℤ) : ℝ) ≤ nc := by exact_mod_cast this
    have := mul_le_mul_of_nonneg_right h2 u0.le
    push_cast at this; linarith only [this]
  refine ⟨fc, ?_, fun z fz => ⟨fun h => ?_, fun h => ?_⟩, signW_of_val f1 d0 (fun h => ?_) (fun h => ?_),
    fun z fz h => ?_⟩
  · rw [vc]
    have a : (sg s : ℝ) ≠ 0 := by cases s <;> simp [sg]
    exact mul_ne_zero (mul_ne_zero a (by linarith only [kp])) u0.ne'
  · linarith only [up z fz h, hs.2]
  · linarith only [dow z fz h, hs.1]
  · rw [hvc]; exact mul_pos (dp h) u0
  · rw [hvc]; exact mul_neg_of_neg_of_pos (dn h) u0
  · rcases lt_trichotomy (val z) (val c) with c' | c' | c'
    · linarith only [dow z fz c', hs.1, h]
    · exact hne (h.symm.trans c')
    · linarith only [up z fz c', hs.2, h]

/-- **The ends enclose**, if those of `slow` do. -/
theorem subSlowF_spec {slow : Binary64 → Binary64 × Binary64} {x : Binary64}
    (h : EnclX (slow x).1 (slow x).2 (asinpiR (val x))) :
    EnclX (subSlowF slow x).1 (subSlowF slow x).2 (asinpiR (val x)) := by
  unfold subSlowF
  split_ifs with hd ht
  · have hb : (absW x).toNat < 2 ^ 63 := by rw [sp64_absW]; omega
    rw [BitVec.toNat_sub, show (4#64).toNat = 4 from rfl] at hd
    have hw : 4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53 := by rw [← sp64_absW]; omega
    exact enclX_ends (ends hw.1 hw.2 ht)
  · exact h
  · exact h

/-- Outside the range, `slow`. -/
theorem subSlowF_out (slow : Binary64 → Binary64 × Binary64) {x : Binary64}
    (h : ¬ (4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53)) :
    subSlowF slow x = slow x := by
  refine ite_eq_right fun hd => h ?_
  have hb : (absW x).toNat < 2 ^ 63 := by rw [sp64_absW]; omega
  rw [BitVec.toNat_sub, show (4#64).toNat = 4 from rfl] at hd
  rw [← sp64_absW]; omega

end Mathri.Atanpi
