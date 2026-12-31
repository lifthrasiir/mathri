/-
The logarithm of a number `xs·2^k` as `xs - 1` less a pair (`lPair`): the sum of the exponent's pair (`GammaInc.ePair`) without `x - xs`. The pair is
within `2^-69`, and for `k = 0` within `2^-62` of `xs - 1 - log xs`.
-/
module

public import Mathri.Special.GammaInc.ExpRed
import all Mathri.Special.GammaInc.ExpE
import Mathri.Special.GammaInc.ExpZero
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc

set_option exponentiation.threshold 2000

/-- `xs - 1 - log(xs·2^k)` as a pair, `dh = xs - 1`, `z = 0`. -/
def lPair (b : Bool) (dh z kd : Binary64) (i : ℕ) : Binary64 × Binary64 :=
  let ci := SL.word 4607182418800017408 - tlV i
  let r := rPair b (tlV i) ci dh z
  let y := zPair b r.1 r.2
  sPair b z z (kd * SL.word l2H) (kd * SL.word l2L) (tlH i) (tlL i) ci dh z y.1 y.2

variable {xs dh z kd : Binary64} {i : ℕ} {k : ℤ}

/-- What the reduction gives. -/
structure LRed (xs dh z kd : Binary64) (i : ℕ) (k : ℤ) : Prop where
  fs : Fin64 xs
  fd : Fin64 dh
  vd : val dh = val xs - 1
  fz : Fin64 z
  vz : val z = 0
  fk : Fin64 kd
  vk : val kd = k
  hk : |k| ≤ 1100
  i64 : i < 64
  c1 : (dq (tlC + i * 2 ^ 46) : ℝ) - 1 / 2 ^ 40 ≤ val xs
  c2 : val xs ≤ (dq (tlC + (i + 1) * 2 ^ 46) : ℝ) + 1 / 2 ^ 40

private theorem parts1 (H : LRed xs dh z kd i k) : -(31 / 100) ≤ val dh ∧ val dh ≤ 43 / 100 ∧ |val (tlV i) * (1 + val dh) - 1| ≤ 85 / 10000 ∧
    (val (tlV i) = 1 ∧ val (tlH i) = 0 ∧ val (tlL i) = 0 ∨ 38 / 10000 ≤ |val dh|) ∧
      expT (val xs) = (1 - val (tlV i) + Real.log (val (tlV i))) + (1 - val (tlV i)) * val dh + lgr (-(1 - val (tlV i)) + val (tlV i) * val dh) := by
  obtain ⟨-, -, -, -, v1, -, -, -, -, -, cell⟩ := tl_row H.i64
  obtain ⟨c1, c2, c3, c4⟩ := cell _ H.c1 H.c2
  have e : val xs = 1 + val dh := by rw [H.vd]; ring
  rw [e] at c1 c2 c3 c4
  refine ⟨by linarith only [c2], by linarith only [c3], c1, ?_, ?_⟩
  · rwa [add_sub_cancel_left] at c4
  · rw [expT_split (d := val dh) (iv := val (tlV i)) (k := 0) (by linarith only [c2]) (by linarith only [v1]) (by rw [e, zpow_zero, mul_one]), ← e]
    push_cast; ring

/-- The terms of the sum. -/
private theorem inner1 (b : Bool) (H : LRed xs dh z kd i k) :
    let ci := SL.word 4607182418800017408 - tlV i
    let r := rPair b (tlV i) ci dh z
    let y := zPair b r.1 r.2
    SumIn (tlH i) (tlL i) ci dh z y.1 y.2 (1 - val (tlV i) + Real.log (val (tlV i)) - val (tlH i)) 0 ∧
      |val y.1 + val y.2 - lgr (-(1 - val (tlV i)) + val (tlV i) * val dh)| ≤ 1 / 2 ^ 70 ∧
      |val y.1 + val y.2 - lgr (-(1 - val (tlV i)) + val (tlV i) * val dh)| ≤ 15 / 16 * (1 / 2 ^ 62) * (val dh ^ 2 * (1 / 2 - val dh / 3)) ∧
      (val dh ≠ 0 → val (tlV i) = 1 ∧ val (tlH i) = 0 ∧ val (tlL i) = 0 → ∃ ρ : ℝ, 1 / 2 ^ 60 ≤ ρ ∧ ρ ≤ 86 / 10000 ∧ ρ ^ 2 ≤ (1 + 1 / 2 ^ 46) * val dh ^ 2 ∧
        |val dh| ≤ (1 + 1 / 2 ^ 49) * ρ ∧ (1 - 1 / 2 ^ 49) * ρ ≤ |val dh| ∧ |val z| ≤ ρ ∧ |val y.1| ≤ ρ ^ 2 ∧ |val y.2| ≤ 1 / 2 ^ 44 * ρ ^ 2) := by
  intro ci r y
  obtain ⟨D1, D2, hr, hc, -⟩ := parts1 H
  have D4 : |val dh| ≤ 43 / 100 := abs_le.2 ⟨by linarith only [D1], D2⟩
  obtain ⟨t0, -, -, -, v1, v2, tc, -, -, -, -⟩ := tl_row H.i64
  obtain ⟨fc, vc, gv, gc⟩ := ci_near H.i64
  have d0 := abs_nonneg (val dh)
  have q1 : |val dh - val dh| ≤ 202 / 100 * (1 / 2 ^ 53) * |val dh| := by rw [sub_self, abs_zero]; positivity
  have q2 : |val z - (val dh - val dh)| ≤ 5 / 8 * (1 / 2 ^ 102) * |val dh| := by rw [sub_self, H.vz, sub_zero, abs_zero]; positivity
  have nn : 0 ≤ val dh ^ 2 * (1 / 2 - val dh / 3) := mul_nonneg (sq_nonneg _) (by linarith only [D2])
  have S : ∀ {zh zl : Binary64}, (val dh = 0 ∧ val dh = 0 ∨ 1 / 2 ^ 54 ≤ |val dh|) → Fin64 zh → Fin64 zl → |val zh| ≤ 1 / 2 ^ 14 → |val zl| ≤ 1 / 2 ^ 57 →
      SumIn (tlH i) (tlL i) ci dh z zh zl (1 - val (tlV i) + Real.log (val (tlV i)) - val (tlH i)) 0 := fun h f1 f2 h1 h2 => by
    have := sumIn_of H.i64 H.fd H.fz f1 f2 D4 h q1 q2 h1 h2
    rwa [sub_self] at this
  by_cases h0 : val dh = 0
  · obtain ⟨i1, -, -⟩ := hc.resolve_right (by rw [h0, abs_zero]; norm_num)
    obtain ⟨⟨g1, w1⟩, g2, w2⟩ := z_zero b t0 fc H.fd H.fz i1 (by rw [vc, i1, sub_self]) h0 H.vz
    change Fin64 y.1 at g1; change val y.1 = 0 at w1; change Fin64 y.2 at g2; change val y.2 = 0 at w2
    have e : val y.1 + val y.2 - lgr (-(1 - val (tlV i)) + val (tlV i) * val dh) = 0 := by rw [w1, w2, h0, i1]; unfold lgr; simp
    refine ⟨S (.inl ⟨h0, h0⟩) g1 g2 (by rw [w1, abs_zero]; positivity) (by rw [w2, abs_zero]; positivity), by rw [e, abs_zero]; positivity,
      by rw [e, abs_zero]; exact mul_nonneg (by positivity) nn, fun h => absurd h0 h⟩
  · have D5 : 1 / 2 ^ 54 ≤ |val dh| := by
      have v1' : Fin64 (SL.word 4607182418800017408) ∧ val (SL.word 4607182418800017408) = 1 := by
        have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel); push_cast at this; exact this
      have := sep (onGrid_val v1'.1) (onGrid_val H.fs) v1'.2.ge (by rw [v1'.2]; linarith only [H.vd, D1]) (by rw [v1'.2]; intro h; exact h0 (by rw [H.vd, h, sub_self]))
      rwa [v1'.2, ← H.vd, mul_one] at this
    by_cases hc0 : val (tlV i) = 1 ∧ val (tlH i) = 0 ∧ val (tlL i) = 0
    · obtain ⟨i1, i2, i3⟩ := hc0
      have D6 : |val dh| ≤ 85 / 10000 := by rwa [i1, one_mul, add_sub_cancel_left] at hr
      obtain ⟨-, -, g3, g4, n1, n2, m1, m2, m3, m4, W⟩ := z_centre b t0 fc H.fd H.fz i1 (by rw [vc, i1, sub_self]) D5 D6 q1 q2
      have p0 := abs_nonneg (val r.1)
      have ρ2 : |val r.1| ≤ 86 / 10000 := m1.trans ((mul_le_mul_of_nonneg_left D6 (by positivity)).trans (by norm_num))
      have ρ3 : |val r.1| ^ 2 ≤ 7396 / 10 ^ 8 := (pow_le_pow_left₀ p0 ρ2 2).trans (by norm_num)
      have W' : |val y.1 + val y.2 - lgr (-(1 - val (tlV i)) + val (tlV i) * val dh)| ≤ 15 / 16 * (1 / 2 ^ 62) * (val dh ^ 2 * (1 / 2 - val dh / 3)) := by
        rw [i1, sub_self, neg_zero, zero_add, one_mul]; exact W
      refine ⟨S (.inr D5) g3 g4 (n1.trans (by linarith only [ρ3])) (n2.trans ((mul_le_mul_of_nonneg_left ρ3 (by positivity)).trans (by norm_num))), ?_, W', fun _ _ => ?_⟩
      · have k : val dh ^ 2 ≤ 1 / 10000 := by rw [← sq_abs]; exact (pow_le_pow_left₀ d0 D6 2).trans (by norm_num)
        have k2 : val dh ^ 2 * (1 / 2 - val dh / 3) ≤ 1 / 10000 * 1 := mul_le_mul k (by linarith only [D1]) (by linarith only [D2]) (by norm_num)
        exact W'.trans (by linarith only [k2])
      · refine ⟨|val r.1|, ?_, ρ2, ?_, m4, m3, ?_, n1.trans (by linarith only [sq_nonneg |val r.1|]), n2⟩
        · have k := mul_le_mul_of_nonneg_left D5 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 48); exact le_trans (by norm_num) (k.trans m2)
        · have k := pow_le_pow_left₀ p0 m1 2
          rw [mul_pow, sq_abs (val dh)] at k
          exact k.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
        · rw [H.vz, abs_zero]; exact p0
    · obtain ⟨-, -, g3, g4, n1, n2, W, W2⟩ := z_other b t0 fc H.fd H.fz v1 v2 vc gv (by rw [vc]; exact gc) (by rw [vc]; exact tc) hr (hc.resolve_left hc0) D1 D2 q1 q2
      exact ⟨S (.inr D5) g3 g4 (n1.trans (by norm_num)) (n2.trans (by norm_num)), W2, W, fun _ h => absurd h hc0⟩

/-- **The pair**, in general. -/
theorem lPair_near (b : Bool) (H : LRed xs dh z kd i k) :
    Fin64 (lPair b dh z kd i).1 ∧ Fin64 (lPair b dh z kd i).2 ∧ |val (lPair b dh z kd i).1 + val (lPair b dh z kd i).2 - (expT (val xs) - k * Real.log 2)| ≤ 1 / 2 ^ 69 ∧
      |expT (val xs) - k * Real.log 2 - val (lPair b dh z kd i).1| ≤ 1 / 2 ^ 30 := by
  obtain ⟨-, -, -, -, eT⟩ := parts1 H
  obtain ⟨SI, W, -⟩ := inner1 b H
  obtain ⟨g1, g2, k1, k2, k3, -⟩ := kl_near H.fk H.vk (H.hk.trans (by norm_num))
  obtain ⟨r1, r2, r3, r4⟩ := sPair_large b (j := 0) (fl' := 0) (by norm_num) H.fz H.fz g1 g2 (by rw [H.vz]; norm_num) (by norm_num) (by rw [H.vz]; norm_num) k1 k2 k3 SI
  change Fin64 (lPair b dh z kd i).1 at r1
  change Fin64 (lPair b dh z kd i).2 at r2
  change |_ - val (lPair b dh z kd i).1| ≤ _ at r3
  change |val (lPair b dh z kd i).1 + val (lPair b dh z kd i).2 - _| ≤ _ at r4
  rw [(ci_near H.i64).2.1, H.vz] at r3 r4
  refine ⟨r1, r2, ?_, ?_⟩
  · refine le_trans (le_of_eq (congrArg _ ?_)) (((abs_add_le _ _).trans (add_le_add r4 W)).trans (by norm_num))
    rw [eT]; ring
  · refine le_trans (le_of_eq (congrArg _ ?_)) (((abs_sub _ _).trans (add_le_add r3 W)).trans (by norm_num))
    rw [eT]; ring

/-- **The pair** for `k = 0`: small with `log xs`. -/
theorem lPair_zero (b : Bool) (H : LRed xs dh z kd i 0) :
    |val (lPair b dh z kd i).1 + val (lPair b dh z kd i).2 - expT (val xs)| ≤ 1 / 2 ^ 62 * expT (val xs) ∧
      |expT (val xs) - val (lPair b dh z kd i).1| ≤ 1 / 2 ^ 18 * expT (val xs) := by
  obtain ⟨D1, D2, hr, hc, eT⟩ := parts1 H
  obtain ⟨SI, -, W, C⟩ := inner1 b H
  obtain ⟨g1, g2, -, -, -, k0⟩ := kl_near H.fk H.vk (H.hk.trans (by norm_num))
  obtain ⟨k1, k2⟩ := k0 rfl
  obtain ⟨fc, vc, -, -⟩ := ci_near H.i64
  have ex : val xs = 1 + val dh := by rw [H.vd]; ring
  have G := expT_ge (d := val dh) (by linarith only [D1]) (by linarith only [D2])
  rw [← ex] at G
  by_cases h0 : val dh = 0
  · obtain ⟨i1, i2, i3⟩ := hc.resolve_right (by rw [h0, abs_zero]; norm_num)
    obtain ⟨t0, t1, t2, -⟩ := tl_row H.i64
    obtain ⟨z1, z2⟩ := z_zero b t0 fc H.fd H.fz i1 (by rw [vc, i1, sub_self]) h0 H.vz
    obtain ⟨R1, R2⟩ := s_zero b ⟨H.fz, H.vz⟩ ⟨H.fz, H.vz⟩ ⟨g1, k1⟩ ⟨g2, k2⟩ ⟨t1, i2⟩ ⟨t2, i3⟩ ⟨fc, by rw [vc, i1, sub_self]⟩ ⟨H.fd, h0⟩ ⟨H.fz, H.vz⟩ z1 z2
    change Fin64 (lPair b dh z kd i).1 ∧ val (lPair b dh z kd i).1 = 0 at R1
    change Fin64 (lPair b dh z kd i).2 ∧ val (lPair b dh z kd i).2 = 0 at R2
    have T0 : expT (val xs) = 0 := by rw [ex, h0]; unfold expT; simp
    rw [T0, R1.2, R2.2]
    exact ⟨by simp, by simp⟩
  · have T0 : 0 ≤ expT (val xs) := expT_nonneg (by linarith only [ex, D1])
    by_cases hc0 : val (tlV i) = 1 ∧ val (tlH i) = 0 ∧ val (tlL i) = 0
    · obtain ⟨ρ, ρ1, ρ2, ρ3, c1, c2, c3, c4, c5⟩ := C h0 hc0
      obtain ⟨i1, i2, i3⟩ := hc0
      obtain ⟨-, -, r3, r4⟩ := sPair_centre b H.fz H.fz g1 g2 SI.f1 SI.f2 SI.f3 SI.f4 SI.f5 SI.f6 SI.f7 H.vz H.vz k1 k2 i2 i3 (by rw [vc, i1, sub_self])
        ρ1 (ρ2.trans (by norm_num)) c1 c2 c3 c4 c5
      change |_ - val (lPair b dh z kd i).1| ≤ _ at r3
      change |val (lPair b dh z kd i).1 + val (lPair b dh z kd i).2 - _| ≤ _ at r4
      rw [i1, Real.log_one, sub_self, zero_mul, add_zero, zero_add] at eT
      rw [i1, sub_self] at W
      have D3 : 1 / 3 * val dh ^ 2 ≤ val dh ^ 2 * (1 / 2 - val dh / 3) := by
        have := mul_le_mul_of_nonneg_left (show 1 / 3 ≤ 1 / 2 - val dh / 3 by linarith only [D2]) (sq_nonneg (val dh)); linarith only [this]
      have ρ4 : ρ ^ 2 ≤ 4 * expT (val xs) := by
        have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) + 1 / 2 ^ 46 ≤ 4 / 3) (sq_nonneg (val dh))
        linarith only [ρ3, D3, G, k]
      constructor
      · refine le_trans (le_of_eq (congrArg _ ?_)) (((abs_add_le _ _).trans (add_le_add r4 W)).trans ?_)
        · rw [eT]; ring
        · linarith only [ρ4, G, T0]
      · refine le_trans (le_of_eq (congrArg _ ?_)) (((abs_sub _ _).trans (add_le_add r3 W)).trans ?_)
        · rw [eT]; ring
        · linarith only [ρ4, G, T0]
    · obtain ⟨-, -, r3, r4⟩ := sPair_zero b H.fz H.fz g1 g2 H.vz H.vz k1 k2 SI
      change |_ - val (lPair b dh z kd i).1| ≤ _ at r3
      change |val (lPair b dh z kd i).1 + val (lPair b dh z kd i).2 - _| ≤ _ at r4
      rw [vc] at r3 r4
      obtain ⟨-, L⟩ := far_low (hc.resolve_left hc0) D1 D2
      constructor
      · refine le_trans (le_of_eq (congrArg _ ?_)) (((abs_add_le _ _).trans (add_le_add r4 W)).trans ?_)
        · rw [eT]; ring
        · have n : (1 : ℝ) / 2 ^ 94 ≤ 1 / 16 * (1 / 2 ^ 62) * (718 / 10 ^ 8) := by norm_num
          linarith only [L, G, n]
      · refine le_trans (le_of_eq (congrArg _ ?_)) (((abs_sub _ _).trans (add_le_add r3 W)).trans ?_)
        · rw [eT]; ring
        · have n : (1 : ℝ) / 2 ^ 51 ≤ 1 / 2 ^ 20 * (718 / 10 ^ 8) := by norm_num
          linarith only [L, G, n]

end Mathri.Special.GammaIncInv
