/-
The last multiplication of a part in binary64, and the products of four factors that stand for
`g·cosh x` where `cosh x` itself overflows: `((S·A)·B)·H` with `S ≈ g`, `A ≈ e^400`, `B ≈ b`,
`H ≈ h`, each within `2^-53` or so, relatively. Only the last two multiplications can overflow, and
then the exact product is beyond the largest finite value too.
-/
module

public import Mathri.Complex.Sinh.Rel
public import Mathri.Complex.Sinh.Special
import Mathri.F64.Ovf
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val)

/-- **Multiplication up to overflow**, either sign. -/
theorem mul_ovf' {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) :
    (Fin64 (a * b) ∧ val (a * b) = Model.roundAt F64.fmt (val a * val b)) ∨
      (a * b = F64.infOf64 (val a * val b) ∧ F64.max64 < |val a * val b|) := by
  have hm : (Model.posMaxFinite F64.fmt).toReal = F64.max64 := by
    rw [F64.posMax_eq, F64.max64_def, show (2 : ℝ) ^ 1024 = 2 ^ 53 * 2 ^ 971 by rw [← pow_add],
      show (971 : ℤ) = ((971 : ℕ) : ℤ) by norm_num, zpow_natCast]
    generalize (2 : ℝ) ^ 971 = c
    ring_nf
  rcases lt_trichotomy (val a * val b) 0 with h | h | h
  · have hn := F64.mul_ovf (F64.neg_fin ha) hb (by rw [F64.val_neg ha]; linarith only [h])
    have e : -a * b = -(a * b) := by
      rw [← ExecFloat.Binary.ofModel_toModel (-a * b), ← ExecFloat.Binary.ofModel_toModel (-(a * b)),
        ExecFloat.Binary.toModel_hMul, ExecFloat.Binary.toModel_neg, ExecFloat.Binary.toModel_neg,
        ExecFloat.Binary.toModel_hMul]
      exact congrArg _ (Model.mul_neg_left .nearest ha hb)
    have e' : a * b = -(-a * b) := by
      rw [e, ← ExecFloat.Binary.ofModel_toModel (- -(a * b)), ExecFloat.Binary.toModel_neg,
        ExecFloat.Binary.toModel_neg, Model.neg_neg, ExecFloat.Binary.ofModel_toModel]
    rcases hn with ⟨h1, -⟩ | ⟨h1, h2⟩
    · left
      have : Fin64 (a * b) := by rw [e']; exact F64.neg_fin h1
      exact ⟨this, F64.mul_val this⟩
    · right
      rw [hm, F64.val_neg ha] at h2
      refine ⟨?_, by rw [abs_of_neg h]; linarith only [h2]⟩
      rw [infOf64_neg h, e', h1]; decide
  · left
    have := F64.mul_fin ha hb (by rw [h, abs_zero]; positivity)
    exact ⟨this, F64.mul_val this⟩
  · refine (F64.mul_ovf ha hb h).imp id fun h1 => ⟨h1.1.trans (infOf64_pos h).symm, ?_⟩
    rw [← hm, abs_of_pos h]; exact h1.2

/-- The sign of a relative approximation. -/
theorem sign_rel {z r k : ℝ} (hk : k < 1) (h : |z - r| ≤ k * |r|) (h0 : r ≠ 0) :
    z ≠ 0 ∧ (z < 0 ↔ r < 0) := by
  have hr := abs_pos.2 h0
  have hkr : k * |r| < |r| := by
    have := mul_lt_mul_of_pos_right hk hr; rwa [one_mul] at this
  rcases lt_or_gt_of_ne h0 with hG | hG
  · rw [abs_of_neg hG] at h hkr
    have : z < 0 := by linarith only [(abs_le.1 h).2, hkr]
    exact ⟨this.ne, iff_of_true this hG⟩
  · rw [abs_of_pos hG] at h hkr
    have : 0 < z := by linarith only [(abs_le.1 h).1, hkr]
    exact ⟨this.ne', iff_of_false (not_lt.2 this.le) (not_lt.2 hG.le)⟩

/-- **The last multiplication**: relative errors `j` and `k` of the factors give `2^p` ulp of the
product, overflow and underflow included. -/
theorem close_mul {a b : Binary64} {x y j k : ℝ} {p : ℤ} (ha : Rel a x j) (hb : Rel b y k)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (hjk : j + k + j * k ≤ 1 / 4)
    (hp : (j + k + j * k + uu * (1 + (j + k + j * k))) * 2 ^ (53 : ℤ) + 1 / 2 ≤ 2 ^ p) :
    F64.Close64 (a * b) (x * y) p := by
  have hP := mul_rel hj ha.2 hb.2
  have hK : 0 ≤ j + k + j * k := by positivity
  set K := j + k + j * k
  set r := x * y
  clear_value K r
  have hu : (0 : ℝ) < uu := by positivity
  have hr := abs_nonneg r
  have hle : |val a * val b| ≤ (1 + K) * |r| := by
    have := abs_sub_abs_le_abs_sub (val a * val b) r
    linarith only [this, hP]
  rcases mul_ovf' ha.1 hb.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine close64_of_rel h1 (k := K + uu * (1 + K)) (j := 1 / 2) (by positivity) (by norm_num) ?_ hp
    rw [h2]
    have h3 := F64.roundAt_err (val a * val b)
    have h4 := abs_sub_le (Model.roundAt F64.fmt (val a * val b)) (val a * val b) r
    have h5 := mul_le_mul_of_nonneg_left hle hu.le
    have h6 : F64.η = 1 / 2 * 2 ^ (-1074 : ℤ) := by
      unfold F64.η
      rw [show (-1075 : ℤ) = -1 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    rw [h6] at h3
    change |Model.roundAt F64.fmt (val a * val b) - val a * val b| ≤ uu * _ + _ at h3
    have e : (K + uu * (1 + K)) * |r| = K * |r| + uu * ((1 + K) * |r|) := by ring
    rw [e]
    generalize (1 : ℝ) / 2 * 2 ^ (-1074 : ℤ) = q at h3 ⊢
    exact h4.trans (by linarith only [h3, h5, hP])
  · have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, abs_zero, mul_zero] at hle
      have : (0 : ℝ) < F64.max64 := by
        rw [F64.max64_def]; exact sub_pos.2 (pow_lt_pow_right₀ (by norm_num) (by norm_num))
      linarith only [hle, h2, this]
    refine .inr ⟨h1.trans (infOf64_congr (sign_rel (by linarith only [hjk]) hP hr0).2), ?_⟩
    have h3 := F64.ulp_ge r
    have h4 : K * |r| ≤ 2 ^ p * F64.ulp r := by
      have h5 : K * 2 ^ (53 : ℤ) ≤ 2 ^ p := by
        refine le_trans ?_ hp
        have : 0 ≤ uu * (1 + K) * 2 ^ (53 : ℤ) := by positivity
        rw [add_mul]; exact (le_add_of_nonneg_right this).trans (le_add_of_nonneg_right (by norm_num))
      have h6 := mul_le_mul h5 h3 (by positivity) (by positivity)
      have h7 : (2 : ℝ) ^ (53 : ℤ) * 2 ^ (-53 : ℤ) = 1 := by norm_num
      calc K * |r| = K * |r| * (2 ^ (53 : ℤ) * 2 ^ (-53 : ℤ)) := by rw [h7, mul_one]
        _ = K * 2 ^ (53 : ℤ) * (2 ^ (-53 : ℤ) * |r|) := by ring
        _ ≤ _ := h6
    linarith only [h2, hle, h4]

/-- A product well beyond the range is the infinity of its sign. -/
theorem mul_big {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : (2 : ℝ) ^ 1025 ≤ |val a * val b|) : a * b = F64.infOf64 (val a * val b) := by
  rcases mul_ovf' ha hb with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exfalso
    have h3 := F64.roundAt_err (val a * val b)
    rw [← h2] at h3
    have h4 := abs_sub_abs_le_abs_sub (val a * val b) (val (a * b))
    rw [abs_sub_comm] at h4
    have h5 := val_lt_1024 h1
    have h6 : F64.η ≤ 1 := by
      unfold F64.η; rw [← zpow_zero (2 : ℝ)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h7 : F64.u = 1 / 9007199254740992 := by norm_num
    rw [h7] at h3
    rw [show (1024 : ℤ) = ((1024 : ℕ) : ℤ) by norm_num, zpow_natCast] at h5
    rw [show 1025 = 1024 + 1 by norm_num, pow_succ] at h
    have h8 : (16 : ℝ) ≤ 2 ^ 1024 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
    generalize (2 : ℝ) ^ 1024 = M at h h5 h8
    linarith only [h3, h4, h5, h6, h, h8]
  · exact h1

/-! ## The product of four factors -/

private theorem e400 : (2 : ℝ) ^ 576 ≤ Real.exp 400 ∧ Real.exp 400 ≤ 2 ^ 578 :=
  ⟨two_pow_le_exp 576 (by norm_num), exp_le_two_pow 578 (by norm_num)⟩

private theorem mul_ge {a b c d : ℝ} (h1 : a ≤ |c|) (h2 : b ≤ |d|) (hb : 0 ≤ b) :
    a * b ≤ |c * d| := by
  rw [abs_mul]; exact mul_le_mul h1 h2 hb (abs_nonneg _)

private theorem mul_le {a b c d : ℝ} (h1 : |c| ≤ a) (h2 : |d| ≤ b) : |c * d| ≤ a * b := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

section

variable {s A B H : Binary64} {g b h kB kH : ℝ}

/-- What the four factors are. -/
structure Factors (s A B H : Binary64) (g b h kB kH : ℝ) : Prop where
  hs : Rel s g (uu + 2 ^ (-90 : ℤ))
  hA : Rel A (Real.exp 400) uu
  hB : Rel B b kB
  hH : Rel H h kH
  kB0 : 0 ≤ kB
  kB1 : kB ≤ 4 * uu
  kH0 : 0 ≤ kH
  kH1 : kH ≤ 3 * uu
  g1 : |g| ≤ 1
  g0 : g ≠ 0 → (2 : ℝ) ^ (-1075 : ℤ) ≤ |g|
  b0 : (2 : ℝ) ^ (-150 : ℤ) ≤ b
  h0 : (2 : ℝ) ^ (400 : ℤ) ≤ h

private theorem first (f : Factors s A B H g b h kB kH) :
    Rel (s * A) (g * Real.exp 400) (3 * uu + 2 ^ (-89 : ℤ)) := by
  refine f.hs.mul f.hA (by positivity) (by norm_num [uu]) ?_ (by norm_num [uu])
  by_cases h0 : g = 0
  · left; rw [h0, zero_mul]
  right
  have he := e400
  have hp := Real.exp_pos (400 : ℝ)
  constructor
  · refine le_trans ?_ (mul_ge (b := 2 ^ 576) (f.g0 h0) (by rw [abs_of_pos hp]; exact he.1) (by positivity))
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · refine (mul_le (b := 2 ^ 578) f.g1 (by rw [abs_of_pos hp]; exact he.2)).trans ?_
    rw [one_mul, ← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem second (f : Factors s A B H g b h kB kH) :
    Rel (s * A * B) (g * Real.exp 400 * b) (4 * uu + kB + 2 ^ (-80 : ℤ)) ∨
      (g ≠ 0 ∧ s * A * B = F64.infOf64 g ∧ (2 : ℝ) ^ 1022 ≤ |g * Real.exp 400 * b|) := by
  have h1 := first f
  have hb := lt_of_lt_of_le (show (0 : ℝ) < 2 ^ (-150 : ℤ) by positivity) f.b0
  have he := Real.exp_pos (400 : ℝ)
  have hz := mul_rel (by positivity) h1.2 f.hB.2
  have hB0 := f.kB0
  have hB1 := f.kB1
  have hk : 3 * uu + 2 ^ (-89 : ℤ) + kB + (3 * uu + 2 ^ (-89 : ℤ)) * kB ≤
      3 * uu + kB + 2 ^ (-81 : ℤ) := by
    have h2 := mul_le_mul_of_nonneg_left hB1 (show 0 ≤ 3 * uu + 2 ^ (-89 : ℤ) by positivity)
    have h3 : 2 ^ (-89 : ℤ) + (3 * uu + 2 ^ (-89 : ℤ)) * (4 * uu) ≤ 2 ^ (-81 : ℤ) := by norm_num [uu]
    linarith only [h2, h3]
  have hk2 : 3 * uu + kB + 2 ^ (-81 : ℤ) ≤ 1 / 4 := by
    have : 7 * uu + 2 ^ (-81 : ℤ) ≤ 1 / 4 := by norm_num [uu]
    generalize (2 : ℝ) ^ (-81 : ℤ) = q at this ⊢
    generalize uu = w at this hB1 ⊢
    linarith only [this, hB1]
  have hz' := hz.trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
  have hle : |val (s * A) * val B| ≤ 2 * |g * Real.exp 400 * b| := by
    have h2 := abs_sub_abs_le_abs_sub (val (s * A) * val B) (g * Real.exp 400 * b)
    have h3 : 3 * uu + kB + 2 ^ (-81 : ℤ) ≤ 1 := hk2.trans (by norm_num)
    have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (g * Real.exp 400 * b))
    linarith only [h2, h4, hz']
  rcases mul_ovf' h1.1 f.hB.1 with ⟨f2, v2⟩ | ⟨e2, hbig⟩
  · left
    refine ⟨f2, ?_⟩
    rw [v2]
    refine (rel_round hz' ?_).trans (mul_le_mul_of_nonneg_right (by
      have h4 : uu * (3 * uu + kB + 2 ^ (-81 : ℤ)) ≤ uu * (8 * uu) := by
        refine mul_le_mul_of_nonneg_left ?_ (show (0 : ℝ) ≤ uu by positivity)
        have : 2 ^ (-81 : ℤ) ≤ uu := by norm_num [uu]
        linarith only [this, hB1]
      have h5 : 2 ^ (-81 : ℤ) + uu * (8 * uu) ≤ (2 : ℝ) ^ (-80 : ℤ) := by norm_num [uu]
      show 3 * uu + kB + 2 ^ (-81 : ℤ) + uu * (1 + (3 * uu + kB + 2 ^ (-81 : ℤ))) ≤ _
      linarith only [h4, h5]) (abs_nonneg _))
    by_cases h0 : g = 0
    · left; rw [h0, zero_mul, zero_mul]
    right
    have h5 : (2 : ℝ) ^ (-1021 : ℤ) ≤ |g * Real.exp 400 * b| := by
      refine le_trans ?_ (mul_ge (b := 2 ^ (-150 : ℤ)) (mul_ge (b := 2 ^ 576) (f.g0 h0)
        (by rw [abs_of_pos he]; exact e400.1) (by positivity)) (by rw [abs_of_pos hb]; exact f.b0) (by positivity))
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h6 := abs_sub_abs_le_abs_sub (g * Real.exp 400 * b) (val (s * A) * val B)
    rw [abs_sub_comm] at h6
    have h3 : 3 * uu + kB + 2 ^ (-81 : ℤ) ≤ 1 / 2 := hk2.trans (by norm_num)
    have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (g * Real.exp 400 * b))
    rw [show (-1021 : ℤ) = 1 + -1022 by norm_num, zpow_add₀ (by norm_num), zpow_one] at h5
    have h7 := hz'.trans h4
    generalize (2 : ℝ) ^ (-1022 : ℤ) = q at h5 ⊢
    linarith only [h5, h6, h7]
  · right
    have h1022 : (2 : ℝ) ^ 1023 ≤ F64.max64 := by
      rw [F64.max64_def, show (2 : ℝ) ^ 1024 = 2 * 2 ^ 1023 by rw [← pow_succ']]
      have : (2 : ℝ) ^ 971 ≤ 2 ^ 1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      generalize (2 : ℝ) ^ 971 = p at this ⊢
      generalize (2 : ℝ) ^ 1023 = q at this ⊢
      linarith only [this]
    have h7 : (2 : ℝ) ^ 1022 ≤ |g * Real.exp 400 * b| := by
      rw [show 1023 = 1022 + 1 by norm_num, pow_succ] at h1022
      generalize (2 : ℝ) ^ 1022 = p at h1022 ⊢
      linarith only [h1022, hbig, hle]
    have h0 : g ≠ 0 := by
      rintro rfl
      rw [zero_mul, zero_mul, abs_zero] at h7
      exact absurd h7 (not_le.2 (pow_pos (by norm_num) _))
    refine ⟨h0, e2.trans (infOf64_congr ?_), h7⟩
    refine (sign_rel (hk2.trans_lt (by norm_num)) hz' (mul_ne_zero (mul_ne_zero h0 he.ne') hb.ne')).2.trans ?_
    have hp : 0 < Real.exp 400 * b := mul_pos he hb
    rw [mul_assoc]
    exact ⟨fun h => neg_of_mul_neg_left h hp.le, fun h => mul_neg_of_neg_of_pos h hp⟩

private theorem inf_mul_H (f : Factors s A B H g b h kB kH) (h0 : g ≠ 0) :
    F64.infOf64 g * H = F64.infOf64 g := by
  have hh : 0 < h := lt_of_lt_of_le (by positivity) f.h0
  obtain ⟨n1, n2⟩ := sign_rel (f.kH1.trans_lt (by norm_num [uu])) f.hH.2 hh.ne'
  have hp : 0 < val H := lt_of_le_of_ne (not_lt.1 fun h => absurd (n2.1 h) (not_lt.2 hh.le)) n1.symm
  obtain ⟨m1, m2⟩ := inf_mul f.hH.1 n1
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [infOf64_neg h, m2, infOf64_neg (by linarith only [hp])]
  · rw [infOf64_pos h, m1, infOf64_pos hp]

private theorem last_bd (f : Factors s A B H g b h kB kH) :
    4 * uu + kB + 2 ^ (-80 : ℤ) + kH + (4 * uu + kB + 2 ^ (-80 : ℤ)) * kH ≤
      4 * uu + kB + kH + 2 ^ (-79 : ℤ) ∧ 4 * uu + kB + kH + 2 ^ (-79 : ℤ) ≤ 12 * uu := by
  have h1 := f.kB1
  have h2 := f.kH1
  have h3 := f.kH0
  have h4 := f.kB0
  have e1 : (2 : ℝ) ^ (-80 : ℤ) ≤ uu := by norm_num [uu]
  have e2 : (2 : ℝ) ^ (-79 : ℤ) ≤ uu := by norm_num [uu]
  have h5 : (4 * uu + kB + 2 ^ (-80 : ℤ)) * kH ≤ 9 * uu * (3 * uu) :=
    mul_le_mul (by linarith only [h1, e1]) h2 h3 (by positivity)
  have e3 : 2 ^ (-80 : ℤ) + 9 * uu * (3 * uu) ≤ (2 : ℝ) ^ (-79 : ℤ) := by norm_num [uu]
  exact ⟨by linarith only [h5, e3], by linarith only [h1, h2, e2]⟩

/-- **Four factors**: the product within `2^p` ulp. -/
theorem four_close {p : ℤ} (hp : (5 * uu + kB + kH + 2 ^ (-78 : ℤ)) * 2 ^ (53 : ℤ) + 1 / 2 ≤ 2 ^ p)
    (f : Factors s A B H g b h kB kH) :
    F64.Close64 (s * A * B * H) (g * Real.exp 400 * b * h) p := by
  have hh : 0 < h := lt_of_lt_of_le (by positivity) f.h0
  have hb := lt_of_lt_of_le (show (0 : ℝ) < 2 ^ (-150 : ℤ) by positivity) f.b0
  have he := Real.exp_pos (400 : ℝ)
  rcases second f with h2 | ⟨g0, h2, h3⟩
  · obtain ⟨l1, l2⟩ := last_bd f
    refine close_mul h2 f.hH (add_nonneg (add_nonneg (by positivity) f.kB0) (by positivity)) f.kH0
      (l1.trans (l2.trans (by norm_num [uu]))) (le_trans ?_ hp)
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) le_rfl
    have h3 := mul_le_mul_of_nonneg_left (l1.trans l2) (show (0 : ℝ) ≤ uu by positivity)
    have h4 : 2 ^ (-79 : ℤ) + uu * (12 * uu) ≤ (2 : ℝ) ^ (-78 : ℤ) := by norm_num [uu]
    linarith only [l1, h3, h4]
  · right
    rw [h2, inf_mul_H f g0]
    constructor
    · apply infOf64_congr
      have hp : 0 < Real.exp 400 * b * h := mul_pos (mul_pos he hb) hh
      rw [show g * Real.exp 400 * b * h = g * (Real.exp 400 * b * h) by ring]
      exact ⟨fun h => mul_neg_of_neg_of_pos h hp, fun h => neg_of_mul_neg_left h hp.le⟩
    · have h4 := mul_ge (c := g * Real.exp 400 * b) (d := h) (b := 2 ^ (400 : ℤ)) h3
        (by rw [abs_of_pos hh]; exact f.h0) (by positivity)
      have h5 := ulp64_nonneg (g * Real.exp 400 * b * h)
      have h6 : F64.max64 < 2 ^ 1022 * 2 ^ (400 : ℤ) := by
        rw [F64.max64_def]
        have : (0 : ℝ) < 2 ^ 971 := by positivity
        refine (sub_lt_self _ this).trans_le ?_
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h7 : (0 : ℝ) ≤ 2 ^ p * F64.ulp (g * Real.exp 400 * b * h) := by positivity
      exact h6.trans_le (h4.trans (le_add_of_nonneg_right h7))

/-- **Four factors, far beyond the range**: the infinity of the sign of `g`. -/
theorem four_big (f : Factors s A B H g b h kB kH) (g0 : g ≠ 0)
    (hbig : (2 : ℝ) ^ 1026 ≤ |g * Real.exp 400 * b * h|) :
    s * A * B * H = F64.infOf64 g := by
  have hh : 0 < h := lt_of_lt_of_le (by positivity) f.h0
  have hb := lt_of_lt_of_le (show (0 : ℝ) < 2 ^ (-150 : ℤ) by positivity) f.b0
  have he := Real.exp_pos (400 : ℝ)
  rcases second f with h2 | ⟨-, h2, h3⟩
  · have hz := mul_rel (add_nonneg (add_nonneg (by positivity) f.kB0) (by positivity)) h2.2 f.hH.2
    have hk : 4 * uu + kB + 2 ^ (-80 : ℤ) + kH + (4 * uu + kB + 2 ^ (-80 : ℤ)) * kH ≤ 1 / 2 :=
      (last_bd f).1.trans ((last_bd f).2.trans (by norm_num [uu]))
    have hz' := hz.trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
    have h6 := abs_sub_abs_le_abs_sub (g * Real.exp 400 * b * h) (val (s * A * B) * val H)
    rw [abs_sub_comm] at h6
    rw [mul_big h2.1 f.hH.1 (by
      rw [show 1026 = 1025 + 1 by norm_num, pow_succ] at hbig
      generalize (2 : ℝ) ^ 1025 = p at hbig ⊢
      linarith only [hz', h6, hbig])]
    apply infOf64_congr
    have hp : 0 < Real.exp 400 * b * h := mul_pos (mul_pos he hb) hh
    refine (sign_rel (by norm_num) hz' (by positivity)).2.trans ?_
    rw [show g * Real.exp 400 * b * h = g * (Real.exp 400 * b * h) by ring]
    exact ⟨fun h => neg_of_mul_neg_left h hp.le, fun h => mul_neg_of_neg_of_pos h hp⟩
  · rw [h2, inf_mul_H f g0]

end

end Mathri.Complex
