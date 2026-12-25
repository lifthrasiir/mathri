/-
What the `p9` tiers of the binary64 `b^x - 1` share (`expm1`, `exp2m1`, `exp10m1`): a kernel that drops
the tail of the table and the second step of the reduction, and ends as `Mathri.Expm1.m1PFn`,

    y = fma(t, q, t - 1),   t = 2^k·RN(2^(j/512)),   q ≈ e^z - 1.

With `n = 512·k + j = 0`, `t = 1` and `y = q`, which is relatively accurate down to the least inputs.
Elsewhere `|b^x - 1| ≥ 2^-10.6`, and the largest error is the table's: `tailOK` checks that a tail `τ`
of an entry next to `1` is at most `260·2^-53` of its distance to `1`, less the reach of `e^z - 1`.

* `tab1IR`: the lookup of `t` alone;
* `rough_tail`: `t·|τ|·e^z ≤ 261·2^-53·|Y|`;
* `rough_end`: `y` within `2^9` ulp of `Y = e^U - 1`, for `q` within `2^-47·|z| + β·|U|` of `e^z - 1`.
-/
module

public import Mathri.Exp2.F64.CR.QuickTable
public import Mathri.Expm1.F64.M1Fn
public import Mathri.F64.EFT
import Mathri.Exp.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The lookup of `t` by the word `v` (variable 0), then `k` on `[t, i, v, …]`. -/
def tab1IR (T : List (BitVec 64)) {Γ : List Ty} {τ : Ty}
    (k : Exp (.f64 :: .u64 :: .u64 :: Γ) τ) : Exp (.u64 :: Γ) τ :=
  -- i: [i, v, …]
  .note (.rem "\nt = 2^(k/512): the high word of the table pair, plus the exponent.") <|
  .let_ "i" (.shl (.and (v# 0) (.word 511#64)) 1)
  -- t: [t, i, v, …]
  (.let_ "t" (.ofBits64 (.iadd (.table "" T (.trunc (v# 0))) (.shl (v# 1) 43))) k)

/-! ## The tails next to 1 -/

/-- The check of an entry `h`, `r`: `h·|r|` against `h - 1` and `h/2·|r|` against `1 - h/2`. -/
def tailEntryOK (h r : Binary64) (j : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? h, ExecFloat.Binary.toRat? r with
  | some h, some r =>
      (if j = 0 then decide (h = 1) && decide (r = 0)
        else decide (h * |r| ≤ 2598 / 10 / 2 ^ 53 * (h - 1 - 679 / 10 ^ 6 * h))) &&
      decide (h / 2 * |r| ≤ 2598 / 10 / 2 ^ 53 * (1 - h / 2 - 679 / 10 ^ 6 * (h / 2)))
  | _, _ => false

/-- The check of a table. -/
def tailOK (T : List (BitVec 64)) : Bool :=
  pairsAll (fun a b j => tailEntryOK
    (ExecFloat.Binary.ofNatBits (a + BitVec.ofNat 64 (j * 2 ^ 43)).toNat)
    (ExecFloat.Binary.ofNatBits b.toNat) j) T 0

private theorem tailEntry_spec {h r : Binary64} {j : ℕ} (h' : tailEntryOK h r j = true) :
    (j = 0 → val h = 1 ∧ val r = 0) ∧
    (j ≠ 0 → val h * |val r| ≤ 2598 / 10 / 2 ^ 53 * (val h - 1 - 679 / 10 ^ 6 * val h)) ∧
    val h / 2 * |val r| ≤ 2598 / 10 / 2 ^ 53 * (1 - val h / 2 - 679 / 10 ^ 6 * (val h / 2)) := by
  unfold tailEntryOK at h'
  generalize hv : ExecFloat.Binary.toRat? h = o at h'
  generalize hw : ExecFloat.Binary.toRat? r = o' at h'
  cases o with
  | none => exact absurd h' (by simp)
  | some a =>
  cases o' with
  | none => exact absurd h' (by simp)
  | some b =>
    rw [show val h = a from ExecFloat.Binary.toReal_of_toRat?_eq_some hv,
      show val r = b from ExecFloat.Binary.toReal_of_toRat?_eq_some hw]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨h1, h2⟩ := h'
    refine ⟨fun h0 => ?_, fun h0 => ?_, ?_⟩
    · rw [ite_eq_left h0] at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [h1.1, h1.2]; norm_num
    · rw [ite_eq_right h0, decide_eq_true_eq] at h1
      have := (Rat.cast_le (K := ℝ)).2 h1
      push_cast at this; exact this
    · have := (Rat.cast_le (K := ℝ)).2 h2
      push_cast at this; exact this

private theorem tail_spec {T : List (BitVec 64)} (h : tailOK T = true) (hl : T.length = 1024) {j : ℕ}
    (hj : j < 512) :
    (j = 0 → val (quickH T j) = 1 ∧ val (tabW T (2 * j + 1)) = 0) ∧
    (j ≠ 0 → val (quickH T j) * |val (tabW T (2 * j + 1))| ≤
      2598 / 10 / 2 ^ 53 * (val (quickH T j) - 1 - 679 / 10 ^ 6 * val (quickH T j))) ∧
    val (quickH T j) / 2 * |val (tabW T (2 * j + 1))| ≤
      2598 / 10 / 2 ^ 53 * (1 - val (quickH T j) / 2 - 679 / 10 ^ 6 * (val (quickH T j) / 2)) := by
  refine tailEntry_spec (j := j) ?_
  have := pairsAll_get j h (by omega)
  rw [Nat.zero_add] at this
  exact this

/-- The two cases next to `1`, over the reals: `P = (1 + τ)·(1 + E)`. -/
private theorem near_one {t r τ E : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2)
    (hτ : |τ - r| ≤ 1 / 2 ^ 73) (hE : |E| ≤ 678 / 10 ^ 6) {G : ℝ} (hG0 : 1 / 2 ^ 11 / 4 ≤ G)
    (hG : t * |r| ≤ 2598 / 10 / 2 ^ 53 * G) (hY : G ≤ |t * (1 + τ) * (1 + E) - 1|) :
    t * |τ| * (1 + E) ≤ 261 / 2 ^ 53 * |t * (1 + τ) * (1 + E) - 1| := by
  have hτa : |τ| ≤ |r| + 1 / 2 ^ 73 := by have := abs_le_of_sub hτ; exact this
  have hE2 := (abs_le.1 hE).2
  have hE1 := (abs_le.1 hE).1
  have m1 := mul_le_mul_of_nonneg_left hτa ht0.le
  have m2 : t * |τ| ≤ 2599 / 10 / 2 ^ 53 * G := by
    norm_num at m1 hG hG0 ⊢; linarith only [m1, hG, hG0, ht2]
  have h0 : 0 ≤ t * |τ| := mul_nonneg ht0.le (abs_nonneg _)
  have m3 := mul_le_mul_of_nonneg_left (by linarith only [hE2] : 1 + E ≤ 1 + 678 / 10 ^ 6) h0
  have m4 := mul_le_mul_of_nonneg_left hY (by norm_num : (0 : ℝ) ≤ 261 / 2 ^ 53)
  norm_num at m2 m3 m4 ⊢; linarith only [m2, m3, m4, h0]

/-- **The tail** against the result `Y = 2^k·2^(j/512)·e^z - 1`: `2^(j/512) = h·(1 + τ)`. -/
theorem rough_tail {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {j : ℕ} {k : ℤ} (hj : j < 512) {E : ℝ} (hE : |E| ≤ 678 / 10 ^ 6) :
    ∃ τ : ℝ, (2 : ℝ) ^ ((j : ℝ) / 512) = val (quickH T j) * (1 + τ) ∧ |τ| ≤ 1 / 2 ^ 52 ∧
      1 ≤ val (quickH T j) ∧ val (quickH T j) ≤ 2 ∧
      (2 ^ k * val (quickH T j)) * |τ| * (1 + E) ≤
        261 / 2 ^ 53 * |(2 ^ k * val (quickH T j)) * (1 + τ) * (1 + E) - 1| := by
  obtain ⟨hlen, hT'⟩ := quickTab_spec hT
  obtain ⟨-, -, h1, h2, hr, hA⟩ := hT' j hj
  obtain ⟨c0, c1, c2⟩ := tail_spec hl hlen hj
  push_cast at hr
  set h := val (quickH T j)
  set r := val (tabW T (2 * j + 1))
  have hh : 0 < h := by linarith only [h1]
  have hE1 := (abs_le.1 hE).1
  have hE2 := (abs_le.1 hE).2
  refine ⟨2 ^ ((j : ℝ) / 512) / h - 1, by field_simp; ring, ?_⟩
  set τ := (2 : ℝ) ^ ((j : ℝ) / 512) / h - 1 with hτd
  have hτ : |τ - r| ≤ 1 / 2 ^ 73 := by
    have e : τ - r = -(h * (1 + r) - 2 ^ ((j : ℝ) / 512)) / h := by rw [hτd]; field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_pos hh, div_le_iff₀ hh]
    refine hA.trans ?_
    have := (abs_le.1 hr).2
    have h3 : h * (1 + r) ≤ h * 2 := mul_le_mul_of_nonneg_left (by linarith only [this]) hh.le
    linarith only [h3]
  have hτa : |τ| ≤ 1 / 2 ^ 52 := by
    have := abs_le_of_sub hτ; norm_num at this hr ⊢; linarith only [this, hr]
  refine ⟨hτa, h1, by linarith only [h2], ?_⟩
  obtain ⟨τ1, τ2⟩ := abs_le.1 hτa
  -- the product `P` near 1
  obtain ⟨P, hP⟩ : ∃ P, P = (1 + τ) * (1 + E) := ⟨_, rfl⟩
  have hP1 : 1 - 679 / 10 ^ 6 ≤ P := by
    rw [hP]; have := pm hτa hE; have := (abs_le.1 this).1
    norm_num at τ1 this ⊢; linarith only [τ1, this, hE1]
  have hP2 : P ≤ 1 + 679 / 10 ^ 6 := by
    rw [hP]; have := pm hτa hE; have := (abs_le.1 this).2
    norm_num at τ2 this ⊢; linarith only [τ2, this, hE2]
  have hk := two_zpow_pos k
  have ht0 : 0 < (2 : ℝ) ^ k * h := mul_pos hk hh
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · rcases eq_or_lt_of_le (show k ≤ -1 by omega) with rfl | hk1
    · -- `k = -1`
      rw [show (2 : ℝ) ^ (-1 : ℤ) * h = h / 2 by rw [zpow_neg_one]; ring] at ht0 ⊢
      refine near_one (G := 1 - h / 2 - 679 / 10 ^ 6 * (h / 2)) ht0 (by linarith only [h2]) hτ hE
        (by norm_num; linarith only [h2]) c2 ?_
      rw [mul_assoc, ← hP]
      refine le_trans ?_ (neg_le_abs _)
      have := mul_le_mul_of_nonneg_left hP2 ht0.le
      linarith only [this]
    · -- far below
      have h4 : (2 : ℝ) ^ k ≤ 1 / 4 := by
        have : (2 : ℝ) ^ k ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        norm_num at this ⊢; exact this
      have ht : (2 : ℝ) ^ k * h ≤ 1 / 2 := by nlinarith only [h4, h2, hh, h1]
      set t := (2 : ℝ) ^ k * h
      have a1 : 1 / 3 ≤ |t * (1 + τ) * (1 + E) - 1| := by
        rw [mul_assoc, ← hP]
        refine le_trans ?_ (neg_le_abs _)
        have := mul_le_mul_of_nonneg_left hP2 ht0.le
        linarith only [this, ht]
      have a2 : t * |τ| ≤ 1 / 2 * (1 / 2 ^ 52) := mul_le_mul ht hτa (abs_nonneg _) (by norm_num)
      have a3 : t * |τ| * (1 + E) ≤ 1 / 2 * (1 / 2 ^ 52) * 2 :=
        mul_le_mul a2 (by linarith only [hE2]) (by linarith only [hE1]) (by norm_num)
      norm_num at a1 a3 ⊢; linarith only [a1, a3]
  · rw [zpow_zero, one_mul] at ht0 ⊢
    by_cases h0 : j = 0
    · obtain ⟨g1, -⟩ := c0 h0
      have : τ = 0 := by rw [hτd, h0, g1]; norm_num
      rw [this, abs_zero, mul_zero, zero_mul]; positivity
    · have hd := c1 h0
      by_cases hG : 1 / 2 ^ 11 / 4 ≤ h - 1 - 679 / 10 ^ 6 * h
      · refine near_one (G := h - 1 - 679 / 10 ^ 6 * h) ht0 (by linarith only [h2]) hτ hE hG hd ?_
        rw [mul_assoc, ← hP]
        refine le_trans ?_ (le_abs_self _)
        have := mul_le_mul_of_nonneg_left hP1 ht0.le
        linarith only [this]
      · -- `2^(1/512)` is farther from 1 than that
        exfalso
        have h5 : (1 : ℝ) + 1 / 512 * (69 / 100) ≤ 2 ^ ((j : ℝ) / 512) := by
          have h6 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
          have h7 := Real.add_one_le_exp ((j : ℝ) / 512 * Real.log 2)
          rw [Mathri.Real.two_rpow_eq]
          have h8 := Real.log_two_gt_d9
          have h9 : 1 / 512 * (69 / 100) ≤ (j : ℝ) / 512 * Real.log 2 :=
            mul_le_mul (by linarith only [h6]) (by linarith only [h8]) (by norm_num) (by positivity)
          linarith only [h7, h9]
        have h10 : (2 : ℝ) ^ ((j : ℝ) / 512) = h * (1 + τ) := by rw [hτd]; field_simp; ring
        have h11 : h * τ ≤ 2 * (1 / 2 ^ 52) := by
          have := pm (abs_of_pos hh).le hτa
          have := (abs_le.1 this).2
          norm_num at this ⊢; linarith only [this, h2]
        norm_num at hG h11 h5 ⊢; linarith only [hG, h10, h11, h5]
  · have h4 : 2 ≤ (2 : ℝ) ^ k := by
      have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rwa [zpow_one] at this
    have ht : 2 ≤ (2 : ℝ) ^ k * h := by nlinarith only [h4, h1, hk]
    set t := (2 : ℝ) ^ k * h
    have a1 : t / 3 ≤ |t * (1 + τ) * (1 + E) - 1| := by
      rw [mul_assoc, ← hP]
      refine le_trans ?_ (le_abs_self _)
      have := mul_le_mul_of_nonneg_left hP1 ht0.le
      linarith only [this, ht]
    have a2 : t * |τ| ≤ t * (1 / 2 ^ 52) := mul_le_mul_of_nonneg_left hτa ht0.le
    have a3 : t * |τ| * (1 + E) ≤ t * (1 / 2 ^ 52) * 2 :=
      mul_le_mul a2 (by linarith only [hE2]) (by linarith only [hE1]) (by positivity)
    norm_num at a1 a3 ⊢; linarith only [a1, a3, ht0]

/-! ## The end -/

/-- `|U|·e^U ≤ (1 + |U|)·|e^U - 1|`. -/
private theorem exp_mul_le (U : ℝ) : |U| * Real.exp U ≤ (1 + |U|) * |Real.exp U - 1| := by
  have hp := Real.exp_pos U
  rcases le_total 0 U with h | h
  · have h1 := Real.add_one_le_exp U
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith only [h1, h])]
    linarith only [h1]
  · have h1 := Real.add_one_le_exp (-U)
    have h2 : Real.exp U ≤ 1 := Real.exp_le_one_iff.2 h
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith only [h2])]
    have h3 : Real.exp (-U) * Real.exp U = 1 := by rw [← Real.exp_add]; simp
    have h4 := mul_le_mul_of_nonneg_right h1 hp.le
    rw [h3] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (by linarith only [h] : 0 ≤ -U + 1)
    have h6 := mul_nonneg (sq_nonneg U) hp.le
    linarith only [h5, h6]

/-- `e^U ≤ 1.6·|e^U - 1|` from `|U| ≥ 1` on. -/
private theorem exp_far {U : ℝ} (hU : 1 ≤ |U|) : Real.exp U ≤ 8 / 5 * |Real.exp U - 1| := by
  have he : (27 / 10 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
  rcases le_abs.1 hU with h | h
  · have h1 : Real.exp 1 ≤ Real.exp U := Real.exp_le_exp.2 h
    have := le_abs_self (Real.exp U - 1)
    linarith only [this, h1, he]
  · have h1 : Real.exp U ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith only [h])
    have h2 : Real.exp (-1) ≤ 10 / 27 := by
      rw [Real.exp_neg, show (10 / 27 : ℝ) = (27 / 10)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) he.le
    have := neg_le_abs (Real.exp U - 1)
    linarith only [this, h1, h2]

/-- The error of `t - 1 + t·q` over the reals, with that of its two roundings relative to `|Y|`. -/
private theorem rough_real {t τ z q U β : ℝ} (ht0 : 0 < t) (hτ : |τ| ≤ 1 / 2 ^ 52)
    (hU : t * (1 + τ) * Real.exp z = Real.exp U) (hz : |z| ≤ 67691 / 10 ^ 8)
    (hzU : |z| ≤ 1001 / 1000 * |U|) (hq : |q - (Real.exp z - 1)| ≤ 1 / 2 ^ 47 * |z| + β * |U|)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2 ^ 53) (hβ : β * (1 + |U|) ≤ 195 / 2 ^ 53)
    (htail : t * |τ| * (1 + (Real.exp z - 1)) ≤ 261 / 2 ^ 53 * |Real.exp U - 1|) :
    |t * q + (t - 1) - (Real.exp U - 1)| ≤ 480 / 2 ^ 53 * |Real.exp U - 1| ∧
      |t - 1| ≤ 4 * |Real.exp U - 1| := by
  have hE := quickEE hz
  obtain ⟨E1, E2⟩ := abs_le.1 hE
  obtain ⟨τ1, τ2⟩ := abs_le.1 hτ
  set Y := Real.exp U - 1 with hY
  have hY0 := abs_nonneg Y
  -- `t ≤ 1.001·e^U`
  have hP : 999 / 1000 ≤ (1 + τ) * Real.exp z := by
    have := pm hτ hE; have := (abs_le.1 this).1
    norm_num at τ1 this E1 ⊢; linarith only [τ1, this, E1]
  have ht : t ≤ 1002 / 1000 * Real.exp U := by
    have := mul_le_mul_of_nonneg_left hP ht0.le
    rw [← mul_assoc, hU] at this
    linarith only [this, ht0]
  have b3 : t * |U| ≤ 1002 / 1000 * ((1 + |U|) * |Y|) := by
    have h1 := mul_le_mul_of_nonneg_right ht (abs_nonneg U)
    have h2 := exp_mul_le U
    linarith only [h1, h2]
  have b2 : t * |z| ≤ 21 / 10 * |Y| := by
    rcases le_total |U| 1 with h | h
    · have h1 := mul_le_mul_of_nonneg_left hzU ht0.le
      have h2 := mul_le_mul_of_nonneg_right (by linarith only [h] : 1 + |U| ≤ 2) hY0
      linarith only [h1, h2, b3, hY0]
    · have h1 := exp_far h
      have h2 := mul_le_mul ht hz (abs_nonneg _) (by positivity)
      norm_num at h2; linarith only [h1, h2, hY0]
  have b4 : 1 / 2 ^ 47 * (t * |z|) + β * (t * |U|) ≤ 210 / 2 ^ 53 * |Y| := by
    have h3 := mul_le_mul_of_nonneg_left b3 hβ0
    rcases le_total |U| 1 with h | h
    · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hβ1
        (by linarith only [h] : 1 + |U| ≤ 2) (by positivity) (by norm_num)) hY0
      norm_num at h1 b2 h3 ⊢; linarith only [h1, h3, b2, hY0]
    · have h1 := exp_far h
      have h2 := mul_le_mul ht hz (abs_nonneg _) (by positivity)
      have h4 := mul_le_mul_of_nonneg_right hβ hY0
      norm_num at h1 h2 h3 h4 ⊢; linarith only [h1, h2, h3, h4, hY0]
  have e : t * q + (t - 1) - Y = t * (q - (Real.exp z - 1)) - t * τ * (1 + (Real.exp z - 1)) := by
    rw [hY, ← hU]; ring
  constructor
  · rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos ht0, abs_mul, abs_mul, abs_of_pos ht0,
      abs_of_pos (by linarith only [E1] : 0 < 1 + (Real.exp z - 1))]
    have h1 := mul_le_mul_of_nonneg_left hq ht0.le
    have h5 : t * (1 / 2 ^ 47 * |z| + β * |U|) = 1 / 2 ^ 47 * (t * |z|) + β * (t * |U|) := by ring
    rw [h5] at h1
    linarith only [h1, b4, htail, hY0]
  · have hz2 : |Real.exp z - 1| ≤ 1001 / 1000 * |z| := by
      have h1 := Real.abs_exp_sub_one_sub_id_le (x := z) (hz.trans (by norm_num))
      have h2 : z ^ 2 ≤ 67691 / 10 ^ 8 * |z| := by
        rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hz (abs_nonneg z)
      have h3 := abs_add_le (Real.exp z - 1 - z) z
      rw [sub_add_cancel] at h3
      norm_num at h2 ⊢; linarith only [h1, h2, h3, abs_nonneg z]
    have e2 : t - 1 = Y - t * (Real.exp z - 1) - t * τ * (1 + (Real.exp z - 1)) := by
      rw [hY, ← hU]; ring
    rw [e2]
    have a1 := abs_sub (Y - t * (Real.exp z - 1)) (t * τ * (1 + (Real.exp z - 1)))
    have a2 := abs_sub Y (t * (Real.exp z - 1))
    rw [abs_mul (t * τ), abs_mul t τ, abs_of_pos ht0,
      abs_of_pos (by linarith only [E1] : 0 < 1 + (Real.exp z - 1))] at a1
    rw [abs_mul, abs_of_pos ht0] at a2
    have h1 := mul_le_mul_of_nonneg_left hz2 ht0.le
    norm_num at htail; linarith only [a1, a2, h1, b2, htail, hY0]

/-- **The end**: `fma(t, q, t - 1)` is within `2^9` ulp of `e^U - 1`, and so is `(t - 1) + t·q`, with
one rounding more. -/
theorem rough_end {t q : Binary64} {τ z U β : ℝ} (ft : Fin64 t) (fq : Fin64 q)
    (ht0 : 0 < val t) (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (hqa : |val q| ≤ 1) (hτ : |τ| ≤ 1 / 2 ^ 52)
    (hU : val t * (1 + τ) * Real.exp z = Real.exp U) (hz : |z| ≤ 67691 / 10 ^ 8)
    (hzU : |z| ≤ 1001 / 1000 * |U|) (hU0 : 1 / 2 ^ 60 ≤ |U|)
    (hq : |val q - (Real.exp z - 1)| ≤ 1 / 2 ^ 47 * |z| + β * |U|)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2 ^ 53) (hβ : β * (1 + |U|) ≤ 195 / 2 ^ 53)
    (htail : val t * |τ| * (1 + (Real.exp z - 1)) ≤ 261 / 2 ^ 53 * |Real.exp U - 1|) :
    (Fin64 (ExecFloat.Binary.fma t q (t - d64 wOne64)) ∧
      |val (ExecFloat.Binary.fma t q (t - d64 wOne64)) - (Real.exp U - 1)| ≤
        2 ^ (9 : ℤ) * ulp (Real.exp U - 1)) ∧
    Fin64 ((t - d64 wOne64) + t * q) ∧
      |val ((t - d64 wOne64) + t * q) - (Real.exp U - 1)| ≤ 2 ^ (9 : ℤ) * ulp (Real.exp U - 1) := by
  obtain ⟨hR, hA⟩ := rough_real ht0 hτ hU hz hzU hq hβ0 hβ1 hβ htail
  obtain ⟨f1, v1⟩ : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
    have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
    exact_mod_cast this
  set Y := Real.exp U - 1
  have hb : (2 : ℝ) ^ (1001 : ℤ) * 8 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1001 + 22 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have h1001 : (1 : ℝ) ≤ 2 ^ (1001 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have ht1 : |val t - val (d64 wOne64)| ≤ 2 ^ (1001 : ℤ) := by
    rw [v1, abs_le]; constructor <;> linarith only [ht0, ht2, h1001]
  have fA : Fin64 (t - d64 wOne64) := sub_fin ft f1 (by linarith only [ht1, hb, h1001])
  have eA := roundAt_err (val t - val (d64 wOne64))
  rw [← sub_val fA, u_val, v1] at eA
  rw [v1] at ht1
  set A := t - d64 wOne64
  have hη := η_le
  have hAa := abs_le_of_sub eA
  have hm : |val t * val q| ≤ 2 ^ (1001 : ℤ) := by
    rw [abs_mul, abs_of_pos ht0]
    exact (mul_le_mul ht2 hqa (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
  have fy : Fin64 (ExecFloat.Binary.fma t q A) := fma_fin ft fq fA (by
    refine (abs_add_le _ _).trans ?_
    norm_num at hη
    linarith only [hm, hAa, ht1, hb, h1001, hη])
  have ey := roundAt_err (val t * val q + val A)
  rw [← fma_val fy, u_val] at ey
  -- `|Y|` against `η`
  have hYlo : 1 / 2 ^ 62 ≤ |Y| := by
    rcases le_total |U| 1 with h | h
    · have h1 := Real.abs_exp_sub_one_sub_id_le (x := U) h
      rcases le_total |U| (1 / 2) with h2 | h2
      · have h3 : U ^ 2 ≤ 1 / 2 * |U| := by
          rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg U)
        have h4 := abs_sub_abs_le_abs_sub U (U - Y)
        rw [sub_sub_cancel, abs_sub_comm U Y] at h4
        change |Y - U| ≤ _ at h1
        norm_num at hU0 ⊢; linarith only [h1, h3, h4, hU0]
      · have h3 := exp_mul_le U
        have h4 : Real.exp (-1) ≤ Real.exp U := Real.exp_le_exp.2 (abs_le.1 h).1
        have h5 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg, show (1 / 3 : ℝ) = 3⁻¹ by norm_num]
          exact inv_anti₀ (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith only [this])
        have h6 := mul_le_mul h2 (h5.trans h4) (by norm_num) (abs_nonneg U)
        have h7 := mul_le_mul_of_nonneg_right (by linarith only [h] : 1 + |U| ≤ 2) (abs_nonneg Y)
        change _ ≤ (1 + |U|) * |Y| at h3
        norm_num at h6 ⊢; linarith only [h3, h6, h7]
    · have h1 := exp_far h
      change _ ≤ 8 / 5 * |Y| at h1
      have h2 : -1 ≤ -Real.exp U + |Y| := by
        have := neg_abs_le Y
        have h3 : Real.exp U = Y + 1 := by ring
        have := le_abs_self Y
        linarith only [h3, this]
      have h3 : 1 ≤ |Y| + Real.exp U := by
        have := neg_abs_le Y
        have h3 : Real.exp U = Y + 1 := by ring
        linarith only [h3, this]
      norm_num; linarith only [h1, h3]
  have hu := ulp_ge Y
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rw [show (2 : ℝ) ^ (9 : ℤ) = 512 by norm_num]
  have hsA : |val A - (val t - 1)| ≤ 5 / 2 ^ 53 * |Y| := by
    norm_num at eA hη hYlo ⊢; linarith only [eA, hA, hη, hYlo]
  have hs : |val t * val q + val A| ≤ 5 * |Y| := by
    have e : val t * val q + val A = (val t * val q + (val t - 1) - Y) + (val A - (val t - 1)) + Y := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (val t * val q + (val t - 1) - Y) (val A - (val t - 1))
    norm_num at hR hsA hYlo ⊢; linarith only [this, hR, hsA, hYlo]
  refine ⟨⟨fy, ?_⟩, ?_⟩
  · have e : val (ExecFloat.Binary.fma t q A) - Y =
        (val (ExecFloat.Binary.fma t q A) - (val t * val q + val A)) + (val A - (val t - 1)) +
          (val t * val q + (val t - 1) - Y) := by ring
    rw [e]
    have a1 := abs_add_le ((val (ExecFloat.Binary.fma t q A) - (val t * val q + val A)) +
      (val A - (val t - 1))) (val t * val q + (val t - 1) - Y)
    have a2 := abs_add_le (val (ExecFloat.Binary.fma t q A) - (val t * val q + val A))
      (val A - (val t - 1))
    norm_num at hR hsA ey hη hYlo hu ⊢
    linarith only [a1, a2, hR, hsA, ey, hs, hη, hYlo, hu]
  -- the product rounded
  have hηY : η ≤ 1 / 2 ^ 70 * |Y| := by linarith only [hη, hYlo]
  have hm' : |val t * val q| ≤ 11 * |Y| := by
    have h1 := abs_sub (val t * val q + val A) (val A)
    rw [add_sub_cancel_right] at h1
    have h2 := abs_le_of_sub hsA
    norm_num at h2 hYlo; linarith only [h1, h2, hs, hA, hYlo]
  have fp : Fin64 (t * q) := mul_fin ft fq (by linarith only [hm, hb, h1001])
  have ep := roundAt_err (val t * val q)
  rw [← mul_val fp, u_val] at ep
  have hpa := abs_le_of_sub ep
  have fz : Fin64 (A + t * q) := add_fin fA fp (by
    refine (abs_add_le _ _).trans ?_
    norm_num at hη
    linarith only [hm, hAa, hpa, ht1, hb, h1001, hη])
  have ez := roundAt_err (val A + val (t * q))
  rw [← add_val fz, u_val] at ez
  refine ⟨fz, ?_⟩
  have h1 : |val A + val (t * q)| ≤ 6 * |Y| := by
    have := abs_add_le (val t * val q + val A) (val (t * q) - val t * val q)
    rw [show val t * val q + val A + (val (t * q) - val t * val q) = val A + val (t * q) by ring] at this
    linarith only [this, hs, ep, hm', hηY, abs_nonneg Y]
  have e : val (A + t * q) - Y = (val (A + t * q) - (val A + val (t * q))) +
      (val (t * q) - val t * val q) + (val A - (val t - 1)) + (val t * val q + (val t - 1) - Y) := by ring
  rw [e]
  refine (abs_add4 _ _ _ _).trans ?_
  linarith only [hR, hsA, ep, ez, hm', h1, hηY, hu, abs_nonneg Y]

end Mathri.Expm1
