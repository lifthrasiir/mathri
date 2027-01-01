/-
The bisection over the words of the numbers below 1/2: where the comparison is right but for a relative error `κ`, the word picked is within 8 ulp of the
root, and within 15/2 below it (`bsF_ok`, `pick_ok`).
-/
module

public import Mathri.Special.BetaincInv.F64.IrB
public import Mathri.F64.Interval
import Mathri.Special.GammaIncInv.F64.Bis
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaIncInv.F64 (wordVal_zero)

/-- The word of `1/2`. -/
def cap : ℕ := 0x3fe0000000000000

/-- The relative error of a comparison. -/
noncomputable def κ : ℝ := 699 / 100 / 2 ^ 53

/-- The word `n` is not above `X`, the next not below, but for `κ`. -/
def Inv (X : ℝ) (n K : ℕ) : Prop := n < cap ∧ wordVal n * (1 - κ) ≤ X ∧ X ≤ wordVal (n + K) * (1 + κ)

/-- What the comparison `c` says of the words below `1/2`. -/
def Cmp (X : ℝ) (c : BitVec 64 → Bool) : Prop := ∀ m : BitVec 64, 1 ≤ m.toNat → m.toNat < cap →
  (c m = true → wordVal m.toNat * (1 - κ) ≤ X) ∧ (c m = false → X ≤ wordVal m.toNat * (1 + κ))

variable {X : ℝ} {c : BitVec 64 → Bool}

theorem κ_pos : 0 < κ := by unfold κ; positivity

theorem κ_small : κ ≤ 1 / 2 ^ 50 := by unfold κ; norm_num

theorem bs1_ok (hX : X ≤ wordVal cap * (1 + κ)) (hc : Cmp X c) {n k : BitVec 64} {i : ℕ} (hi : i ≤ 63) (hk : k.toNat = 2 ^ i) (h : Inv X n.toNat (2 ^ (i + 1))) :
    Inv X (bs1 c n k).toNat (2 ^ i) := by
  obtain ⟨h2, h3, h4⟩ := h
  have ki : 2 ^ i ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) hi
  have k1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have p1 : 0 ≤ 1 + κ := by linarith only [κ_pos]
  have e : (n + k).toNat = n.toNat + 2 ^ i := by
    rw [BitVec.toNat_add, hk]; unfold cap at h2; exact Nat.mod_eq_of_lt (by omega)
  have p : n.toNat + 2 ^ (i + 1) = n.toNat + 2 ^ i + 2 ^ i := by ring
  rw [p] at h4
  unfold bs1 wCap
  simp only
  by_cases c1 : (n + k).ult (0x3fe0000000000000#64) = true
  · rw [ite_eq_left c1]
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, e] at c1
    have c1' : n.toNat + 2 ^ i < cap := c1
    have H := hc (n + k) (by omega) (by omega)
    rw [e] at H
    cases c2 : c (n + k)
    · rw [ite_eq_right (by decide)]; exact ⟨h2, h3, H.2 c2⟩
    · rw [ite_eq_left rfl, e]; exact ⟨c1', H.1 c2, h4⟩
  · rw [ite_eq_right c1]
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, e] at c1
    have c1' : cap ≤ n.toNat + 2 ^ i := not_lt.1 c1
    exact ⟨h2, h3, hX.trans (mul_le_mul_of_nonneg_right (wordVal_le c1') p1)⟩

theorem bsF_ok (hX : X ≤ wordVal cap * (1 + κ)) (hc : Cmp X c) :
    ∀ (j : ℕ) {n k : BitVec 64} {i : ℕ}, i ≤ 63 → 2 ^ j ≤ i + 1 → k.toNat = 2 ^ i → Inv X n.toNat (2 ^ (i + 1)) → Inv X (bsF c j n k).toNat (2 ^ (i + 1 - 2 ^ j))
  | 0, n, k, i, hi, _, hk, h => bs1_ok hX hc hi hk h
  | j + 1, n, k, i, hi, hj, hk, h => by
    have p : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    have p1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h1 := bsF_ok hX hc j hi (by omega) hk h
    have := bsF_ok hX hc j (n := bsF c j n k) (k := k >>> (2 ^ j)) (i := i - 2 ^ j) (by omega) (by omega)
      (by rw [BitVec.toNat_ushiftRight, hk, Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by norm_num)])
      (by rw [show i - 2 ^ j + 1 = i + 1 - 2 ^ j by omega]; exact h1)
    rw [show i + 1 - 2 ^ (j + 1) = i - 2 ^ j + 1 - 2 ^ j by omega]
    exact this

/-- **64 steps.** -/
theorem bs64_ok (X0 : 0 ≤ X) (hX : X ≤ wordVal cap * (1 + κ)) (hc : Cmp X c) : Inv X (bsF c 6 0#64 0x8000000000000000#64).toNat 1 := by
  have := bsF_ok hX hc 6 (n := 0#64) (k := 0x8000000000000000#64) (i := 63) le_rfl (by norm_num) (by decide)
    ⟨by decide, by rw [show (0#64).toNat = 0 from rfl, wordVal_zero, zero_mul]; exact X0,
      hX.trans (mul_le_mul_of_nonneg_right (wordVal_le (by unfold cap; norm_num)) (by linarith only [κ_pos]))⟩
  exact this

/-- The gap to the next word. -/
private noncomputable def gap (n : ℕ) : ℝ := 2 ^ (((max (n / 2 ^ 52) 1 : ℕ) : ℤ) - 1075)

private theorem gap_pos (n : ℕ) : 0 < gap n := by unfold gap; positivity

private theorem next_eq (n : ℕ) : wordVal (n + 1) = wordVal n + gap n := by
  have e1 : (2 : ℝ) ^ (((1 : ℕ) : ℤ) - 1075) = 2 ^ (-1074 : ℤ) := by norm_num
  unfold gap
  by_cases hs : n + 1 < 2 ^ 52
  · unfold wordVal
    rw [ite_eq_left hs, ite_eq_left (by omega), show max (n / 2 ^ 52) 1 = 1 by omega, e1]
    push_cast; ring
  · have hw1 : wordVal (n + 1) = wordAbs (n + 1) := by unfold wordVal; rw [ite_eq_right hs]
    by_cases hn : n < 2 ^ 52
    · have e : n = 2 ^ 52 - 1 := by omega
      rw [hw1, show max (n / 2 ^ 52) 1 = 1 by omega, e1]
      unfold wordVal wordAbs
      rw [ite_eq_left hn, show (n + 1) / 2 ^ 52 = 1 by omega, show (n + 1) % 2 ^ 52 = 0 by omega, e1, e]
      norm_num
    · have hw : wordVal n = wordAbs n := by unfold wordVal; rw [ite_eq_right hn]
      rw [hw, hw1, show max (n / 2 ^ 52) 1 = n / 2 ^ 52 by omega]
      unfold wordAbs
      by_cases hc : n % 2 ^ 52 + 1 < 2 ^ 52
      · rw [show (n + 1) / 2 ^ 52 = n / 2 ^ 52 by omega, show (n + 1) % 2 ^ 52 = n % 2 ^ 52 + 1 by omega]
        push_cast; ring
      · rw [show (n + 1) / 2 ^ 52 = n / 2 ^ 52 + 1 by omega, show (n + 1) % 2 ^ 52 = 0 by omega, show n % 2 ^ 52 = 2 ^ 52 - 1 by omega]
        generalize n / 2 ^ 52 = E
        rw [show (((E + 1 : ℕ) : ℤ) - 1075) = ((E : ℤ) - 1075) + 1 by push_cast; ring, zpow_add₀ (by norm_num)]
        norm_num
        ring

/-- A word in gaps: `m` or `2^52 + m` of them. -/
private theorem in_gaps (n : ℕ) : wordVal n = ((n % 2 ^ 52 : ℕ) : ℝ) * gap n ∧ n < 2 ^ 52 ∨ wordVal n = (2 ^ 52 + ((n % 2 ^ 52 : ℕ) : ℝ)) * gap n ∧ 2 ^ 52 ≤ n := by
  unfold wordVal gap
  by_cases h : n < 2 ^ 52
  · refine .inl ⟨?_, h⟩
    rw [ite_eq_left h, show max (n / 2 ^ 52) 1 = 1 by omega, show n % 2 ^ 52 = n by omega]
    norm_num
  · refine .inr ⟨?_, not_lt.1 h⟩
    rw [ite_eq_right h, show max (n / 2 ^ 52) 1 = n / 2 ^ 52 by omega]
    unfold wordAbs; push_cast; norm_num

/-- An ulp of a number from `2^(52-j)` gaps on is `2^-j` gaps. -/
private theorem ulp_gap {n : ℕ} (j : ℕ) (h : n < 2 ^ 52 ∨ 2 ^ (52 - (j : ℤ)) * gap n ≤ X) (_ : 0 < X) : gap n ≤ 2 ^ j * ulp X := by
  obtain ⟨c, c1, c2, -, c4⟩ := ulp_spec X
  rw [c2, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  unfold gap at *
  refine zpow_le_zpow_right₀ (by norm_num) ?_
  rcases h with h | h
  · rw [show max (n / 2 ^ 52) 1 = 1 by omega]; push_cast; omega
  · rw [← zpow_add₀ (by norm_num)] at h
    have := c4 _ (h.trans (le_abs_self X))
    omega

/-- **The word picked.** -/
theorem pick_ok (f : Bool) {n : BitVec 64} (X0 : 0 < X) (h : Inv X n.toNat 1) :
    ∃ w : ℕ, pickT f n = ExecFloat.Binary.ofNatBits w ∧ w ≤ cap ∧ |wordVal w - X| ≤ 8 * ulp X ∧ (wordVal w < X → |wordVal w - X| ≤ 15 / 2 * ulp X) ∧
      (1 / 2 ≤ X → |wordVal w - X| ≤ 7 / 2 ^ 54) := by
  have E : ∀ l : Bool, decide ((n &&& (0xfffffffffffff#64)).toNat < (0x8#64).toNat) = l →
      pickT f n = ExecFloat.Binary.ofNatBits (if l = true then n else n + 0x1#64).toNat := by rintro _ rfl; rfl
  obtain ⟨h1, h2, h3⟩ := h
  have hm : (n &&& (0xfffffffffffff#64)).toNat = n.toNat % 2 ^ 52 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod n.toNat 52
  have hn : (n + 0x1#64).toNat = n.toNat + 1 := by
    rw [BitVec.toNat_add]; unfold cap at h1; exact Nat.mod_eq_of_lt (by have : (0x1#64).toNat = 1 := rfl; omega)
  rw [hm, show (0x8#64).toNat = 8 from rfl] at E
  obtain ⟨m, em⟩ : ∃ m, m = n.toNat := ⟨_, rfl⟩
  rw [← em] at h1 h2 h3 hm hn E
  have g0 := gap_pos m
  have u0 : 0 < ulp X := (by positivity : (0 : ℝ) < 2 ^ (-1074 : ℤ)).trans_le (ulp64_ge_min X)
  have nx := next_eq m
  have k0 := κ_pos
  have k1 := κ_small
  have q : ((m % 2 ^ 52 : ℕ) : ℝ) ≤ 2 ^ 52 := by
    have : m % 2 ^ 52 ≤ 2 ^ 52 := (Nat.mod_lt _ (by norm_num)).le
    exact_mod_cast this
  have q0 : (0 : ℝ) ≤ ((m % 2 ^ 52 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [nx] at h3
  by_cases c : m % 2 ^ 52 < 8
  · refine ⟨m, by rw [E true (decide_eq_true c), ite_eq_left rfl, em], h1.le, ?_⟩
    have c' : ((m % 2 ^ 52 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast c.le
    have w1 : wordVal m ≤ (2 ^ 52 + 8) * gap m := by
      rcases in_gaps m with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> refine mul_le_mul_of_nonneg_right ?_ g0.le <;> linarith only [c']
    have w2 : κ * wordVal m ≤ 351 / 100 * gap m := by
      refine (mul_le_mul_of_nonneg_left w1 k0.le).trans ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by unfold κ; norm_num) g0.le
    have w3 : κ * gap m ≤ 1 / 100 * gap m := mul_le_mul_of_nonneg_right (k1.trans (by norm_num)) g0.le
    have hj := ulp_gap (n := m) (X := X) 1 (by
      rcases in_gaps m with ⟨-, e⟩ | ⟨e, -⟩
      · exact .inl e
      · refine .inr (le_trans ?_ h2)
        have := mul_nonneg q0 g0.le
        norm_num
        linarith only [e, w2, this, g0]) X0
    rw [pow_one] at hj
    have lo : wordVal m < X → X - wordVal m ≤ 15 / 2 * ulp X := fun l => by
      have := ulp_gap (n := m) (X := X) 0 (by
        rcases in_gaps m with ⟨-, e⟩ | ⟨e, -⟩
        · exact .inl e
        · refine .inr (le_trans ?_ l.le)
          rw [e]; refine mul_le_mul_of_nonneg_right ?_ g0.le
          norm_num) X0
      linarith only [this, h3, w2, w3, g0, u0]
    refine ⟨?_, fun l => by rw [abs_of_neg (by linarith only [l])]; linarith only [lo l], fun l => ?_⟩
    · rcases lt_or_ge (wordVal m) X with l | l
      · rw [abs_of_neg (by linarith only [l])]; linarith only [lo l, u0]
      · rw [abs_of_nonneg (by linarith only [l])]; linarith only [h2, w2, hj, g0]
    · have b : gap m ≤ 1 / 2 ^ 54 := by
        refine (zpow_le_zpow_right₀ (by norm_num) (?_ : _ ≤ (-54 : ℤ))).trans (le_of_eq (by norm_num))
        unfold cap at h1; omega
      norm_num at b w1 l
      linarith only [b, w1, w2, w3, h3, l, g0]
  · refine ⟨m + 1, by rw [E false (decide_eq_false c), ite_eq_right (by decide), hn], h1, ?_⟩
    have c' : (8 : ℝ) ≤ ((m % 2 ^ 52 : ℕ) : ℝ) := by exact_mod_cast not_lt.1 c
    have w1 : wordVal m ≤ 2 ^ 53 * gap m := by
      rcases in_gaps m with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> refine mul_le_mul_of_nonneg_right ?_ g0.le <;> linarith only [q]
    have w2 : κ * wordVal m ≤ 699 / 100 * gap m := by
      refine (mul_le_mul_of_nonneg_left w1 k0.le).trans ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by unfold κ; norm_num) g0.le
    have w3 : κ * gap m ≤ 1 / 100 * gap m := mul_le_mul_of_nonneg_right (k1.trans (by norm_num)) g0.le
    have hj := ulp_gap (n := m) (X := X) 0 (by
      rcases in_gaps m with ⟨-, e⟩ | ⟨e, -⟩
      · exact .inl e
      · refine .inr (le_trans ?_ h2)
        have := mul_le_mul_of_nonneg_right c' g0.le
        norm_num
        linarith only [e, w2, this, g0]) X0
    rw [pow_zero, one_mul] at hj
    rw [nx]
    have half : wordVal m + gap m ≤ 1 / 2 := by
      rw [← nx]
      refine (wordVal_le (show m + 1 ≤ cap from h1)).trans (le_of_eq ?_)
      unfold wordVal wordAbs cap; norm_num
    rcases lt_or_ge (wordVal m + gap m) X with l | l
    · rw [abs_of_neg (by linarith only [l])]
      exact ⟨by linarith only [h3, w2, w3, hj, u0], fun _ => by linarith only [h3, w2, w3, hj, u0], fun _ => by
        have := mul_le_mul_of_nonneg_left half k0.le
        rw [show κ * (1 / 2) = 699 / 100 / 2 ^ 54 by unfold κ; norm_num] at this
        norm_num at this ⊢
        linarith only [h3, this]⟩
    · rw [abs_of_nonneg (by linarith only [l])]
      exact ⟨by linarith only [h2, w2, hj, u0], fun k => absurd k (not_lt.2 l), fun k => by
        rw [show wordVal m + gap m - X = 0 by linarith only [k, l, half]]; positivity⟩

end Mathri.Special.BetaincInv.F64
