/-
Rounding to binary32 from an approximation `N·u` of `v`, `|v - N·u| ≤ 2^23·u`, at the grid
`2^K = 2^s·u`, with the window `2^24` (units of `u`) around the midpoints:

* `pf_near`: when `N` rounded half up from both ends of the window agrees (`P`), `v` lies within
  less than half of `2^K` of `P·2^K`;
* `pf_win`: when they differ, the two are `P₀` and `P₀ + 1`, and the midpoint `(2P₀ + 1)·2^(s-1)` is
  within the window of `N`;
* `pf_mid`: then `v` is that midpoint, by the table-maker's-dilemma bound (`PowFar`);
* `pf_tie`: a midpoint rounds to the even neighbour;
* `roundAt_le_max32`: below the overflow threshold the rounding is at most the largest finite
  value.
-/
module

public import Mathri.Pow.F32.CR.Far
public import Mathri.F32.Bits
public import FloatLib.Numerics.Quantization.Deterministic.ShiftRight
import Mathri.F32.RoundNear

@[expose] public section

namespace Mathri.Pow

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 400
set_option maxRecDepth 10000

/-! ## Half-up rounding of `N` from both ends of the window -/

/-- The floor of a quotient, on both sides, as reals. -/
theorem div_bounds_real (A d : ℕ) (hd : 0 < d) :
    ((A / d : ℕ) : ℝ) * d ≤ A ∧ (A : ℝ) < ((A / d : ℕ) + 1) * d := by
  have h1 : A / d * d ≤ A := Nat.div_mul_le_self A d
  have h2 : A < (A / d + 1) * d := by
    rw [add_mul, one_mul]; have := Nat.lt_div_mul_add (a := A) hd; linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- **Away from every midpoint**: `P·2^s ≤ N - 2^24 + 2^(s-1)` and `N + 2^24 + 2^(s-1) < (P+1)·2^s`
put `v` within less than half of `2^s·u` of `P·2^s·u`. -/
theorem pf_near {v u : ℝ} {N s P : ℕ} (hu : 0 < u) (hs : 25 ≤ s) (hN : 2 ^ 24 ≤ N)
    (h1 : P * 2 ^ s ≤ N - 2 ^ 24 + 2 ^ (s - 1)) (h2 : N + 2 ^ 24 + 2 ^ (s - 1) < (P + 1) * 2 ^ s)
    (hv : |v - N * u| ≤ 2 ^ 23 * u) : |v - P * (2 ^ s * u)| < 2 ^ s * u / 2 := by
  have hS : (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have r1 : (P : ℝ) * 2 ^ s ≤ N - 2 ^ 24 + 2 ^ (s - 1) := by
    have : ((N - 2 ^ 24 + 2 ^ (s - 1) : ℕ) : ℝ) = N - 2 ^ 24 + 2 ^ (s - 1) := by
      rw [Nat.cast_add, Nat.cast_sub hN]; push_cast; ring
    rw [← this]; exact_mod_cast h1
  have r2 : (N : ℝ) + 2 ^ 24 + 2 ^ (s - 1) < (P + 1) * 2 ^ s := by exact_mod_cast h2
  have m1 := mul_le_mul_of_nonneg_right r1 hu.le
  have m2 := mul_lt_mul_of_pos_right r2 hu
  have hv' := abs_le.1 hv
  have e1 : (2 : ℝ) ^ s * u / 2 = 2 ^ (s - 1) * u := by rw [hS]; ring
  rw [e1, abs_lt]
  have hu23 : (0 : ℝ) < 2 ^ 23 * u := by positivity
  constructor <;> nlinarith only [m1, m2, hv'.1, hv'.2, hS, hu23, hu]

/-- **Within the window of a midpoint**: when the two ends round apart, they are `P₀` and `P₀ + 1`
and `(2P₀ + 1)·2^(s-1)` is within `2^24` of `N`. -/
theorem pf_win {N s : ℕ} (hs : 26 ≤ s) (hN : 2 ^ 24 ≤ N)
    (hne : (N + 2 ^ 24 + 2 ^ (s - 1)) / 2 ^ s ≠ (N - 2 ^ 24 + 2 ^ (s - 1)) / 2 ^ s) :
    (N + 2 ^ 24 + 2 ^ (s - 1)) / 2 ^ s = (N - 2 ^ 24 + 2 ^ (s - 1)) / 2 ^ s + 1 ∧
      |(N : ℝ) - (2 * ((N - 2 ^ 24 + 2 ^ (s - 1)) / 2 ^ s : ℕ) + 1) * 2 ^ (s - 1)| ≤ 2 ^ 24 := by
  set P1 := (N + 2 ^ 24 + 2 ^ (s - 1)) / 2 ^ s with hP1
  set P0 := (N - 2 ^ 24 + 2 ^ (s - 1)) / 2 ^ s with hP0
  have hS : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  have hw : 2 ^ 26 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hS0 : 0 < 2 ^ s := by positivity
  have hle : P0 ≤ P1 := Nat.div_le_div_right (by omega)
  have hlt : P0 < P1 := lt_of_le_of_ne hle (Ne.symm hne)
  -- `(P₀ + 1)·2^s ≤ P₁·2^s ≤ N + 2^24 + 2^(s-1)`
  have a1 : P1 * 2 ^ s ≤ N + 2 ^ 24 + 2 ^ (s - 1) := Nat.div_mul_le_self _ _
  have a2 : (P0 + 1) * 2 ^ s ≤ P1 * 2 ^ s := Nat.mul_le_mul_right _ hlt
  -- `N - 2^24 + 2^(s-1) < (P₀ + 1)·2^s`
  have a3 : N - 2 ^ 24 + 2 ^ (s - 1) < (P0 + 1) * 2 ^ s := by
    rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hS0
  have hP : P1 = P0 + 1 := by
    have : P1 * 2 ^ s < (P0 + 2) * 2 ^ s := by
      have e : (P0 + 2) * 2 ^ s = (P0 + 1) * 2 ^ s + 2 ^ s := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  refine ⟨hP, ?_⟩
  have e : (2 * P0 + 1) * 2 ^ (s - 1) = (P0 + 1) * 2 ^ s - 2 ^ (s - 1) := by
    rw [hS]; rw [show (P0 + 1) * (2 * 2 ^ (s - 1)) = (2 * P0 + 1) * 2 ^ (s - 1) + 2 ^ (s - 1) by ring]
    omega
  have b1 : (2 * P0 + 1) * 2 ^ (s - 1) ≤ N + 2 ^ 24 := by omega
  have b2 : N ≤ (2 * P0 + 1) * 2 ^ (s - 1) + 2 ^ 24 := by omega
  rw [abs_le]
  constructor
  · have : ((2 * P0 + 1) * 2 ^ (s - 1) : ℕ) ≤ ((N + 2 ^ 24 : ℕ) : ℝ) := by exact_mod_cast b1
    push_cast at this; linarith only [this]
  · have : (N : ℝ) ≤ ((((2 * P0 + 1) * 2 ^ (s - 1) + 2 ^ 24 : ℕ)) : ℝ) := by exact_mod_cast b2
    push_cast at this; linarith only [this]

/-! ## At a midpoint -/

/-- **`v` is the midpoint**: within `2^25·u` of `(2P₀ + 1)·2^K/2`, `v` rounds apart at `v ∓ 2^-100·v`,
so `PowFar` makes it the midpoint. `hr0`, `hr1` round next to `P₀·2^K` and `(P₀ + 1)·2^K`. -/
theorem pf_mid {v u : ℝ} {N s P0 : ℕ} {K : ℤ} (hu : 0 < u) (hK : (2 : ℝ) ^ K = 2 ^ s * u)
    (hs : 105 ≤ s) (hN1 : 2 ^ 128 ≤ N) (hN2 : N < 2 ^ 129)
    (hm : |(N : ℝ) - (2 * P0 + 1) * 2 ^ (s - 1)| ≤ 2 ^ 24) (hv : |v - N * u| ≤ 2 ^ 23 * u)
    (hfar : PowFar v)
    (hr0 : ∀ z, (P0 : ℝ) * 2 ^ K ≤ z → z < P0 * 2 ^ K + 2 ^ K / 2 →
      Model.roundAt fmt z = P0 * 2 ^ K)
    (hr1 : ∀ z, ((P0 : ℝ) + 1) * 2 ^ K - 2 ^ K / 2 < z → z ≤ ((P0 : ℝ) + 1) * 2 ^ K →
      Model.roundAt fmt z = ((P0 : ℝ) + 1) * 2 ^ K) :
    v = (2 * P0 + 1) * (2 ^ K / 2) := by
  have hS : (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  have hs1 : (2 : ℝ) ^ 104 ≤ 2 ^ (s - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hH : (2 : ℝ) ^ K / 2 = 2 ^ (s - 1) * u := by rw [hK, hS]; ring
  have hN1' : (2 : ℝ) ^ 128 ≤ N := by exact_mod_cast hN1
  have hN2' : (N : ℝ) < 2 ^ 129 := by exact_mod_cast hN2
  have hv' := abs_le.1 hv
  have hm' := abs_le.1 hm
  set b := v / 2 ^ 100 with hb
  -- `2^27·u ≤ b ≤ 2^30·u`
  have hNu1 : 2 ^ 128 * u ≤ N * u := mul_le_mul_of_nonneg_right hN1' hu.le
  have hNu2 : N * u ≤ 2 ^ 129 * u := mul_le_mul_of_nonneg_right hN2'.le hu.le
  have hb1 : 2 ^ 27 * u ≤ b := by
    rw [hb, le_div_iff₀ (by norm_num)]; nlinarith only [hNu1, hv'.1, hu]
  have hb2 : b ≤ 2 ^ 30 * u := by
    rw [hb, div_le_iff₀ (by norm_num)]; nlinarith only [hNu2, hv'.2, hu]
  -- `|v - m| ≤ 2^25·u`
  set m := (2 * (P0 : ℝ) + 1) * (2 ^ K / 2) with hmd
  have hmu : m = (2 * P0 + 1) * 2 ^ (s - 1) * u := by rw [hmd, hH]; ring
  have hm1 := mul_le_mul_of_nonneg_right hm'.1 hu.le
  have hm2 := mul_le_mul_of_nonneg_right hm'.2 hu.le
  have hvm1 : -(2 ^ 25 * u) ≤ v - m := by rw [hmu]; nlinarith only [hm1, hv'.1, hu]
  have hvm2 : v - m ≤ 2 ^ 25 * u := by rw [hmu]; nlinarith only [hm2, hv'.2, hu]
  have hHu : 2 ^ 104 * u ≤ 2 ^ K / 2 := by rw [hH]; exact mul_le_mul_of_nonneg_right hs1 hu.le
  have e0 : m = P0 * 2 ^ K + 2 ^ K / 2 := by rw [hmd]; ring
  have e1 : m = ((P0 : ℝ) + 1) * 2 ^ K - 2 ^ K / 2 := by rw [hmd]; ring
  have r0 := hr0 (v - b) (by linarith only [e0, hvm1, hb2, hHu, hu])
    (by linarith only [e0, hvm2, hb1, hu])
  have r1 := hr1 (v + b) (by linarith only [e1, hvm1, hb1, hu])
    (by linarith only [e1, hvm2, hb2, hHu, hu])
  have hK0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  rcases hfar with h | h
  · rw [r0, r1] at h
    linarith only [h, hK0]
  · rw [r0, r1] at h
    rw [hmd]; linarith only [h]

/-- **A midpoint rounds to the even neighbour**: `(2P₀ + 1)·2^(K-1)` rounds to `P₀·2^K` or
`(P₀ + 1)·2^K`, the one with an even multiplier, in the normal binade or at the subnormal grid. -/
theorem pf_tie {P0 : ℕ} {K : ℤ} (hP : P0 < 2 ^ 24) (hK : -149 ≤ K) (hn : 2 ^ 23 ≤ P0 ∨ K = -149) :
    Model.roundAt fmt ((2 * P0 + 1) * (2 ^ K / 2)) =
      ((if P0 % 2 = 1 then P0 + 1 else P0 : ℕ) : ℝ) * 2 ^ K := by
  have hd := Model.roundAt_dyadic_grid fmt (FloatLib.Numerics.Dyadic.mk false (2 * P0 + 1) (K - 1))
  simp only [FloatLib.Numerics.Dyadic.toReal_mk_false, ite_false, Bool.false_eq_true, one_mul] at hd
  have hfw : (fmt.fracWidth : ℤ) = 23 := by decide
  have hms : fmt.minSubnormalExponent = -149 := by decide
  rw [hfw, hms] at hd
  have hb : Formats.Flocq.bpow FloatLib.Numerics.binaryRadix = fun t : ℤ => (2 : ℝ) ^ t := by
    funext t; simp [Formats.Flocq.bpow, FloatLib.Numerics.binaryRadix, FloatLib.Numerics.Radix.toReal]
  rw [hb] at hd
  simp only at hd
  have hN0 : 2 * P0 + 1 ≠ 0 := by omega
  have hL : (2 * P0 + 1).log2 < 25 := (Nat.log2_lt hN0).2 (by omega)
  have ht : max (((2 * P0 + 1).log2 : ℤ) + (K - 1) - 23) (-149) = K := by
    rcases hn with hn | hn
    · have hL1 : 24 ≤ (2 * P0 + 1).log2 := (Nat.le_log2 hN0).2 (by omega)
      have : (2 * P0 + 1).log2 = 24 := by omega
      rw [this]; omega
    · subst hn; omega
  rw [ht] at hd
  have e : (2 : ℝ) ^ (K - 1) = 2 ^ K / 2 := by
    rw [zpow_sub₀ (by norm_num), zpow_one]
  rw [← e, show (2 * (P0 : ℝ) + 1) = ((2 * P0 + 1 : ℕ) : ℝ) by push_cast; ring, hd]
  unfold Model.roundMantissaAtExponentEven
  rw [ite_eq_left (show K - 1 ≤ K by omega),
    show (K - (K - 1)).toNat = 1 by omega, FloatLib.Numerics.roundShiftRightEven_one]
  congr 2
  have h2 : (2 * P0 + 1) / 2 = P0 := by omega
  by_cases hp : P0 % 2 = 1
  · simp only [show (2 * P0 + 1) % 4 = 3 by omega, hp, h2, ite_true]
  · simp only [show ¬ (2 * P0 + 1) % 4 = 3 by omega, hp, h2, ite_false]

/-! ## The overflow threshold -/

/-- Below the overflow threshold, the rounding is at most the largest finite value. -/
theorem roundAt_le_max32 {v : ℝ} (h : v < ovf32) : Model.roundAt fmt v ≤ max32 := by
  have hmx : max32 = ((2 ^ 24 - 1 : ℕ) : ℤ) * (2 : ℝ) ^ (104 : ℤ) := by
    rw [max32_def]; norm_num
  have hov : ovf32 = max32 + 2 ^ (104 : ℤ) / 2 := by rw [ovf32_def, max32_def]; norm_num
  have hg : OnGrid (((2 ^ 24 - 1 : ℕ) : ℤ) * (2 : ℝ) ^ (104 : ℤ)) :=
    ⟨2 ^ 24 - 1, 104, by push_cast; ring, by norm_num, by norm_num⟩
  rcases le_or_gt v max32 with h1 | h1
  · calc Model.roundAt fmt v ≤ Model.roundAt fmt max32 := Model.roundAt_mono fmt h1
      _ = max32 := by rw [hmx]; exact roundAt_of_onGrid hg
  · rw [hmx]
    refine (roundAt_eq_of_near (roundAt_mul_of_binade (by norm_num) ?_ ?_) hg ?_).le
    · have : (2 : ℝ) ^ ((104 : ℤ) + 23) ≤ max32 := by rw [max32_def]; norm_num
      linarith only [this, h1]
    · have : ovf32 < (2 : ℝ) ^ ((104 : ℤ) + 25) := by rw [ovf32_def]; norm_num
      linarith only [this, h]
    · rw [← hmx, abs_lt]; constructor <;> linarith only [h, h1, hov]

end Mathri.Pow
