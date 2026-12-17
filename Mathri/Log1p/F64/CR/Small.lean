/-
The accurate path of the correctly rounded binary64 `log1p` for `2^-54 ≤ |x| < 2^-26`: the series
`log(1 + y) = y - y²/2 + y³/3 - …` to `y⁷`, in integers, and the output (`lpSmall_spec`, axiom
`Mathri.TMD.log1p_tmd_small`).

With `a = |x|` and `u = a·2^106 = M·2^(E - 969)` (an integer below `2^80`), the terms scaled by
`2^224` are `T_k = a^k·2^224/k = u^k·2^(224 - 106k)/k`: `T_1 = u·2^118` and `T_2 = u²·2^11` exactly,
`A_k = ⌊u^k·⌊2^128/k⌋/2^(106k - 96)⌋` within `1 + a^k·2^96` below `T_k` for `k ≥ 3` (`lpSA_bd`).
`N = (A_1 + A_3 + A_5 + A_7) ∓ (A_2 + A_4 + A_6)` (`-` for `x > 0`) is within `2^-161·|log1p x|·2^224`
of `|log1p x|·2^224` (`lpS_series`), and `c64Bits` rounds `N/2^224` with the sign of `x`.
-/
module

public import Mathri.Log1p.F64.CR.TMD
public import Mathri.Atan.F64.CR.Acc
public import Mathri.F64.FixOut
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.Log1p.Real
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `u = |x|·2^106`, from the word of `x` (exponent field at least `969`). -/
def lpSu (w : ℕ) : ℕ := arcM w * 2 ^ (arcE w - 969)

/-- `⌊2^128/k⌋`. -/
def lpSC (k : ℕ) : ℕ := 2 ^ 128 / k

/-- `A_k ≈ u^k·2^(224 - 106k)/k`. -/
def lpSA (u k : ℕ) : ℕ := u ^ k * lpSC k / 2 ^ (106 * k - 96)

/-- The odd terms. -/
def lpSP (u : ℕ) : ℕ := (u * 2 ^ 118 + lpSA u 3) + (lpSA u 5 + lpSA u 7)

/-- The even terms. -/
def lpSQ (u : ℕ) : ℕ := (u ^ 2 * 2 ^ 11 + lpSA u 4) + lpSA u 6

/-- `N ≈ |log1p x|·2^224`. -/
def lpSN (w : ℕ) : ℕ :=
  if arcS w then lpSP (lpSu w) + lpSQ (lpSu w) else lpSP (lpSu w) - lpSQ (lpSu w)

/-- **The accurate path for `2^-54 ≤ |x| < 2^-26`**: the word of `RN(log1p x)`. -/
def lpSmall (w : ℕ) : ℕ := c64Bits (lpSN w) (arcS w)

/-- `A_k` within `1 + a^k·2^96` below `a^k·2^224/k`. -/
theorem lpSA_bd {u k : ℕ} {a : ℝ} (hk : 1 ≤ k) (hu : (u : ℝ) = a * 2 ^ 106) (ha : 0 ≤ a) :
    a ^ k * 2 ^ 224 / k - 1 - a ^ k * 2 ^ 96 ≤ lpSA u k ∧ (lpSA u k : ℝ) ≤ a ^ k * 2 ^ 224 / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set sh := 106 * k - 96 with hsh
  have hpow : ((u ^ k : ℕ) : ℝ) = a ^ k * 2 ^ 96 * 2 ^ sh := by
    push_cast
    rw [hu, mul_pow, ← pow_mul, mul_assoc, ← pow_add, show 106 * k = 96 + sh by omega]
  have hC1 : (lpSC k : ℝ) * k ≤ 2 ^ 128 := by
    have := Nat.div_mul_le_self (2 ^ 128) k
    exact_mod_cast this
  have hC2 : (2 : ℝ) ^ 128 < (lpSC k + 1) * k := by
    have := Nat.lt_div_mul_add (a := 2 ^ 128) (b := k) (by omega)
    have e : 2 ^ 128 / k * k + k = (lpSC k + 1) * k := by unfold lpSC; ring
    rw [e] at this
    exact_mod_cast this
  have hA1 : (lpSA u k : ℝ) * 2 ^ sh ≤ ((u ^ k * lpSC k : ℕ) : ℝ) := by
    have := Nat.div_mul_le_self (u ^ k * lpSC k) (2 ^ sh)
    exact_mod_cast this
  have hA2 : ((u ^ k * lpSC k : ℕ) : ℝ) < ((lpSA u k : ℝ) + 1) * 2 ^ sh := by
    have := Nat.lt_div_mul_add (a := u ^ k * lpSC k) (b := 2 ^ sh) (by positivity)
    have e : u ^ k * lpSC k / 2 ^ sh * 2 ^ sh + 2 ^ sh = (lpSA u k + 1) * 2 ^ sh := by
      unfold lpSA; rw [← hsh]; ring
    rw [e] at this
    exact_mod_cast this
  rw [Nat.cast_mul, hpow] at hA1 hA2
  have hsh0 : (0 : ℝ) < 2 ^ sh := by positivity
  have hak : 0 ≤ a ^ k * 2 ^ 96 := by positivity
  have e1 : (lpSA u k : ℝ) ≤ a ^ k * 2 ^ 96 * lpSC k := by
    have : (lpSA u k : ℝ) * 2 ^ sh ≤ (a ^ k * 2 ^ 96 * lpSC k) * 2 ^ sh := by linarith only [hA1]
    exact le_of_mul_le_mul_right this hsh0
  have e2 : a ^ k * 2 ^ 96 * lpSC k < (lpSA u k : ℝ) + 1 := by
    have : (a ^ k * 2 ^ 96 * lpSC k) * 2 ^ sh < ((lpSA u k : ℝ) + 1) * 2 ^ sh := by linarith only [hA2]
    exact lt_of_mul_lt_mul_right this hsh0.le
  have c1 : (lpSC k : ℝ) ≤ 2 ^ 128 / k := by rw [le_div_iff₀ hk0]; exact hC1
  have c2 : 2 ^ 128 / k - 1 < (lpSC k : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hk0]; exact hC2
  have m1 := mul_le_mul_of_nonneg_left c1 hak
  have m2 := mul_le_mul_of_nonneg_left c2.le hak
  have e3 : a ^ k * 2 ^ 96 * (2 ^ 128 / k) = a ^ k * 2 ^ 224 / k := by ring
  rw [e3] at m1
  rw [mul_sub, e3, mul_one] at m2
  constructor
  · linarith only [m2, e2]
  · linarith only [m1, e1]

/-- Powers of `a ≤ 2^-26`. -/
theorem lpS_pows {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 2 ^ 26) :
    a ^ 3 ≤ a / 2 ^ 52 ∧ a ^ 4 ≤ a / 2 ^ 52 ∧ a ^ 5 ≤ a / 2 ^ 52 ∧ a ^ 6 ≤ a / 2 ^ 52 ∧
      a ^ 7 ≤ a / 2 ^ 52 ∧ a ^ 8 ≤ a / 2 ^ 182 ∧ a ^ 2 ≤ a / 2 ^ 26 := by
  have hle : a ≤ 1 / 2 ^ 26 := ha1.le
  have h2 : a ^ 2 ≤ a / 2 ^ 26 := by
    rw [sq]; have := mul_le_mul_of_nonneg_left hle ha0; linarith only [this]
  have hstep : ∀ n : ℕ, a ^ (n + 1) ≤ a ^ n := fun n => by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg ha0 n) (hle.trans (by norm_num))
  have h3 : a ^ 3 ≤ a / 2 ^ 52 := by
    rw [show a ^ 3 = a ^ 2 * a by ring]
    have := mul_le_mul h2 hle ha0 (by positivity)
    linarith only [this]
  have h4 := (hstep 3).trans h3
  have h5 := (hstep 4).trans h4
  have h6 := (hstep 5).trans h5
  have h7 := (hstep 6).trans h6
  have h8 : a ^ 8 ≤ a / 2 ^ 182 := by
    have hp : a ^ 7 ≤ (1 / 2 ^ 26) ^ 7 := pow_le_pow_left₀ ha0 hle 7
    rw [show a ^ 8 = a * a ^ 7 by ring]
    have := mul_le_mul_of_nonneg_left hp ha0
    have e : a * (1 / 2 ^ 26) ^ 7 = a / 2 ^ 182 := by ring
    linarith only [this, e]
  exact ⟨h3, h4, h5, h6, h7, h8, h2⟩

/-- The series of `log(1 + y)` to `y⁷`, within `2·a⁸`, `a = |y| ≤ 1/2`. -/
private theorem lpS_ser {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 + y ^ 5 / 5 - y ^ 6 / 6 + y ^ 7 / 7)| ≤
      2 * |y| ^ 8 := by
  have hy1 : |-y| < 1 := by rw [abs_neg]; linarith only [hy]
  have h := Real.abs_log_sub_add_sum_range_le hy1 7
  have e : Real.log (1 + y) -
      (y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 + y ^ 5 / 5 - y ^ 6 / 6 + y ^ 7 / 7) =
      (∑ i ∈ Finset.range 7, (-y) ^ (i + 1) / (i + 1)) + Real.log (1 - -y) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add]; push_cast; ring
  rw [e]
  refine h.trans ?_
  rw [abs_neg]
  have h8 : 0 ≤ |y| ^ 8 := by positivity
  rw [div_le_iff₀ (by linarith only [hy]), show (7 : ℕ) + 1 = 8 from rfl]
  nlinarith only [mul_nonneg h8 (show (0 : ℝ) ≤ 1 - 2 * |y| by linarith only [hy])]

/-- The rounding errors of the terms `k ≥ 3`, against `a`. -/
private theorem lpS_terms {a A3 A4 A5 A6 A7 : ℝ} (ha0 : 1 / 2 ^ 54 ≤ a) (ha1 : a < 1 / 2 ^ 26)
    (h3 : a ^ 3 * 2 ^ 224 / 3 - 1 - a ^ 3 * 2 ^ 96 ≤ A3 ∧ A3 ≤ a ^ 3 * 2 ^ 224 / 3)
    (h4 : a ^ 4 * 2 ^ 224 / 4 - 1 - a ^ 4 * 2 ^ 96 ≤ A4 ∧ A4 ≤ a ^ 4 * 2 ^ 224 / 4)
    (h5 : a ^ 5 * 2 ^ 224 / 5 - 1 - a ^ 5 * 2 ^ 96 ≤ A5 ∧ A5 ≤ a ^ 5 * 2 ^ 224 / 5)
    (h6 : a ^ 6 * 2 ^ 224 / 6 - 1 - a ^ 6 * 2 ^ 96 ≤ A6 ∧ A6 ≤ a ^ 6 * 2 ^ 224 / 6)
    (h7 : a ^ 7 * 2 ^ 224 / 7 - 1 - a ^ 7 * 2 ^ 96 ≤ A7 ∧ A7 ≤ a ^ 7 * 2 ^ 224 / 7) :
    |(A3 - A4 + A5 - A6 + A7) -
        (a ^ 3 / 3 - a ^ 4 / 4 + a ^ 5 / 5 - a ^ 6 / 6 + a ^ 7 / 7) * 2 ^ 224| ≤ a * 2 ^ 59 ∧
      |(A3 + A4 + A5 + A6 + A7) -
        (a ^ 3 / 3 + a ^ 4 / 4 + a ^ 5 / 5 + a ^ 6 / 6 + a ^ 7 / 7) * 2 ^ 224| ≤ a * 2 ^ 59 := by
  obtain ⟨p3, p4, p5, p6, p7, -, -⟩ := lpS_pows (by linarith only [ha0]) ha1
  have hone : (5 : ℝ) ≤ a * 2 ^ 58 := by
    have := mul_le_mul_of_nonneg_right ha0 (by norm_num : (0 : ℝ) ≤ 2 ^ 58)
    have e : (1 : ℝ) / 2 ^ 54 * 2 ^ 58 = 16 := by norm_num
    linarith only [this, e]
  have q3 := mul_le_mul_of_nonneg_right p3 (by norm_num : (0 : ℝ) ≤ 2 ^ 96)
  have q4 := mul_le_mul_of_nonneg_right p4 (by norm_num : (0 : ℝ) ≤ 2 ^ 96)
  have q5 := mul_le_mul_of_nonneg_right p5 (by norm_num : (0 : ℝ) ≤ 2 ^ 96)
  have q6 := mul_le_mul_of_nonneg_right p6 (by norm_num : (0 : ℝ) ≤ 2 ^ 96)
  have q7 := mul_le_mul_of_nonneg_right p7 (by norm_num : (0 : ℝ) ≤ 2 ^ 96)
  have e : a / 2 ^ 52 * 2 ^ 96 = a * 2 ^ 44 := by ring
  rw [e] at q3 q4 q5 q6 q7
  have ha : 0 ≤ a * 2 ^ 44 := by
    have : (0 : ℝ) ≤ a := by linarith only [ha0]
    positivity
  have hs : 5 + 5 * (a * 2 ^ 44) ≤ a * 2 ^ 59 := by
    have : a * 2 ^ 58 + 5 * (a * 2 ^ 44) ≤ a * 2 ^ 59 := by
      have : (0 : ℝ) ≤ a := by linarith only [ha0]
      nlinarith only [this]
    linarith only [this, hone]
  constructor
  · rw [abs_le]; constructor
    · linarith only [h3.1, h4.2, h5.1, h6.2, h7.1, q3, q4, q5, q6, q7, hs, ha]
    · linarith only [h3.2, h4.1, h5.2, h6.1, h7.2, q3, q4, q5, q6, q7, hs, ha]
  · rw [abs_le]; constructor
    · linarith only [h3.1, h4.1, h5.1, h6.1, h7.1, q3, q4, q5, q6, q7, hs, ha]
    · linarith only [h3.2, h4.2, h5.2, h6.2, h7.2, q3, q4, q5, q6, q7, hs, ha]

/-- **The series in integers**: within `2^-161·|log(1 ± a)|·2^224`. -/
theorem lpS_series {a A3 A4 A5 A6 A7 : ℝ} (ha0 : 1 / 2 ^ 54 ≤ a) (ha1 : a < 1 / 2 ^ 26)
    (h3 : a ^ 3 * 2 ^ 224 / 3 - 1 - a ^ 3 * 2 ^ 96 ≤ A3 ∧ A3 ≤ a ^ 3 * 2 ^ 224 / 3)
    (h4 : a ^ 4 * 2 ^ 224 / 4 - 1 - a ^ 4 * 2 ^ 96 ≤ A4 ∧ A4 ≤ a ^ 4 * 2 ^ 224 / 4)
    (h5 : a ^ 5 * 2 ^ 224 / 5 - 1 - a ^ 5 * 2 ^ 96 ≤ A5 ∧ A5 ≤ a ^ 5 * 2 ^ 224 / 5)
    (h6 : a ^ 6 * 2 ^ 224 / 6 - 1 - a ^ 6 * 2 ^ 96 ≤ A6 ∧ A6 ≤ a ^ 6 * 2 ^ 224 / 6)
    (h7 : a ^ 7 * 2 ^ 224 / 7 - 1 - a ^ 7 * 2 ^ 96 ≤ A7 ∧ A7 ≤ a ^ 7 * 2 ^ 224 / 7) :
    |((a * 2 ^ 224 + A3 + A5 + A7) - (a ^ 2 * 2 ^ 223 + A4 + A6)) - Real.log (1 + a) * 2 ^ 224| ≤
        |Real.log (1 + a)| * 2 ^ 224 / 2 ^ 161 ∧
      |((a * 2 ^ 224 + A3 + A5 + A7) + (a ^ 2 * 2 ^ 223 + A4 + A6)) - -Real.log (1 + -a) * 2 ^ 224| ≤
        |Real.log (1 + -a)| * 2 ^ 224 / 2 ^ 161 := by
  have ha : 0 ≤ a := by linarith only [ha0]
  obtain ⟨-, -, -, -, -, p8, -⟩ := lpS_pows ha ha1
  obtain ⟨t1, t2⟩ := lpS_terms ha0 ha1 h3 h4 h5 h6 h7
  have hr8 : 2 * a ^ 8 * 2 ^ 224 ≤ a * 2 ^ 43 := by
    have := mul_le_mul_of_nonneg_right p8 (by norm_num : (0 : ℝ) ≤ 2 * 2 ^ 224)
    have e : a / 2 ^ 182 * (2 * 2 ^ 224) = a * 2 ^ 43 := by ring
    linarith only [this, e]
  have hbud : a * 2 ^ 59 + a * 2 ^ 43 ≤ a / 2 * 2 ^ 224 / 2 ^ 161 := by
    have e : a / 2 * 2 ^ 224 / 2 ^ 161 = a * 2 ^ 62 := by ring
    rw [e]; nlinarith only [ha]
  have hy : ∀ y : ℝ, |y| = a → |Real.log (1 + y) -
      (y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 + y ^ 5 / 5 - y ^ 6 / 6 + y ^ 7 / 7)| * 2 ^ 224 ≤
        a * 2 ^ 43 := fun y hya => by
    have := lpS_ser (y := y) (by rw [hya]; linarith only [ha1])
    rw [hya] at this
    have := mul_le_mul_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 2 ^ 224)
    linarith only [this, hr8]
  have hL : ∀ y : ℝ, |y| = a → a / 2 ≤ |Real.log (1 + y)| := fun y hya =>
    log1p_abs_ge (by have := neg_abs_le y; linarith only [this, hya, ha1]) ha hya.ge
      (by linarith only [ha1])
  have hab : ∀ t : ℝ, |t| * 2 ^ 224 = |t * 2 ^ 224| := fun t => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 224)]
  constructor
  · have k := hy a (abs_of_nonneg ha)
    rw [hab] at k
    have m := mul_le_mul_of_nonneg_right (hL a (abs_of_nonneg ha)) (by norm_num : (0 : ℝ) ≤ 2 ^ 224)
    have m' := div_le_div_of_nonneg_right m (by norm_num : (0 : ℝ) ≤ 2 ^ 161)
    have e : ((a * 2 ^ 224 + A3 + A5 + A7) - (a ^ 2 * 2 ^ 223 + A4 + A6)) -
        Real.log (1 + a) * 2 ^ 224 =
        ((A3 - A4 + A5 - A6 + A7) - (a ^ 3 / 3 - a ^ 4 / 4 + a ^ 5 / 5 - a ^ 6 / 6 + a ^ 7 / 7) * 2 ^ 224) -
        (Real.log (1 + a) - (a - a ^ 2 / 2 + a ^ 3 / 3 - a ^ 4 / 4 + a ^ 5 / 5 - a ^ 6 / 6 + a ^ 7 / 7)) *
          2 ^ 224 := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith only [t1, k, hbud, m']
  · have k := hy (-a) (by rw [abs_neg, abs_of_nonneg ha])
    rw [hab] at k
    have m := mul_le_mul_of_nonneg_right (hL (-a) (by rw [abs_neg, abs_of_nonneg ha]))
      (by norm_num : (0 : ℝ) ≤ 2 ^ 224)
    have m' := div_le_div_of_nonneg_right m (by norm_num : (0 : ℝ) ≤ 2 ^ 161)
    have e : ((a * 2 ^ 224 + A3 + A5 + A7) + (a ^ 2 * 2 ^ 223 + A4 + A6)) -
        -Real.log (1 + -a) * 2 ^ 224 =
        ((A3 + A4 + A5 + A6 + A7) - (a ^ 3 / 3 + a ^ 4 / 4 + a ^ 5 / 5 + a ^ 6 / 6 + a ^ 7 / 7) * 2 ^ 224) +
        (Real.log (1 + -a) - (-a - (-a) ^ 2 / 2 + (-a) ^ 3 / 3 - (-a) ^ 4 / 4 + (-a) ^ 5 / 5 -
          (-a) ^ 6 / 6 + (-a) ^ 7 / 7)) * 2 ^ 224 := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [t2, k, hbud, m']

end Mathri.Log1p
