/-
The exponent of the accurate path of the correctly rounded binary64 `pow`: `Toff` of `paToff` is
within `3` units of `(2048 + y·log2 x)·2^256`, from the bounds of `paLog_err` on `S1 - S2` and
`|y·log2 x| ≤ 1100`, `|y| < 2^64`.

With `|y| = Y·2^(e - 1075)`, `T = ⌊Y·|S1 - S2|/2^(1139 - e)⌋` is `⌊|y|·|S1 - S2|/2^64⌋`, and with the
sign of `y·(S1 - S2)` it is within one unit of `y·(S1 - S2)/2^64`. That is within
`|y|·|S1 - S2 - L·2^320|/2^64` of `y·L·2^256`: at most `1100·2^-14 + 1` units at the interval of `1`
(`|y| < 2^64`), at most `1100·512·2^43/2^64` elsewhere (`|y| ≤ 1100·512`).
-/
import Mathri.Pow.F64.CR.Acc
import Mathri.F64.Bits

namespace Mathri.Pow

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- **The exponent**: `Toff` within `3` units of `(2048 + y·L)·2^256`, and `T < 2^267`. -/
theorem paToff_err {S1 S2 wy : ℕ} {L yv : ℝ} (hbe1 : 953 ≤ wy / 2 ^ 52 % 2048)
    (hbe2 : wy / 2 ^ 52 % 2048 ≤ 1086)
    (hyv : yv = (if wy / 2 ^ 63 % 2 = 1 then -1 else 1) * ((2 ^ 52 + wy % 2 ^ 52 : ℕ) : ℝ) *
      (2 : ℝ) ^ (((wy / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075))
    (hyL : |yv * L| ≤ 1100)
    (hS : (|(S1 : ℝ) - S2 - L * 2 ^ 320| ≤ |L| * 2 ^ 320 / 2 ^ 270 + 1) ∨
      (1 / 512 ≤ |L| ∧ |(S1 : ℝ) - S2 - L * 2 ^ 320| ≤ 2 ^ 43)) :
    |(paToff S1 S2 wy : ℝ) - (2048 + yv * L) * 2 ^ 256| ≤ 3 ∧ paTAbs S1 S2 wy < 2 ^ 267 := by
  set be := wy / 2 ^ 52 % 2048 with hbed
  set Y := 2 ^ 52 + wy % 2 ^ 52 with hYd
  set S := if S1 < S2 then S2 - S1 else S1 - S2 with hSd
  set D : ℝ := (S1 : ℝ) - S2 with hDd
  have hY0 : (0 : ℝ) < Y := by positivity
  have hY53 : (Y : ℝ) < 2 ^ 53 := by
    have : Y < 2 ^ 53 := by omega
    exact_mod_cast this
  -- `|D| = S`
  have hSD : (S : ℝ) = |D| := by
    rw [hSd, hDd]
    split_ifs with h
    · have h' : (S1 : ℝ) < S2 := by exact_mod_cast h
      rw [Nat.cast_sub h.le, abs_of_neg (by linarith only [h'])]; ring
    · have h' : (S2 : ℝ) ≤ S1 := by exact_mod_cast not_lt.1 h
      rw [Nat.cast_sub (not_lt.1 h), abs_of_nonneg (by linarith only [h'])]
  -- `|y| = Y·2^(be - 1075)`
  set P : ℝ := (2 : ℝ) ^ ((be : ℤ) - 1075) with hPd
  have hP0 : 0 < P := by positivity
  have hay : |yv| = Y * P := by
    rw [hyv, abs_mul, abs_mul]
    split_ifs <;> simp [abs_of_pos hP0, abs_of_pos hY0]
  -- `T = ⌊Y·S/2^(1139 - be)⌋ = ⌊|y|·S/2^64⌋`
  have hsh : (2 : ℝ) ^ (1139 - be) = 2 ^ 64 / P := by
    rw [hPd, ← zpow_natCast, div_eq_mul_inv, ← zpow_neg, show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num,
      ← zpow_add₀ (by norm_num)]
    congr 1; push_cast [show be ≤ 1139 by omega]; ring
  set T := paTAbs S1 S2 wy with hTd
  have hT : T = Y * S / 2 ^ (1139 - be) := rfl
  have hT1 : (T : ℝ) ≤ |yv| * S / 2 ^ 64 := by
    have := Nat.div_mul_le_self (Y * S) (2 ^ (1139 - be))
    rw [← hT] at this
    have h' : (T : ℝ) * (2 : ℝ) ^ (1139 - be) ≤ (Y : ℝ) * S := by exact_mod_cast this
    rw [hsh] at h'
    rw [hay, le_div_iff₀ (by positivity)]
    have : (T : ℝ) * (2 ^ 64 / P) * P = T * 2 ^ 64 := by field_simp
    have h'' := mul_le_mul_of_nonneg_right h' hP0.le
    rw [this] at h''
    linarith only [h'']
  have hT2 : |yv| * S / 2 ^ 64 < T + 1 := by
    have := Nat.lt_div_mul_add (a := Y * S) (show 0 < 2 ^ (1139 - be) by positivity)
    rw [← hT] at this
    have h' : (Y : ℝ) * S < (T + 1) * (2 : ℝ) ^ (1139 - be) := by
      rw [add_mul, one_mul]; exact_mod_cast this
    rw [hsh] at h'
    rw [hay, div_lt_iff₀ (by positivity)]
    have : ((T : ℝ) + 1) * (2 ^ 64 / P) * P = (T + 1) * 2 ^ 64 := by field_simp
    have h'' := mul_lt_mul_of_pos_right h' hP0
    rw [this] at h''
    linarith only [h'']
  -- `|y|·|D - L·2^320|/2^64 ≤ 2`
  have hy64 : |yv| < 2 ^ 64 := by
    rw [hay]
    have hP : P ≤ 2 ^ 11 := by
      rw [hPd, ← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    have : (Y : ℝ) * P ≤ Y * 2 ^ 11 := mul_le_mul_of_nonneg_left hP hY0.le
    nlinarith only [this, hY53]
  have hay0 := abs_nonneg yv
  have hE : |yv| * |D - L * 2 ^ 320| / 2 ^ 64 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    rcases hS with h | ⟨hL, h⟩
    · have h1 := mul_le_mul_of_nonneg_left h hay0
      have e : |yv| * (|L| * 2 ^ 320 / 2 ^ 270 + 1) = |yv * L| * 2 ^ 50 + |yv| := by
        rw [abs_mul]; ring
      have h2 : |yv * L| * 2 ^ 50 ≤ 1100 * 2 ^ 50 := mul_le_mul_of_nonneg_right hyL (by positivity)
      rw [e] at h1
      have h3 : (1100 : ℝ) * 2 ^ 50 + 2 ^ 64 ≤ 2 * 2 ^ 64 := by norm_num
      linarith only [h1, h2, hy64, h3]
    · have hy5 : |yv| ≤ 1100 * 512 := by
        have h1 : |yv| * (1 / 512) ≤ |yv| * |L| := mul_le_mul_of_nonneg_left hL hay0
        rw [← abs_mul] at h1
        linarith only [h1, hyL]
      have h1 := mul_le_mul h hy5 (abs_nonneg _) (by norm_num)
      nlinarith only [h1]
  -- the signed value: `Toff = 2048·2^256 + ε·T` and `y·D = ε·|y|·S`
  have hTle0 : (T : ℝ) ≤ 1102 * 2 ^ 256 := by
    have h1 : |yv| * S / 2 ^ 64 ≤ |yv * L| * 2 ^ 256 + 2 := by
      have e : |yv| * S / 2 ^ 64 = |yv| * |D| / 2 ^ 64 := by rw [hSD]
      have h2 : |D| ≤ |L * 2 ^ 320| + |D - L * 2 ^ 320| := by
        have := abs_add_le (L * 2 ^ 320) (D - L * 2 ^ 320); rwa [add_sub_cancel] at this
      have h3 : |yv| * |D| / 2 ^ 64 ≤ |yv| * |L * 2 ^ 320| / 2 ^ 64 + |yv| * |D - L * 2 ^ 320| / 2 ^ 64 := by
        rw [← add_div, ← mul_add]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hay0) (by positivity)
      have e2 : |yv| * |L * 2 ^ 320| / 2 ^ 64 = |yv * L| * 2 ^ 256 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 320)]; ring
      linarith only [e, h3, e2, hE]
    have h2 : |yv * L| * 2 ^ 256 ≤ 1100 * 2 ^ 256 := mul_le_mul_of_nonneg_right hyL (by positivity)
    linarith only [hT1, h1, h2]
  have hTle : (T : ℝ) ≤ 2048 * 2 ^ 256 := by linarith only [hTle0]
  have hTle' : T ≤ 2048 * 2 ^ 256 := by exact_mod_cast hTle
  have hT267 : T < 2 ^ 267 := by
    have : (T : ℝ) < 2 ^ 267 := by linarith only [hTle0]
    exact_mod_cast this
  refine ⟨?_, hT267⟩
  obtain ⟨ε, hε, hTo, hyD⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (paToff S1 S2 wy : ℝ) = 2048 * 2 ^ 256 + ε * T ∧ yv * D = ε * (|yv| * S) := by
    set A := |yv| with hA
    set sy : ℝ := if wy / 2 ^ 63 % 2 = 1 then -1 else 1 with hsy
    set sD : ℝ := if S1 < S2 then -1 else 1 with hsD
    have hyabs : yv = sy * A := by rw [hay, hyv]; ring
    have hDS : D = sD * (S : ℝ) := by
      rw [hSD, hsD]
      split_ifs with h
      · have : (S1 : ℝ) < S2 := by exact_mod_cast h
        rw [abs_of_neg (by rw [hDd]; linarith)]; ring
      · have : (S2 : ℝ) ≤ S1 := by exact_mod_cast not_lt.1 h
        rw [abs_of_nonneg (by rw [hDd]; linarith)]; ring
    rw [hyabs, hDS]
    unfold paToff paTNeg
    rw [← hTd]
    by_cases h1 : S1 < S2 <;> by_cases h2 : wy / 2 ^ 63 % 2 = 1
    · have e1 : sy = -1 := by rw [hsy, ite_eq_left h2]
      have e2 : sD = -1 := by rw [hsD, ite_eq_left h1]
      refine ⟨1, Or.inl rfl, ?_, by rw [e1, e2]; ring⟩
      simp only [h1, h2, decide_true, bne_self_eq_false, Bool.false_eq_true, ite_false]; push_cast; ring
    · have e1 : sy = 1 := by rw [hsy, ite_eq_right h2]
      have e2 : sD = -1 := by rw [hsD, ite_eq_left h1]
      refine ⟨-1, Or.inr rfl, ?_, by rw [e1, e2]; ring⟩
      simp only [h1, h2, decide_true, decide_false, Bool.bne_false, ite_true]
      rw [Nat.cast_sub hTle']; push_cast; ring
    · have e1 : sy = -1 := by rw [hsy, ite_eq_left h2]
      have e2 : sD = 1 := by rw [hsD, ite_eq_right h1]
      refine ⟨-1, Or.inr rfl, ?_, by rw [e1, e2]; ring⟩
      simp only [h1, h2, decide_true, decide_false, Bool.false_bne, ite_true]
      rw [Nat.cast_sub hTle']; push_cast; ring
    · have e1 : sy = 1 := by rw [hsy, ite_eq_right h2]
      have e2 : sD = 1 := by rw [hsD, ite_eq_right h1]
      refine ⟨1, Or.inl rfl, ?_, by rw [e1, e2]; ring⟩
      simp only [h1, h2, decide_false, bne_self_eq_false, Bool.false_eq_true, ite_false]; push_cast; ring
  -- the sum of the errors
  have hσ : |ε * T - yv * D / 2 ^ 64| ≤ 1 := by
    rw [hyD]
    rcases hε with h | h <;> rw [h] <;> rw [abs_le] <;> constructor <;>
      linarith only [hT1, hT2]
  have e : (paToff S1 S2 wy : ℝ) - (2048 + yv * L) * 2 ^ 256 =
      (ε * T - yv * D / 2 ^ 64) + yv * (D - L * 2 ^ 320) / 2 ^ 64 := by
    rw [hTo]; ring
  rw [e]
  have h3 : |yv * (D - L * 2 ^ 320) / 2 ^ 64| = |yv| * |D - L * 2 ^ 320| / 2 ^ 64 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
  have := abs_add_le (ε * T - yv * D / 2 ^ 64) (yv * (D - L * 2 ^ 320) / 2 ^ 64)
  linarith only [this, hσ, h3, hE]

end Mathri.Pow
