/-
The binary32 numbers of the output of `log` and `log2`, for the proofs of their strict axioms
(`Mathri.Log.F32.IN.TMDProof`, `Mathri.Log2.F32.IN.TMDProof`).

* `eq_of_near`: two binary32 numbers within `2^-25` of each other, relatively, are equal.
* `decomp`: a binary32 `y` with `2^-24 ≤ |y| < 256` is a point `(2^24 + 2i)·2^(k-48)` of a lane.
* `pt_far`: an input checked by `Mathri.Log.F32.IN.ptOK` has no binary32 within the room of its log.
-/
module

public import Mathri.Log.F32.IN.Cell
public import Mathri.Log.F32.CR.TMDCell
public import Mathri.F32.EFT
public import Mathri.F32.Interval

@[expose] public section

namespace Mathri.Log.F32.IN

open Mathri.F32 Mathri.Log.F32.CR

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange in
/-- A nonzero value has one word. -/
theorem bits_of_val {x y : Binary32} (hv : val x = val y) (h0 : val y ≠ 0) :
    ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits y := by
  have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel x)
    (y := ExecFloat.Binary.toModel y) hv (fun h => h0 (by rw [← hv]; exact h))
  show (ExecFloat.Binary.toModel x).bits.toNat = (ExecFloat.Binary.toModel y).bits.toNat
  rw [this]

/-- Two binary32 numbers within `2^-25·|c|` of each other are equal. -/
private theorem eq_of_near_pos {a c : ℝ} (ha : OnGrid a) (hc : OnGrid c) (hc0 : 0 < c)
    (h : |a - c| ≤ c / 2 ^ 25) : a = c := by
  have h' := abs_le.1 h
  have ha0 : 0 < a := by linarith only [h'.1, hc0]
  have z : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  rcases lt_trichotomy a c with hlt | heq | hgt
  · have := gap ha hc ha0 hlt
    rw [z] at this; linarith only [this, h'.1, hc0]
  · exact heq
  · have := gap hc ha hc0 hgt
    rw [z] at this; linarith only [this, h'.2, hc0]

theorem eq_of_near {a c : ℝ} (ha : OnGrid a) (hc : OnGrid c) (h : |a - c| ≤ |c| / 2 ^ 25) :
    a = c := by
  rcases lt_trichotomy c 0 with hc0 | rfl | hc0
  · have := eq_of_near_pos (onGrid_neg ha) (onGrid_neg hc) (by linarith only [hc0])
      (by rw [show -a - -c = -(a - c) by ring, abs_neg, ← abs_of_neg hc0]; exact h)
    linarith only [this]
  · simp only [abs_zero, zero_div, sub_zero] at h; exact abs_nonpos_iff.1 h
  · exact eq_of_near_pos ha hc hc0 (by rwa [abs_of_pos hc0] at h)

/-- A binary32 `W ≥ 2^-24·(1 - 2^-29)`, `W < 256`, is a point `(2^24 + 2i)·2^(k-48)` of the binade
`2^(k-24)`. -/
theorem decomp {W : ℝ} (hW : OnGrid W) (hlo : (1 - 1 / 2 ^ 29) / 2 ^ 24 ≤ W) (hhi : W < 256) :
    ∃ k i : ℕ, k ≤ 31 ∧ i < 2 ^ 23 ∧ W = (2 ^ 24 + 2 * i) * 2 ^ k / 2 ^ 48 ∧
      (2 : ℝ) ^ ((k : ℤ) - 24) ≤ W := by
  have hW0 : 0 < W := lt_of_lt_of_le (by norm_num) hlo
  set KB := Int.log 2 W
  have h1 : (2 : ℝ) ^ KB ≤ W := Int.zpow_log_le_self (by norm_num) hW0
  have h2 : W < (2 : ℝ) ^ (KB + 1) := Int.lt_zpow_succ_log_self (by norm_num) W
  obtain ⟨n, hn⟩ := exists_int_of_le hW KB (by rwa [abs_of_pos hW0])
  have hp : (0 : ℝ) < 2 ^ (KB - 23) := zpow_pos (by norm_num) _
  have e1 : (2 : ℝ) ^ KB = 2 ^ 23 * 2 ^ (KB - 23) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring
  have e2 : (2 : ℝ) ^ (KB + 1) = 2 ^ 24 * 2 ^ (KB - 23) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring
  have hn1 : (2 : ℝ) ^ 23 ≤ n := by
    rw [e1, hn] at h1; exact le_of_mul_le_mul_right h1 hp
  have hn2 : (n : ℝ) < 2 ^ 24 := by
    rw [e2, hn] at h2; exact lt_of_mul_lt_mul_right h2 hp.le
  have hn1' : (2 : ℤ) ^ 23 ≤ n := by exact_mod_cast hn1
  have hn2' : n < (2 : ℤ) ^ 24 := by exact_mod_cast hn2
  have hKlo : -24 ≤ KB := by
    by_contra hK
    have hn3 : (n : ℝ) ≤ 2 ^ 24 - 1 := by
      have : n ≤ (2 : ℤ) ^ 24 - 1 := by omega
      exact_mod_cast this
    have : (2 : ℝ) ^ (KB + 1) ≤ 2 ^ (-24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [e2] at this
    have h3 : W ≤ (2 ^ 24 - 1) * 2 ^ (KB - 23) := by
      rw [hn]; exact mul_le_mul_of_nonneg_right hn3 hp.le
    norm_num at this h3 hlo
    nlinarith only [this, h3, hlo, hp]
  have hKhi : KB ≤ 7 := by
    by_contra hK
    have : (2 : ℝ) ^ (8 : ℤ) ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, h1, hhi]
  refine ⟨(KB + 24).toNat, (n - 2 ^ 23).toNat, by omega, by omega, ?_, ?_⟩
  · have ei : (((n - 2 ^ 23).toNat : ℕ) : ℝ) = n - 2 ^ 23 := by
      have : ((n - 2 ^ 23).toNat : ℤ) = n - 2 ^ 23 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have ek : (2 : ℝ) ^ (KB + 24).toNat / 2 ^ 48 = 2 ^ (KB - 23) / 2 := by
      have h1' : (2 : ℝ) ^ (KB + 24).toNat = 2 ^ (KB + 24) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      rw [h1', zpow_add₀ two_ne_zero, zpow_sub₀ two_ne_zero]; norm_num; ring
    rw [ei, mul_div_assoc, ek, hn]; ring
  · rw [Int.toNat_of_nonneg (by omega)]; simpa using h1

/-- **The checks of `boundsOK`**: `log x ± t` lie strictly between `±lo` and `±hi`. -/
theorem boundsOK_sound {two neg : Bool} {lo hi xn xd bn bd : ℕ}
    (h : boundsOK two neg lo hi xn xd bn bd = true) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ (bn : ℝ) / bd) :
    expArg neg (if neg then hi else lo) < Real.log ((xn : ℝ) / xd) / lam two - t ∧
      Real.log ((xn : ℝ) / xd) / lam two + t < expArg neg (if neg then lo else hi) := by
  simp only [boundsOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨hb, hxd⟩, hlt⟩, hgt⟩ := h
  exact bounds_sound hb hxd hlt hgt ht0 ht

/-- **The checks of `ptOK`**: `|log x| ± t` lie strictly between `Ng·2^(kk-47)` and
`(Ng+1)·2^(kk-47)`. -/
theorem ptOK_abs {two neg : Bool} {Ng kk xn xd bn bd : ℕ}
    (h : ptOK two neg Ng kk xn xd bn bd = true) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ (bn : ℝ) / bd) :
    2 * (Ng : ℝ) * 2 ^ kk / 2 ^ 48 < |Real.log ((xn : ℝ) / xd) / lam two| - t ∧
      |Real.log ((xn : ℝ) / xd) / lam two| + t < (2 * (Ng : ℝ) + 2) * 2 ^ kk / 2 ^ 48 := by
  simp only [ptOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨-, hb⟩ := h
  have h0 := boundsOK_sound hb ht0 ht
  set L := Real.log ((xn : ℝ) / xd) / lam two
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, expArg, one_mul] at h0
    push_cast at h0
    have : 0 < L := lt_of_le_of_lt (by positivity) (lt_of_lt_of_le h0.1 (by linarith only [ht0]))
    rw [abs_of_pos this]; exact h0
  · simp only [↓reduceIte, expArg, neg_mul, one_mul] at h0
    push_cast at h0
    have : L < 0 := by
      have : (0 : ℝ) ≤ 2 * Ng * 2 ^ kk / 2 ^ 48 := by positivity
      linarith only [h0.2, this, ht0]
    rw [abs_of_neg this]; constructor <;> linarith only [h0.1, h0.2]

/-- No binary32 lies strictly between `Ng·2^(kk-47)` and `(Ng+1)·2^(kk-47)`, `2^23 ≤ Ng`. -/
theorem no_between {Ng kk : ℕ} (hN1 : 2 ^ 23 ≤ Ng) {Z : ℝ} (hZ : OnGrid Z)
    (h1 : 2 * (Ng : ℝ) * 2 ^ kk / 2 ^ 48 < |Z|) (h2 : |Z| < (2 * (Ng : ℝ) + 2) * 2 ^ kk / 2 ^ 48) :
    False := by
  have hNg : (2 : ℝ) ^ 23 ≤ Ng := by exact_mod_cast hN1
  have hz : (2 : ℝ) ^ kk / 2 ^ 48 = 2 ^ ((kk : ℤ) - 24) / 2 ^ 24 := by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast]; norm_num; ring
  have hZg : OnGrid |Z| := by
    rcases abs_choice Z with h | h <;> rw [h]; exacts [hZ, onGrid_neg hZ]
  have hE : (2 : ℝ) ^ ((kk : ℤ) - 24) ≤ |Z| := by
    have : (2 : ℝ) ^ ((kk : ℤ) - 24) ≤ 2 * Ng * 2 ^ kk / 2 ^ 48 := by
      rw [mul_div_assoc, hz]
      have : (0 : ℝ) < 2 ^ ((kk : ℤ) - 24) := zpow_pos (by norm_num) _
      rw [mul_div_assoc']; rw [le_div_iff₀ (by norm_num)]; nlinarith only [this, hNg]
    linarith only [this, h1]
  obtain ⟨n, hn⟩ := exists_int_of_le hZg _ (by rwa [abs_abs])
  have e2 : (2 : ℝ) ^ ((kk : ℤ) - 24 - 23) = 2 * 2 ^ kk / 2 ^ 48 := by
    rw [show (kk : ℤ) - 24 - 23 = kk - 47 by ring, zpow_sub₀ two_ne_zero, zpow_natCast]; norm_num
    ring
  rw [hn, e2] at h1 h2
  have hq : (0 : ℝ) < 2 * 2 ^ kk / 2 ^ 48 := by positivity
  have hB1 : (Ng : ℝ) < n := by
    have : (Ng : ℝ) * (2 * 2 ^ kk / 2 ^ 48) < n * (2 * 2 ^ kk / 2 ^ 48) := by linarith only [h1]
    exact lt_of_mul_lt_mul_right this hq.le
  have hB2 : (n : ℝ) < Ng + 1 := by
    have : (n : ℝ) * (2 * 2 ^ kk / 2 ^ 48) < (Ng + 1) * (2 * 2 ^ kk / 2 ^ 48) := by linarith only [h2]
    exact lt_of_mul_lt_mul_right this hq.le
  have : (Ng : ℤ) < n := by exact_mod_cast hB1
  have : n < (Ng : ℤ) + 1 := by exact_mod_cast hB2
  omega

/-- **An input checked by `ptOK`**: no binary32 lies within `t` of its log. -/
theorem pt_far {two neg : Bool} {Ng kk xn xd bn bd : ℕ}
    (h : ptOK two neg Ng kk xn xd bn bd = true) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ (bn : ℝ) / bd)
    {Y : ℝ} (hY : OnGrid Y) (hb : |Y - Real.log ((xn : ℝ) / xd) / lam two| ≤ t) : False := by
  have hN1 : 2 ^ 23 ≤ Ng := by
    simp only [ptOK, Bool.and_eq_true, Nat.ble_eq] at h; exact h.1.1
  have h1 := ptOK_abs h ht0 ht
  have hY' := abs_sub_abs_le_abs_sub Y (Real.log ((xn : ℝ) / xd) / lam two)
  have hY'' := abs_sub_abs_le_abs_sub (Real.log ((xn : ℝ) / xd) / lam two) Y
  rw [abs_sub_comm] at hY''
  exact no_between (kk := kk) hN1 hY (by linarith only [h1.1, hY'', hb])
    (by linarith only [h1.2, hY', hb])

end Mathri.Log.F32.IN
