/-
The tables of the fast paths of the binary64 correctly rounded logarithms, on the 128 intervals of
`z` of the binary64 `log2` (`Mathri.Log2.Table`), in base `b` with `L = log b` between the rationals
`Llo` and `Lhi`.

The exponent of `x = 2^k·z` is used as it comes out of the word, `kk = k + 1024`, so the entries hold
`-1024·CH` and `-1024·CL`: with `lh = Lh + 1024·CH` and `ll = Ll + 1024·CL`, an entry satisfies
(`lfEntryOK`):

* `R` a multiple of `2^-7` on an interval below `1`, of `2^-8` on one above, or `1`; `z` is a multiple
  of `2^-53`, `2^-52`, so `z·R - 1` is a multiple of `2^-60`; it is at most `23/4000`, so it is a
  binary64;
* `Lh` a multiple of `2^-42`, `|ll| ≤ 2^-42`, `lh + ll` within `2^-85/L` of `-log R / L`;
* `lh = ll = 0` where `R = 1`; elsewhere `|lh| ≥ 0.0077/L`, larger than the rest `log_b (z·R)`.

`CH + CL ≈ log_b 2` and `C0h + C0l ≈ 1/L` (`lfBaseOK`).
-/
module

public import Mathri.Log2.Table
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `|q·L + a| ≤ ε` at the four corners of `[Llo, Lhi] × [a0, a1]`. -/
def lfNear (Llo Lhi q a0 a1 ε : ℚ) : Bool :=
  decide (|q * Llo + a0| ≤ ε) && decide (|q * Llo + a1| ≤ ε) && decide (|q * Lhi + a0| ≤ ε) &&
    decide (|q * Lhi + a1| ≤ ε)

theorem lfNear_spec {Llo Lhi q a0 a1 ε : ℚ} (h : lfNear Llo Lhi q a0 a1 ε = true) {L a : ℝ}
    (hL : (Llo : ℝ) ≤ L ∧ L ≤ Lhi) (ha : (a0 : ℝ) ≤ a ∧ a ≤ a1) : |(q : ℝ) * L + a| ≤ ε := by
  simp only [lfNear, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have cast : ∀ {x y : ℚ}, |x| ≤ y → |(x : ℝ)| ≤ y := fun h => by exact_mod_cast h
  replace h1 := abs_le.1 (cast h1); replace h2 := abs_le.1 (cast h2)
  replace h3 := abs_le.1 (cast h3); replace h4 := abs_le.1 (cast h4)
  push_cast at h1 h2 h3 h4
  rcases le_total 0 (q : ℝ) with hq | hq
  · have m1 := mul_le_mul_of_nonneg_left hL.1 hq
    have m2 := mul_le_mul_of_nonneg_left hL.2 hq
    exact abs_le.2 ⟨by linarith only [m1, h1.1, ha.1], by linarith only [m2, h4.2, ha.2]⟩
  · have m1 := mul_le_mul_of_nonpos_left hL.1 hq
    have m2 := mul_le_mul_of_nonpos_left hL.2 hq
    exact abs_le.2 ⟨by linarith only [m2, h3.1, ha.1], by linarith only [m1, h2.2, ha.2]⟩

/-- The constants of the base. -/
def lfBaseOK (Llo Lhi ch cl c0h c0l : ℚ) : Bool :=
  decide (69 / 100 ≤ Llo) && decide (Lhi ≤ 24 / 10) && (ch * 2 ^ 42).den == 1 && decide (0 ≤ ch) &&
    decide (ch ≤ 1) && decide (|cl| ≤ 1 / 2 ^ 42) &&
    lfNear Llo Lhi (ch + cl) (-Mathri.Real.ln2Hi) (-Mathri.Real.ln2Lo) (1 / 2 ^ 93) &&
    lfNear Llo Lhi (c0h + c0l) (-1) (-1) (1 / 2 ^ 99) && decide (|c0l| ≤ 1 / 2 ^ 53) &&
    decide (4 / 10 ≤ c0h) && decide (c0h ≤ 3 / 2)

/-- The obligations of the `i`-th entry. -/
def lfEntryOK (Llo Lhi ch cl : ℚ) (i : ℕ) (r lh ll : ℚ) : Bool :=
  decide (7 / 10 ≤ zLo i) && decide (zHi i ≤ 141 / 100) && decide (0 < r) && decide (r ≤ 3 / 2) &&
  (lh * 2 ^ 42).den == 1 && decide (|lh + 1024 * ch| * Lhi ≤ 37 / 100) &&
  decide (|ll + 1024 * cl| ≤ 1 / 2 ^ 42) &&
  lfNear Llo Lhi (lh + 1024 * ch + (ll + 1024 * cl)) (logE 41 r).lo (logE 41 r).hi (1 / 2 ^ 85) &&
  decide (|zLo i * r - 1| ≤ 23 / 4000) && decide (|zHi i * r - 1| ≤ 23 / 4000) &&
  (if r = 1 then decide (lh + 1024 * ch = 0) && decide (ll + 1024 * cl = 0)
  else decide (77 / 10000 ≤ |lh + 1024 * ch| * Llo) &&
    ((decide (zHi i ≤ 1) && (r * 2 ^ 7).den == 1) || (decide (1 ≤ zLo i) && (r * 2 ^ 8).den == 1)))

/-- The three tables under `lfEntryOK`. -/
abbrev lfTabOK (Llo Lhi ch cl : ℚ) (R Lh Ll : List (BitVec 64)) : Bool :=
  l2TabOKP (lfEntryOK Llo Lhi ch cl) R Lh Ll

theorem int_of_den {q : ℚ} {n : ℕ} (h : (q * 2 ^ n).den = 1) :
    ∃ m : ℤ, (q : ℝ) = m * 2 ^ (-(n : ℤ)) := by
  refine ⟨(q * 2 ^ n).num, ?_⟩
  have hq : (((q * 2 ^ n).num : ℚ) : ℝ) = ((q * 2 ^ n : ℚ) : ℝ) :=
    congrArg _ ((Rat.den_eq_one_iff _).1 h)
  push_cast at hq
  rw [hq, zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

theorem lfBase_spec {Llo Lhi ch cl c0h c0l : ℚ} (h : lfBaseOK Llo Lhi ch cl c0h c0l = true) {L : ℝ}
    (hL : (Llo : ℝ) ≤ L ∧ L ≤ Lhi) :
    69 / 100 ≤ L ∧ L ≤ 24 / 10 ∧ (∃ n : ℤ, (ch : ℝ) = n * 2 ^ (-42 : ℤ)) ∧ 0 ≤ (ch : ℝ) ∧ (ch : ℝ) ≤ 1 ∧
      |(cl : ℝ)| ≤ 1 / 2 ^ 42 ∧ |((ch : ℝ) + cl) * L - Real.log 2| ≤ 1 / 2 ^ 93 ∧
      |((c0h : ℝ) + c0l) * L - 1| ≤ 1 / 2 ^ 99 ∧ |(c0l : ℝ)| ≤ 1 / 2 ^ 53 ∧ 4 / 10 ≤ (c0h : ℝ) ∧
      (c0h : ℝ) ≤ 3 / 2 := by
  simp only [lfBaseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace h1 := cast h1; replace h2 := cast h2; replace h4 := cast h4; replace h5 := cast h5
  replace h6 := cast h6; replace h9 := cast h9; replace h10 := cast h10; replace h11 := cast h11
  push_cast at h1 h2 h4 h5 h6 h9 h10 h11
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  have h7' := lfNear_spec h7 hL (a := -Real.log 2)
    ⟨by push_cast; linarith only [l2], by push_cast; linarith only [l1]⟩
  have h8' := lfNear_spec h8 hL (a := -1) ⟨by push_cast; exact le_rfl, by push_cast; exact le_rfl⟩
  push_cast at h7' h8'
  exact ⟨h1.trans hL.1, hL.2.trans h2, int_of_den h3, h4, h5, h6, h7', h8', h9, h10, h11⟩

/-- `z·R - 1`, for `z` in the interval, is a binary64. -/
private theorem v_grid {z : ℝ} {r : ℚ} {n : ℕ} {E : ℤ} (hz : OnGrid z) (hE : (2 : ℝ) ^ E ≤ |z|)
    (hr : (r * 2 ^ n).den = 1) (he : E - 52 - n = -60) :
    ∃ m : ℤ, z * r - 1 = m * 2 ^ (-60 : ℤ) := by
  obtain ⟨a, ha⟩ := exists_int_of_le hz E hE
  obtain ⟨b, hb⟩ := int_of_den hr
  refine ⟨a * b - 2 ^ 60, ?_⟩
  have e : (2 : ℝ) ^ (E - 52) * 2 ^ (-(n : ℤ)) = 2 ^ (-60 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1
  rw [ha, hb]
  calc (a : ℝ) * 2 ^ (E - 52) * (b * 2 ^ (-(n : ℤ))) - 1
      = a * b * (2 ^ (E - 52) * 2 ^ (-(n : ℤ))) - 1 := by ring
    _ = _ := by rw [e]; push_cast; rw [sub_mul]; norm_num

/-- **What an entry gives** on real numbers, for `z` in the interval. -/
theorem lfEntry_spec {Llo Lhi ch cl : ℚ} {i : ℕ} {r lh ll : ℚ}
    (h : lfEntryOK Llo Lhi ch cl i r lh ll = true) {L : ℝ} (hL : (Llo : ℝ) ≤ L ∧ L ≤ Lhi) :
    (7 / 10 : ℝ) ≤ zLo i ∧ (zHi i : ℝ) ≤ 141 / 100 ∧ (0 : ℝ) < r ∧ (r : ℝ) ≤ 3 / 2 ∧
      (∃ n : ℤ, (lh : ℝ) = n * 2 ^ (-42 : ℤ)) ∧ |(lh : ℝ) + 1024 * ch| * L ≤ 37 / 100 ∧
      |(ll : ℝ) + 1024 * cl| ≤ 1 / 2 ^ 42 ∧
      |((lh : ℝ) + 1024 * ch + (ll + 1024 * cl)) * L + Real.log r| ≤ 1 / 2 ^ 85 ∧
      (∀ z : ℝ, OnGrid z → (zLo i : ℝ) ≤ z → z < zHi i →
        |z * r - 1| ≤ 23 / 4000 ∧ ∃ m : ℤ, z * r - 1 = m * 2 ^ (-60 : ℤ)) ∧
      ((r = 1 ∧ (lh : ℝ) + 1024 * ch = 0 ∧ (ll : ℝ) + 1024 * cl = 0) ∨
        77 / 10000 ≤ |(lh : ℝ) + 1024 * ch| * L) ∧ ∃ b : ℤ, (r : ℝ) = b * 2 ^ (-8 : ℤ) := by
  unfold lfEntryOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hz1, hz2⟩, hr0⟩, hr1⟩, hld⟩, hlh⟩, hll⟩, hm⟩, hw1⟩, hw2⟩, hc⟩ := h
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  replace hz1 := cast hz1; replace hz2 := cast hz2; replace hr1 := cast hr1; replace hlh := cast hlh
  replace hll := cast hll; replace hw1 := cast hw1; replace hw2 := cast hw2
  push_cast at hz1 hz2 hr1 hlh hll hw1 hw2
  have hln := lfNear_spec hm hL (Mathri.Real.log_mem_logSeries r hr0 41)
  push_cast at hln
  refine ⟨hz1, hz2, hr0', hr1, int_of_den hld,
    (mul_le_mul_of_nonneg_left hL.2 (abs_nonneg _)).trans hlh, hll, hln, fun z hg z1 z2 => ?_, ?_, ?_⟩
  · have hv := (abs_mul_sub_one_le_ends hr0'.le z1 z2.le).trans (max_le hw1 hw2)
    refine ⟨hv, ?_⟩
    have hz0 : (7 : ℝ) / 10 ≤ z := hz1.trans z1
    have hE : (2 : ℝ) ^ (-1 : ℤ) ≤ |z| := by
      rw [abs_of_pos (by linarith only [hz0])]; norm_num; linarith only [hz0]
    by_cases hr : r = 1
    · obtain ⟨a, ha⟩ := exists_int_of_le hg (-1) hE
      refine ⟨a * 2 ^ 7 - 2 ^ 60, ?_⟩
      rw [ha, hr]; push_cast; norm_num; ring
    · simp only [hr, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hc
      rcases hc.2 with ⟨-, hd⟩ | ⟨h1, hd⟩
      · exact v_grid hg hE hd (by norm_num)
      · have h1' := cast h1; push_cast at h1'
        exact v_grid (E := 0) hg (by
          rw [zpow_zero, abs_of_pos (by linarith only [hz0])]; exact h1'.trans z1) hd
          (by norm_num)
  · by_cases hr : r = 1
    · simp only [hr, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact Or.inl ⟨hr, by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩
    · simp only [hr, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
      have h1 := cast hc.1; push_cast at h1
      exact Or.inr (h1.trans (mul_le_mul_of_nonneg_left hL.1 (abs_nonneg _)))
  · by_cases hr : r = 1
    · exact ⟨2 ^ 8, by rw [hr]; norm_num⟩
    · simp only [hr, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hc
      rcases hc.2 with ⟨-, hd⟩ | ⟨-, hd⟩
      · obtain ⟨b, hb⟩ := int_of_den hd
        exact ⟨2 * b, by rw [hb]; push_cast; norm_num; ring⟩
      · obtain ⟨b, hb⟩ := int_of_den hd
        exact ⟨b, by rw [hb]; norm_num⟩

end Mathri.Log
