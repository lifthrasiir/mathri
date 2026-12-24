/-
Fast2Sum at any magnitude: `ddl_first_exact` (`A - RN(A + B)` is a grid point for `|B| ≤ |A|`,
with no lower bound on `A`) and `ddl_f2s` (the pair `(RN(a + b), b - (s - a))` is exact, its low
part at most `2^-52` of its high part). The first three lemmas are copies of private lemmas of
`Mathri.F64.TwoSum`.
-/
module

public import Mathri.F64.Ops
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.Err

@[expose] public section

namespace Mathri.F64


open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- One rounding, with `η = 2^-1075` as a numeral. -/
theorem rn75 (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1075 := by
  have h := roundAt_err z
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : η = 1 / 2 ^ 1075 := by unfold η; norm_num
  rwa [hu, hη] at h

private theorem ddl_onGrid_add_small {A B : ℝ} (hA : OnGrid A) (hB : OnGrid B)
    (h : |A + B| < 2 ^ (-1021 : ℤ)) : OnGrid (A + B) := by
  have int : ∀ x : ℝ, OnGrid x → ∃ n : ℤ, x = n * 2 ^ (-1074 : ℤ) := by
    rintro x ⟨m, e, rfl, -, he⟩
    refine ⟨m * 2 ^ (e + 1074).toNat, ?_⟩
    push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 2; omega
  obtain ⟨a, ha⟩ := int A hA
  obtain ⟨b, hb⟩ := int B hB
  have e : A + B = ((a + b : ℤ) : ℝ) * 2 ^ (-1074 : ℤ) := by rw [ha, hb]; push_cast; ring
  rw [e] at h ⊢
  refine onGrid_of_int _ _ ?_ le_rfl
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (-1074 : ℤ) by positivity)] at h
  have e2 : (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ (53 : ℕ) * 2 ^ (-1074 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  rw [e2] at h
  have := lt_of_mul_lt_mul_right h (by positivity)
  rw [← Int.cast_abs] at this; exact_mod_cast this

private theorem rneg (x : ℝ) : Model.roundAt fmt (-x) = -Model.roundAt fmt x := by
  rw [Model.roundAt_neg]; rfl

private theorem ddOnGrid_half {A : ℝ} (hA : OnGrid A) (h : 2 ^ (-1021 : ℤ) ≤ |A|) :
    OnGrid (A / 2) := by
  obtain ⟨m, e, rfl, hm, he⟩ := hA
  rcases eq_or_lt_of_le he with rfl | he'
  · exfalso
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (-1074 : ℤ) by positivity)] at h
    have e2 : (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ (53 : ℕ) * 2 ^ (-1074 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    rw [e2] at h
    have := le_of_mul_le_mul_right h (by positivity)
    rw [← Int.cast_abs] at this
    have : (2 : ℤ) ^ 53 ≤ |m| := by exact_mod_cast this
    omega
  · refine ⟨m, e - 1, ?_, hm, by omega⟩
    rw [zpow_sub_one₀ (by norm_num)]; ring

/-- The first step of Fast2Sum is exact for `|B| ≤ |A|`, at any magnitude. -/
theorem ddl_first_exact {A B : ℝ} (hA : OnGrid A) (hB : OnGrid B) (h : |B| ≤ |A|) :
    OnGrid (A - Model.roundAt fmt (A + B)) := by
  wlog hA0 : 0 ≤ A generalizing A B
  · have hA1 : 0 ≤ -A := by linarith only [hA0]
    have := this (onGrid_neg hA) (onGrid_neg hB) (by rwa [abs_neg, abs_neg]) hA1
    rw [show -A + -B = -(A + B) by ring, rneg,
      show -A - -Model.roundAt fmt (A + B) = -(A - Model.roundAt fmt (A + B)) by ring] at this
    simpa using onGrid_neg this
  rw [abs_of_nonneg hA0] at h
  have hBu := (le_abs_self B).trans h
  have hBl := neg_le.1 ((neg_le_abs B).trans h)
  have done : ∀ s : ℝ, s = Model.roundAt fmt (A + B) → s ≤ 2 * A → A ≤ 2 * s →
      OnGrid (A - Model.roundAt fmt (A + B)) := by
    intro s hs h1 h2
    have g : OnGrid s := hs ▸ onGrid_roundAt _
    have st := sterbenz hA g h2 h1
    rw [← hs, ← st]; exact onGrid_roundAt _
  have g2 : OnGrid (2 * A) := onGrid_two_mul hA
  have upper : Model.roundAt fmt (A + B) ≤ 2 * A := by
    have := Model.roundAt_mono fmt (show A + B ≤ 2 * A by linarith only [hBu])
    rwa [roundAt_of_onGrid g2] at this
  by_cases hB0 : 0 ≤ B
  · have lower : A ≤ Model.roundAt fmt (A + B) := by
      have := Model.roundAt_mono fmt (show A ≤ A + B by linarith only [hB0])
      rwa [roundAt_of_onGrid hA] at this
    exact done _ rfl upper (by linarith only [lower, hA0])
  have exact_of : OnGrid (A + B) → OnGrid (A - Model.roundAt fmt (A + B)) := by
    intro g
    rw [roundAt_of_onGrid g, show A - (A + B) = -B by ring]
    exact onGrid_neg hB
  by_cases hbig : A ≤ 2 * -B
  · have st := sterbenz hA (onGrid_neg hB) hbig (by linarith only [hBl, hA0])
    rw [sub_neg_eq_add] at st
    exact exact_of (st ▸ onGrid_roundAt _)
  rw [not_le] at hbig
  by_cases hsm : |A + B| < 2 ^ (-1021 : ℤ)
  · exact exact_of (ddl_onGrid_add_small hA hB hsm)
  have hA2 : 2 ^ (-1021 : ℤ) ≤ |A| := by
    rw [abs_of_nonneg hA0]
    rw [not_lt, abs_of_nonneg (by linarith only [hbig, hA0])] at hsm
    linarith only [hsm, hB0]
  have gh := ddOnGrid_half hA hA2
  have lower : A / 2 ≤ Model.roundAt fmt (A + B) := by
    have := Model.roundAt_mono fmt (show A / 2 ≤ A + B by linarith only [hbig])
    rwa [roundAt_of_onGrid gh] at this
  exact done _ rfl upper (by linarith only [lower])


/-- **Fast2Sum** `(s, b - (s - a))`, `s = RN(a + b)`, for `|b| ≤ |a|` or a sum below `2^-1021`:
exact, and the low part at most `2^-52` of the high part. -/
theorem ddl_f2s {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ 60)
    (hab : |val b| ≤ |val a| ∨ |val a + val b| < 2 ^ (-1021 : ℤ)) :
    Fin64 (a + b) ∧ Fin64 (b - (a + b - a)) ∧ val (a + b) = Model.roundAt fmt (val a + val b) ∧
      val (a + b) + val (b - (a + b - a)) = val a + val b ∧
      |val (b - (a + b - a))| ≤ |val (a + b)| / 2 ^ 52 := by
  have ga := onGrid_val fa
  have gb := onGrid_val fb
  have hb : |val b| ≤ 2 ^ 61 := by
    rcases hab with h | h
    · exact h.trans (ha.trans (by norm_num))
    · have h1 := abs_sub_abs_le_abs_sub (val b) (-val a)
      rw [sub_neg_eq_add, add_comm, abs_neg] at h1
      have h2 : (2 : ℝ) ^ (-1021 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ 60 + 1 ≤ 2 ^ 61 := by norm_num
      linarith only [h1, h, h2, ha, h3]
  have hs0 : |val a + val b| ≤ 2 ^ 62 := by
    have := abs_add_le (val a) (val b)
    have h3 : (2 : ℝ) ^ 60 + 2 ^ 61 ≤ 2 ^ 62 := by norm_num
    linarith only [this, ha, hb, h3]
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have fs : Fin64 (a + b) := add_fin fa fb (by linarith only [hs0, big])
  have vs := add_val fs
  set S := val (a + b) with hS
  have es := rn75 (val a + val b)
  rw [← vs] at es
  have hSb : |S| ≤ 2 ^ 63 := by
    have := abs_le_of_sub es
    have h1 : (1 : ℝ) / 2 ^ 53 * |val a + val b| ≤ 2 ^ 9 := by
      have := mul_le_mul_of_nonneg_left hs0 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
      linarith only [this]
    have h2 : (2 : ℝ) ^ 62 + 2 ^ 9 + 1 / 2 ^ 1075 ≤ 2 ^ 63 := by norm_num
    linarith only [this, hs0, h1, h2]
  -- the first step is exact
  have g1 : OnGrid (val a - S) := by
    rcases hab with h | h
    · rw [vs]; exact ddl_first_exact ga gb h
    · have g := ddl_onGrid_add_small ga gb h
      rw [vs, roundAt_of_onGrid g, show val a - (val a + val b) = -val b by ring]
      exact onGrid_neg gb
  have g1' : OnGrid (S - val a) := by
    have := onGrid_neg g1; rwa [neg_sub] at this
  have fd : Fin64 (a + b - a) := sub_fin fs fa (by
    have := abs_sub S (val a)
    have h3 : (2 : ℝ) ^ 63 + 2 ^ 60 ≤ 2 ^ 64 := by norm_num
    linarith only [this, hSb, ha, h3, big])
  have vd : val (a + b - a) = S - val a := sub_exact fd g1'
  have g2 : OnGrid (val b - val (a + b - a)) := by
    rw [vd, show val b - (S - val a) = val a + val b - S by ring, vs]
    exact add_err_onGrid ga gb
  have fl : Fin64 (b - (a + b - a)) := sub_fin fb fd (by
    rw [vd]
    have h1 := abs_sub (val b) (S - val a)
    have h2 := abs_sub S (val a)
    have h3 : (2 : ℝ) ^ 61 + 2 ^ 63 + 2 ^ 60 ≤ 2 ^ 64 := by norm_num
    linarith only [h1, h2, hb, hSb, ha, h3, big])
  have vl : val (b - (a + b - a)) = val a + val b - S := by
    rw [sub_exact fl g2, vd]; ring
  refine ⟨fs, fl, vs, by rw [vl]; ring, ?_⟩
  rw [vl]
  by_cases hsm : |val a + val b| < 2 ^ (-1021 : ℤ)
  · have g := ddl_onGrid_add_small ga gb hsm
    have e : S = val a + val b := by rw [vs, roundAt_of_onGrid g]
    rw [e, sub_self, abs_zero]
    positivity
  · rw [not_lt] at hsm
    have hη : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 54 * 2 ^ (-1021 : ℤ) := by
      rw [show (2 : ℝ) ^ (-1021 : ℤ) = 1 / 2 ^ 1021 by norm_num]; norm_num
    have hη' := mul_le_mul_of_nonneg_left hsm (show (0 : ℝ) ≤ 1 / 2 ^ 54 by norm_num)
    rw [abs_sub_comm] at es
    have h1 := abs_sub_abs_le_abs_sub (val a + val b) S
    rw [div_eq_mul_one_div, mul_comm]
    have h0 := abs_nonneg (val a + val b)
    linarith only [es, hη, hη', h1, h0]

end Mathri.F64
