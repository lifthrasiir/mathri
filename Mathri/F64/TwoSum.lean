/-
**2Sum** (`t2s`), exact at any magnitudes up to `2^900` (`twoSum_real` on grid points,
`t2s_spec`), the first step of Fast2Sum (`ddl_first_exact`) and sums below `2^-1021`
(`onGrid_add_small`), with the rounding bounds of one operation up to `2^1000` (`rerr`, `op_add`,
`op_sub`, `op_mul`).
-/
module

public import Mathri.F64.EFT
public import Mathri.F64.Err
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem η_le' : η ≤ 1 / 2 ^ 1000 := by
  rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- A rounding error with `u = 2^-53` and `η ≤ 2^-1000`. -/
theorem rerr (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000 := by
  have h := roundAt_err z
  have := η_le'
  rw [u_eq] at h; norm_num at h ⊢; linarith only [h, this]

/-- 2Sum. -/
def t2s (a b : Binary64) : Binary64 × Binary64 :=
  let s := a + b
  let bb := s - a
  (s, (a - (s - bb)) + (b - bb))

theorem big900 : (2 : ℝ) ^ 1000 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

theorem op_add {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a + val b| ≤ 2 ^ 1000) :
    Fin64 (a + b) ∧ val (a + b) = Model.roundAt fmt (val a + val b) ∧
      |val (a + b) - (val a + val b)| ≤ 1 / 2 ^ 53 * |val a + val b| + 1 / 2 ^ 1000 := by
  have f := add_fin fa fb (h.trans big900)
  have v := add_val f
  exact ⟨f, v, by rw [v]; exact rerr _⟩

theorem op_sub {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a - val b| ≤ 2 ^ 1000) :
    Fin64 (a - b) ∧ val (a - b) = Model.roundAt fmt (val a - val b) ∧
      |val (a - b) - (val a - val b)| ≤ 1 / 2 ^ 53 * |val a - val b| + 1 / 2 ^ 1000 := by
  have f := sub_fin fa fb (h.trans big900)
  have v := sub_val f
  exact ⟨f, v, by rw [v]; exact rerr _⟩

theorem op_mul {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a * val b| ≤ 2 ^ 1000) :
    Fin64 (a * b) ∧ val (a * b) = Model.roundAt fmt (val a * val b) ∧
      |val (a * b) - val a * val b| ≤ 1 / 2 ^ 53 * |val a * val b| + 1 / 2 ^ 1000 := by
  have f := mul_fin fa fb (h.trans big900)
  have v := mul_val f
  exact ⟨f, v, by rw [v]; exact rerr _⟩

/-- A binary64 value of magnitude below `2^-1021` that is a sum of two is exact. -/
theorem onGrid_add_small {A B : ℝ} (hA : OnGrid A) (hB : OnGrid B)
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

private theorem tsRneg (x : ℝ) : Model.roundAt fmt (-x) = -Model.roundAt fmt x := by
  rw [Model.roundAt_neg]; rfl

private theorem tsOnGrid_half {A : ℝ} (hA : OnGrid A) (h : 2 ^ (-1021 : ℤ) ≤ |A|) :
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
    rw [show -A + -B = -(A + B) by ring, tsRneg,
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
  · exact exact_of (onGrid_add_small hA hB hsm)
  have hA2 : 2 ^ (-1021 : ℤ) ≤ |A| := by
    rw [abs_of_nonneg hA0]
    rw [not_lt, abs_of_nonneg (by linarith only [hbig, hA0])] at hsm
    linarith only [hsm, hB0]
  have gh := tsOnGrid_half hA hA2
  have lower : A / 2 ≤ Model.roundAt fmt (A + B) := by
    have := Model.roundAt_mono fmt (show A / 2 ≤ A + B by linarith only [hbig])
    rwa [roundAt_of_onGrid gh] at this
  exact done _ rfl upper (by linarith only [lower])

/-- **2Sum** on grid points of real numbers. -/
theorem twoSum_real {A B : ℝ} (hA : OnGrid A) (hB : OnGrid B) :
    let s := Model.roundAt fmt (A + B)
    let bb := Model.roundAt fmt (s - A)
    Model.roundAt fmt (Model.roundAt fmt (A - Model.roundAt fmt (s - bb)) +
      Model.roundAt fmt (B - bb)) = A + B - s := by
  intro s bb
  have gs : OnGrid s := onGrid_roundAt _
  have gz : OnGrid (A + B - s) := add_err_onGrid hA hB
  have fin : ∀ da db : ℝ, da + db = A + B - s → Model.roundAt fmt (da + db) = A + B - s := by
    intro da db h; rw [h, roundAt_of_onGrid gz]
  by_cases hcase : |B| ≤ |A|
  · have g1 := ddl_first_exact hA hB hcase
    have gsa : OnGrid (s - A) := by rw [show s - A = -(A - s) by ring]; exact onGrid_neg g1
    have ebb : bb = s - A := roundAt_of_onGrid gsa
    rw [ebb, show s - (s - A) = A by ring, roundAt_of_onGrid hA, sub_self,
      show B - (s - A) = A + B - s by ring, roundAt_of_onGrid gz,
      show Model.roundAt fmt (0 : ℝ) = 0 from roundAt_of_onGrid onGrid_zero]
    exact fin _ _ (by ring)
  have hlt : |A| < |B| := not_le.1 hcase
  by_cases hz : A + B - s = 0
  · have es : s = A + B := by linarith only [hz]
    have ebb : bb = B := by
      show Model.roundAt fmt (s - A) = B
      rw [es, show A + B - A = B by ring, roundAt_of_onGrid hB]
    rw [ebb, es, show A + B - B = A by ring, roundAt_of_onGrid hA, sub_self, sub_self,
      show Model.roundAt fmt (0 : ℝ) = 0 from roundAt_of_onGrid onGrid_zero, add_zero,
      show Model.roundAt fmt (0 : ℝ) = 0 from roundAt_of_onGrid onGrid_zero]
    ring
  -- `B > 0` without loss of generality
  clear fin gz gs
  wlog hB0 : 0 < B generalizing A B
  · have hB1 : 0 < -B := by
      have : B ≠ 0 := by rintro rfl; simp at hlt; linarith only [hlt, abs_nonneg A]
      rcases lt_or_gt_of_ne this with h | h
      · linarith only [h]
      · exact absurd h hB0
    have neg := tsRneg
    have es : Model.roundAt fmt (-A + -B) = -s := by
      rw [show -A + -B = -(A + B) by ring, neg]
    have := this (onGrid_neg hA) (onGrid_neg hB) (by rwa [abs_neg, abs_neg])
      (by rwa [abs_neg, abs_neg]) (by rw [es]; intro h; exact hz (by linarith only [h])) hB1
    simp only [es] at this
    rw [show -s - -A = -(s - A) by ring, neg,
      show -s - -Model.roundAt fmt (s - A) = -(s - Model.roundAt fmt (s - A)) by ring, neg,
      show -A - -Model.roundAt fmt (s - Model.roundAt fmt (s - A)) =
        -(A - Model.roundAt fmt (s - Model.roundAt fmt (s - A))) by ring, neg,
      show -B - -Model.roundAt fmt (s - A) = -(B - Model.roundAt fmt (s - A)) by ring, neg,
      ← neg_add, neg] at this
    linear_combination -this
  have gz : OnGrid (A + B - s) := add_err_onGrid hA hB
  have gs : OnGrid s := onGrid_roundAt _
  rw [abs_of_pos hB0] at hlt
  have hA1 := (le_abs_self A).trans_lt hlt
  have hA2 := neg_lt.1 ((neg_le_abs A).trans_lt hlt)
  -- `A + B` is not exact, so it is large and `A > -B/2`
  have hnex : ¬ OnGrid (A + B) := fun g => hz (by
    show A + B - Model.roundAt fmt (A + B) = 0
    rw [roundAt_of_onGrid g, sub_self])
  have hbig : 2 ^ (-1021 : ℤ) ≤ |A + B| := by
    by_contra h; exact hnex (onGrid_add_small hA hB (not_le.1 h))
  rw [abs_of_pos (by linarith only [hA2])] at hbig
  have hmid : -B < 2 * A := by
    by_contra h
    have st := sterbenz hB (onGrid_neg hA) (by linarith only [h]) (by linarith only [hA2, hB0])
    rw [sub_neg_eq_add, add_comm] at st
    exact hnex (st ▸ onGrid_roundAt _)
  have mono : ∀ x y : ℝ, OnGrid x → x ≤ y → x ≤ Model.roundAt fmt y := by
    intro x y g h
    have := Model.roundAt_mono fmt h
    rwa [roundAt_of_onGrid g] at this
  have mono' : ∀ x y : ℝ, OnGrid y → x ≤ y → Model.roundAt fmt x ≤ y := by
    intro x y g h
    have := Model.roundAt_mono fmt h
    rwa [roundAt_of_onGrid g] at this
  have gP : OnGrid ((2 : ℝ) ^ (-1021 : ℤ)) := by
    simpa using onGrid_of_int 1 (-1021) (by norm_num) (by norm_num)
  have hs0 : 2 ^ (-1021 : ℤ) ≤ s := mono _ _ gP hbig
  have hP0 : (0 : ℝ) < 2 ^ (-1021 : ℤ) := by positivity
  have hsB : s ≤ 2 * B := mono' _ _ (onGrid_two_mul hB) (by linarith only [hA1])
  have hsA : 2 * A ≤ s := by
    rcases le_total 0 A with h | h
    · exact mono _ _ (onGrid_two_mul hA) (by linarith only [hA1])
    · linarith only [h, hs0, hP0]
  have hsA' : -A ≤ s := mono _ _ (onGrid_neg hA) (by linarith only [hmid])
  have gh : OnGrid (s / 2) := tsOnGrid_half gs (by rw [abs_of_pos (hP0.trans_le hs0)]; exact hs0)
  have l1 : s / 2 ≤ bb := mono _ _ gh (by linarith only [hsA])
  have l2 : bb ≤ 2 * s := mono' _ _ (onGrid_two_mul gs) (by linarith only [hsA'])
  -- `s - bb` is exact
  have e1 : Model.roundAt fmt (s - bb) = s - bb :=
    sterbenz gs (onGrid_roundAt _) (by linarith only [l1]) l2
  -- `B - bb` is exact
  have fine : ∀ x : ℝ, |Model.roundAt fmt x - x| ≤ 1 / 2 ^ 53 * |x| + 1 / 2 ^ 1075 := by
    intro x
    have h := round_err x
    have eη : η = 1 / 2 ^ 1075 := by
      show (2 : ℝ) ^ (-1075 : ℤ) = 1 / 2 ^ 1075
      rw [show (-1075 : ℤ) = -((1075 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
    rwa [u_val, eη] at h
  have herr : |s - (A + B)| ≤ 1 / 2 ^ 53 * |A + B| + 1 / 2 ^ 1075 := fine _
  have hB2 : 2 ^ (-1022 : ℤ) ≤ B := by
    have : (2 : ℝ) ^ (-1021 : ℤ) = 2 * 2 ^ (-1022 : ℤ) := by
      rw [show (-1021 : ℤ) = -1022 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    linarith only [this, hbig, hA1]
  have hP : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by
    rw [show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  rw [hP] at hB2
  have htiny : (1 : ℝ) / 2 ^ 1075 ≤ B / 2 ^ 20 := by
    have h5 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1022 / 2 ^ 20 := by
      rw [div_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h6 : (1 : ℝ) / 2 ^ 1022 / 2 ^ 20 ≤ B / 2 ^ 20 :=
      div_le_div_of_nonneg_right hB2 (by positivity)
    exact h5.trans h6
  have hz1 : |s - (A + B)| ≤ B / 4 := by
    have h1 : |A + B| ≤ 2 * B := by
      rw [abs_of_pos (by linarith only [hA2])]; linarith only [hA1]
    linarith only [herr, h1, htiny, hB0]
  have hz2 := abs_le.1 hz1
  have esa : |Model.roundAt fmt (s - A) - (s - A)| ≤ 1 / 2 ^ 53 * |s - A| + 1 / 2 ^ 1075 :=
    fine _
  have hsa : |s - A - B| ≤ B / 4 := by rwa [show s - A - B = s - (A + B) by ring]
  have hsa' := abs_le.1 hsa
  have hsaa : |s - A| ≤ 2 * B := by
    rw [abs_le]; constructor <;> linarith only [hsa'.1, hsa'.2, hB0]
  have hbb := abs_le.1 (show |bb - (s - A)| ≤ B / 8 by
    have := mul_le_mul_of_nonneg_left hsaa (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [esa, this, htiny, hB0])
  have e2 : Model.roundAt fmt (B - bb) = B - bb :=
    sterbenz hB (onGrid_roundAt _)
      (by linarith only [hbb.1, hsa'.1, hB0]) (by linarith only [hbb.2, hsa'.2, hB0])
  -- `A - (s - bb)` is the error of `s - A`
  have g3 : OnGrid (A - (s - bb)) := by
    have := add_err_onGrid gs (onGrid_neg hA)
    rw [← sub_eq_add_neg] at this
    have e : A - (s - bb) = -(s - A - bb) := by ring
    rw [e]; exact onGrid_neg this
  rw [e1, e2, roundAt_of_onGrid g3, show A - (s - bb) + (B - bb) = A - (s - bb) + (B - bb) from rfl]
  rw [show A - (s - bb) + (B - bb) = A + B - s by ring, roundAt_of_onGrid gz]

/-- **2Sum** is exact. -/
theorem t2s_spec {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ 900)
    (hb : |val b| ≤ 2 ^ 900) :
    Fin64 (t2s a b).1 ∧ Fin64 (t2s a b).2 ∧
      val (t2s a b).1 = Model.roundAt fmt (val a + val b) ∧
      val (t2s a b).1 + val (t2s a b).2 = val a + val b := by
  have h9 : (2 : ℝ) ^ 900 * 64 ≤ 2 ^ 1000 := by norm_num
  have h900 : (0 : ℝ) ≤ 2 ^ 900 := by positivity
  have grow : ∀ (x : ℝ) (c M : ℝ), |x| ≤ M → M ≤ 2 ^ 900 * c → c ≤ 64 → |x| ≤ 2 ^ 1000 := by
    intro x c M h1 h2 h3
    have := mul_le_mul_of_nonneg_left h3 h900
    linarith only [h1, h2, this, h9]
  have rn : ∀ (x M : ℝ), |x| ≤ 2 ^ 900 * M → 1 ≤ M → |Model.roundAt fmt x| ≤ 2 ^ 900 * (2 * M) := by
    intro x M h hM
    have h1 := abs_le_of_sub (rerr x)
    have h2 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h3 : (1 : ℝ) / 2 ^ 1000 ≤ 2 ^ 900 * (1 / 2) := by norm_num
    have h4 := mul_le_mul_of_nonneg_left hM h900
    linarith only [h1, h2, h3, h4, h]
  have hab : |val a + val b| ≤ 2 ^ 900 * 2 := by
    have := abs_add_le (val a) (val b); linarith only [this, ha, hb]
  obtain ⟨fs, vs, -⟩ := op_add fa fb (grow _ 2 _ hab le_rfl (by norm_num))
  have hs : |val (a + b)| ≤ 2 ^ 900 * 4 := by
    rw [vs]; exact (rn _ 2 hab (by norm_num)).trans (by norm_num)
  have h1 : |val (a + b) - val a| ≤ 2 ^ 900 * 5 := by
    have := abs_sub (val (a + b)) (val a); linarith only [this, hs, ha]
  obtain ⟨fbb, vbb, -⟩ := op_sub fs fa (grow _ 5 _ h1 le_rfl (by norm_num))
  have hbb : |val (a + b - a)| ≤ 2 ^ 900 * 10 := by
    rw [vbb]; exact (rn _ 5 h1 (by norm_num)).trans (by norm_num)
  have h2 : |val (a + b) - val (a + b - a)| ≤ 2 ^ 900 * 14 := by
    have := abs_sub (val (a + b)) (val (a + b - a)); linarith only [this, hs, hbb]
  obtain ⟨fap, vap, -⟩ := op_sub fs fbb (grow _ 14 _ h2 le_rfl (by norm_num))
  have hap : |val (a + b - (a + b - a))| ≤ 2 ^ 900 * 28 := by
    rw [vap]; exact (rn _ 14 h2 (by norm_num)).trans (by norm_num)
  have h3 : |val a - val (a + b - (a + b - a))| ≤ 2 ^ 900 * 29 := by
    have := abs_sub (val a) (val (a + b - (a + b - a))); linarith only [this, ha, hap]
  obtain ⟨fda, vda, -⟩ := op_sub fa fap (grow _ 29 _ h3 le_rfl (by norm_num))
  have hda : |val (a - (a + b - (a + b - a)))| ≤ 2 ^ 900 * 58 := by
    rw [vda]; exact (rn _ 29 h3 (by norm_num)).trans (by norm_num)
  have h4 : |val b - val (a + b - a)| ≤ 2 ^ 900 * 11 := by
    have := abs_sub (val b) (val (a + b - a)); linarith only [this, hb, hbb]
  obtain ⟨fdb, vdb, -⟩ := op_sub fb fbb (grow _ 11 _ h4 le_rfl (by norm_num))
  have hdb : |val (b - (a + b - a))| ≤ 2 ^ 900 * 22 := by
    rw [vdb]; exact (rn _ 11 h4 (by norm_num)).trans (by norm_num)
  have h5 : |val (a - (a + b - (a + b - a))) + val (b - (a + b - a))| ≤ 2 ^ 1000 := by
    have h := abs_add_le (val (a - (a + b - (a + b - a)))) (val (b - (a + b - a)))
    have h9' : (2 : ℝ) ^ 900 * 80 ≤ 2 ^ 1000 := by norm_num
    linarith only [h, hda, hdb, h9']
  obtain ⟨fe, ve, -⟩ := op_add fda fdb h5
  refine ⟨fs, fe, vs, ?_⟩
  have key := twoSum_real (onGrid_val fa) (onGrid_val fb)
  simp only at key
  show val (a + b) + val (a - (a + b - (a + b - a)) + (b - (a + b - a))) = _
  rw [ve, vda, vdb, vap, vbb, vs, key]; ring

end Mathri.F64
