/-
What the obligations of the small arms (`Mathri.Asinh.AsFit`, `AcFit`, `AtFit`) give, on real
numbers:

* `as_real`: `|sinh(a·w)/a - 1| ≤ ε` to degree 9 puts `a·w` within `(ε + 2^-28)·a` of `arsinh a`,
  since `sinh x - x` grows (`Real.sinh_sub_id_strictMono`);
* `arcosh_two_mul`: `arcosh(1 + 2b²) = 2·arsinh b`;
* `at_series`: `artanh a` is within `a^17/(1 - a)` of `a·thS(a²)`
  (`Real.abs_log_sub_add_sum_range_le`);
* `as_fit`, `ac_fit`, `at_fit`: the same with a tier's obligations, on the polynomials.
-/
module

public import Mathri.Asinh.F32.Pn.Fit
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathri.Real.Sinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

namespace Mathri.Asinh

open Mathri.Log2

/-- `|p - arsinh a| ≤ |sinh p - a|`. -/
private theorem sub_arsinh_le (p a : ℝ) : |p - Real.arsinh a| ≤ |Real.sinh p - a| := by
  have hm := Real.sinh_sub_id_strictMono
  set q := Real.arsinh a
  have hq : Real.sinh q = a := Real.sinh_arsinh a
  rcases le_total q p with h | h
  · have : Real.sinh q - q ≤ Real.sinh p - p := hm.monotone h
    rw [abs_of_nonneg (by linarith only [h]), abs_of_nonneg (by linarith only [this, h, hq])]
    linarith only [this, hq]
  · have : Real.sinh p - p ≤ Real.sinh q - q := hm.monotone h
    rw [abs_of_nonpos (by linarith only [h]), abs_of_nonpos (by linarith only [this, h, hq])]
    linarith only [this, hq]

/-- **`asinh` from `sinh`**: `a·w` within `(ε + 2^-28)·a` of `arsinh a`. -/
private theorem as_real {a w ε : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 3 / 8) (hw0 : 0 ≤ w) (hw : w ≤ 2)
    (hE : |shH w (a ^ 2) - 1| ≤ ε) : |a * w - Real.arsinh a| ≤ (ε + 1 / 2 ^ 28) * a := by
  set p := a * w
  have hp0 : 0 ≤ p := mul_nonneg ha0 hw0
  have hp1 : p ≤ 2 * a := by
    have := mul_le_mul_of_nonneg_left hw ha0; linarith only [this]
  have hT := Mathri.Real.sinh_taylor9 hp0 (by linarith only [hp1, ha])
  have e : p + p ^ 3 / 6 + p ^ 5 / 120 + p ^ 7 / 5040 + p ^ 9 / 362880 = a * shH w (a ^ 2) := by
    simp only [p, shH]; ring
  rw [e] at hT
  have h11 : p ^ 11 / 2 ^ 25 ≤ a / 2 ^ 28 := by
    have h1 : p ^ 11 ≤ (2 * a) ^ 11 := pow_le_pow_left₀ hp0 hp1 11
    have h2 : (2 * a) ^ 11 = 2 ^ 11 * a ^ 10 * a := by ring
    have h3 : a ^ 10 ≤ (3 / 8) ^ 10 := pow_le_pow_left₀ ha0 ha 10
    have h4 : 2 ^ 11 * a ^ 10 * a ≤ 2 ^ 11 * (3 / 8) ^ 10 * a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) ha0
    have h5 : (2 : ℝ) ^ 11 * (3 / 8) ^ 10 * a / 2 ^ 25 ≤ a / 2 ^ 28 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [ha0]
    calc p ^ 11 / 2 ^ 25 ≤ 2 ^ 11 * (3 / 8) ^ 10 * a / 2 ^ 25 := by
          apply div_le_div_of_nonneg_right _ (by norm_num); linarith only [h1, h2, h4]
      _ ≤ a / 2 ^ 28 := h5
  have hs : |Real.sinh p - a| ≤ ε * a + a / 2 ^ 28 := by
    have e2 : Real.sinh p - a = (Real.sinh p - a * shH w (a ^ 2)) + a * (shH w (a ^ 2) - 1) := by
      ring
    rw [e2]
    have := abs_add_le (Real.sinh p - a * shH w (a ^ 2)) (a * (shH w (a ^ 2) - 1))
    rw [abs_mul, abs_of_nonneg ha0] at this
    have h3 := mul_le_mul_of_nonneg_left hE ha0
    linarith only [this, hT, h11, h3]
  have := sub_arsinh_le p a
  linarith only [this, hs]

/-- `arcosh(1 + 2b²) = 2·arsinh b`. -/
private theorem arcosh_two_mul {b : ℝ} (hb : 0 ≤ b) : Real.arcosh (1 + 2 * b ^ 2) = 2 * Real.arsinh b := by
  have h0 : 0 ≤ 2 * Real.arsinh b := by
    have := Real.arsinh_nonneg_iff.2 hb; linarith only [this]
  have hc : Real.cosh (2 * Real.arsinh b) = 1 + 2 * b ^ 2 := by
    rw [Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh]; ring
  rw [← hc, Real.arcosh_cosh h0]

/-- The series of `artanh`: within `a^17/(1 - a)` of `a·thS(a²)`. -/
private theorem at_series {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) :
    |Real.artanh a - a * thS (a ^ 2)| ≤ a ^ 17 / (1 - a) := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := a) (by rw [abs_of_nonneg ha0]; exact ha) 16
  have h2 := Real.abs_log_sub_add_sum_range_le (x := -a)
    (by rw [abs_neg, abs_of_nonneg ha0]; exact ha) 16
  rw [abs_neg, abs_of_nonneg ha0] at h2
  rw [abs_of_nonneg ha0] at h1
  have hd : 0 < 1 - a := by linarith only [ha]
  have hat : Real.artanh a = 1 / 2 * (Real.log (1 + a) - Real.log (1 - a)) := by
    rw [Real.artanh_eq_half_log ⟨by linarith only [ha0], ha.le⟩,
      Real.log_div (by linarith only [ha0]) hd.ne']
  have e1 : Real.log (1 - -a) = Real.log (1 + a) := by ring_nf
  rw [e1] at h2
  set S1 := ∑ i ∈ Finset.range 16, a ^ (i + 1) / ((i : ℝ) + 1)
  set S2 := ∑ i ∈ Finset.range 16, (-a) ^ (i + 1) / ((i : ℝ) + 1)
  have hS : S1 - S2 = 2 * (a * thS (a ^ 2)) := by
    simp only [S1, S2, Finset.sum_range_succ, Finset.sum_range_zero, thS]
    push_cast
    ring
  have e : Real.artanh a - a * thS (a ^ 2) =
      1 / 2 * (S2 + Real.log (1 + a)) - 1 / 2 * (S1 + Real.log (1 - a)) := by
    rw [hat]; linear_combination (1 / 2 : ℝ) * hS
  rw [e]
  have := abs_sub (1 / 2 * (S2 + Real.log (1 + a))) (1 / 2 * (S1 + Real.log (1 - a)))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
  linarith only [this, h1, h2]

/-! ## With the obligations -/

/-- `Q(t)` within `3` of `0` on `|t| ≤ 1/2`, for coefficients at most `3/2`. -/
theorem hornR_small : ∀ (ws : List Nat) (qs : List ℚ), lp32Dec ws qs = true →
    ∀ {t : ℝ}, |t| ≤ 1 / 2 → |hornR (qR qs) t| ≤ 3
  | [], [], _, _, _ => by simp [qR, hornR]
  | [], _ :: _, hd, _, _ => by simp [lp32Dec] at hd
  | _ :: _, [], hd, _, _ => by simp [lp32Dec] at hd
  | w :: ws, q :: qs, hd, t, ht => by
    simp only [lp32Dec, Bool.and_eq_true, decide_eq_true_eq] at hd
    have ih := hornR_small ws qs hd.2 ht
    have hq' : |(q : ℝ)| ≤ 3 / 2 := by
      have h : ((|q| : ℚ) : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hd.1.2
      simpa [Rat.cast_abs] using h
    simp only [qR, List.map_cons, hornR] at ih ⊢
    have := abs_add_le (q : ℝ) (t * hornR (List.map (fun q : ℚ => (q : ℝ)) qs) t)
    rw [abs_mul] at this
    have := mul_le_mul ht ih (abs_nonneg _) (by norm_num)
    linarith

/-- **The small arm of `asinh`**: `a·(1 + a²·Q(a²))` within `(ε + 2^-28)·a` of `arsinh a`. -/
theorem as_fit {ws : List Nat} {Q E : List ℚ} {B ε : ℚ} (h : AsFit ws Q E B ε) (hB : B ≤ 1 / 16)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a ^ 2 ≤ B) :
    |a * (1 + a ^ 2 * hornR (qR Q) (a ^ 2)) - Real.arsinh a| ≤ (ε + 1 / 2 ^ 28) * a := by
  have hB' : (B : ℝ) ≤ 1 / 16 := by
    have := (Rat.cast_le (K := ℝ)).mpr hB; push_cast at this; exact this
  have ht0 : 0 ≤ a ^ 2 := sq_nonneg a
  have ht : a ^ 2 ≤ 1 / 16 := (show a ^ 2 ≤ (B : ℝ) from ha).trans hB'
  have ha4 : a ≤ 3 / 8 := by nlinarith only [ht, ha0]
  have hq := hornR_small ws Q h.dec (t := a ^ 2) (by rw [abs_of_nonneg ht0]; linarith only [ht])
  have hw : |a ^ 2 * hornR (qR Q) (a ^ 2)| ≤ 3 / 16 := by
    rw [abs_mul, abs_of_nonneg ht0]
    have := mul_le_mul ht hq (abs_nonneg _) (by norm_num); linarith only [this]
  have hE := h.bnd (a ^ 2) ⟨ht0, ha⟩
  rw [h.eq] at hE
  exact as_real ha0 ha4 (by linarith only [(abs_le.1 hw).1]) (by linarith only [(abs_le.1 hw).2])
    hE

/-- **The small arm of `acosh`**: `√(2t)·(1 + t·R(t))` within `(ε + 2^-28)·√(2t)` of
`arcosh(1 + t)`. -/
theorem ac_fit {ws : List Nat} {R E : List ℚ} {B ε : ℚ} (h : AcFit ws R E B ε) (hB : B ≤ 1 / 8)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 2 * B) :
    |√(2 * t) * (1 + t * hornR (qR R) t) - Real.arcosh (1 + t)| ≤ (ε + 1 / 2 ^ 28) * √(2 * t) := by
  have hB' : (B : ℝ) ≤ 1 / 8 := by
    have := (Rat.cast_le (K := ℝ)).mpr hB; push_cast at this; exact this
  set b := √(t / 2) with hbd
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = t / 2 := Real.sq_sqrt (by linarith only [ht0])
  have hs : √(2 * t) = 2 * b := by
    rw [hbd, show 2 * t = 2 ^ 2 * (t / 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hac : Real.arcosh (1 + t) = 2 * Real.arsinh b := by
    rw [← arcosh_two_mul hb0, hb2]; ring_nf
  have hu0 : 0 ≤ b ^ 2 := sq_nonneg b
  have hu : b ^ 2 ≤ 1 / 8 := by rw [hb2]; linarith only [ht, hB']
  have hb4 : b ≤ 3 / 8 := by nlinarith only [hu, hb0]
  have hq := hornR_small ws R h.dec (t := t) (by rw [abs_of_nonneg ht0]; linarith only [ht, hB'])
  have hw : |t * hornR (qR R) t| ≤ 3 / 4 := by
    rw [abs_mul, abs_of_nonneg ht0]
    have := mul_le_mul (show t ≤ 1 / 4 by linarith only [ht, hB']) hq (abs_nonneg _) (by norm_num)
    linarith only [this]
  have hE := h.bnd (b ^ 2) ⟨hu0, by rw [hb2]; linarith only [ht]⟩
  rw [h.eq, show 2 * b ^ 2 = t by rw [hb2]; ring] at hE
  have := as_real hb0 hb4 (w := 1 + t * hornR (qR R) t) (by linarith only [(abs_le.1 hw).1])
    (by linarith only [(abs_le.1 hw).2]) hE
  rw [hs, hac]
  have e : 2 * b * (1 + t * hornR (qR R) t) - 2 * Real.arsinh b =
      2 * (b * (1 + t * hornR (qR R) t) - Real.arsinh b) := by ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [this]

/-- **The small arm of `atanh`**: `a·(1 + a²·Q(a²))` within `(ε + 2^-28)·a` of `artanh a`. -/
theorem at_fit {ws : List Nat} {Q D : List ℚ} {B ε : ℚ} (h : AtFit ws Q D B ε) (hB : B ≤ 1 / 16)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a ^ 2 ≤ B) :
    |a * (1 + a ^ 2 * hornR (qR Q) (a ^ 2)) - Real.artanh a| ≤ (ε + 1 / 2 ^ 28) * a := by
  have hB' : (B : ℝ) ≤ 1 / 16 := by
    have := (Rat.cast_le (K := ℝ)).mpr hB; push_cast at this; exact this
  have ht0 : 0 ≤ a ^ 2 := sq_nonneg a
  have ht : a ^ 2 ≤ 1 / 16 := (show a ^ 2 ≤ (B : ℝ) from ha).trans hB'
  have ha4 : a ≤ 1 / 4 := by nlinarith only [ht, ha0]
  have hD := h.bnd (a ^ 2) ⟨ht0, ha⟩
  rw [h.eq] at hD
  have hS := at_series ha0 (by linarith only [ha4])
  have hr : a ^ 17 / (1 - a) ≤ a / 2 ^ 28 := by
    rw [div_le_div_iff₀ (by linarith only [ha4]) (by norm_num)]
    have h3 : a ^ 16 ≤ (1 / 4) ^ 16 := pow_le_pow_left₀ ha0 ha4 16
    have h4 : a ^ 17 = a ^ 16 * a := by ring
    have h5 : (1 / 4 : ℝ) ^ 16 * 2 ^ 30 ≤ 3 / 4 := by norm_num
    nlinarith only [h3, h4, h5, ha0, ha4]
  have e : a * (1 + a ^ 2 * hornR (qR Q) (a ^ 2)) - Real.artanh a =
      a * (1 + a ^ 2 * hornR (qR Q) (a ^ 2) - thS (a ^ 2)) - (Real.artanh a - a * thS (a ^ 2)) := by
    ring
  rw [e]
  have := abs_sub (a * (1 + a ^ 2 * hornR (qR Q) (a ^ 2) - thS (a ^ 2)))
    (Real.artanh a - a * thS (a ^ 2))
  rw [abs_mul, abs_of_nonneg ha0] at this
  have h2 := mul_le_mul_of_nonneg_left hD ha0
  nlinarith only [this, h2, hS, hr]

end Mathri.Asinh
