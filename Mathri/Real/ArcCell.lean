/-
Polynomials against `arcsin` on a cell, by computation, near 0 and near 1.

The cell is `a = (C + H·x)/2^S`, `|x| ≤ 1`, within `(0, 1)`; polynomials in `x` are integers in units
of `2^-K` (`Mathri.Poly`). The checks need nothing of how a polynomial was found:

* `invSqrt_close`: `v ≈ 1/√b` when `v²·b ≈ 1`;
* `asin_close`: `Y ≈ arcsin a` when `Y' ≈ V·da/dx` and `V ≈ 1/√(1 - a²)`;
* `sqrt_close`: `√(1 - a)·Q ≈ D - κ·arcsin a` when `Q/2 - (1 - a)·dQ/da ≈ κ·W` and
  `W ≈ 1/√(1 + a)`: the derivatives of both sides then agree, up to `a = 1`, where `Q` is regular.

Each needs its value at the centre as well: `arcsin c` through the sine (`asin_anchor`).
-/
module

public import Mathri.Real.PolyBound
public import FloatLib.Numerics.Enclosure.Trigonometric.SinCosProof
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.ArcCell

open Mathri.Poly FloatLib.Numerics Real

/-- `v ≈ 1/√b` from `v²·b ≈ 1`. -/
theorem invSqrt_close {v b ε : ℝ} (hb : 0 < b) (hv : 0 ≤ v) (h : |v ^ 2 * b - 1| ≤ ε) :
    |v - 1 / √b| ≤ ε / √b := by
  have hs : 0 < √b := Real.sqrt_pos.2 hb
  have e : v ^ 2 * b - 1 = (v * √b - 1) * (v * √b + 1) := by
    have := Real.sq_sqrt hb.le
    calc v ^ 2 * b - 1 = v ^ 2 * √b ^ 2 - 1 := by rw [this]
      _ = _ := by ring
  have h1 : 1 ≤ v * √b + 1 := by have := mul_nonneg hv hs.le; linarith only [this]
  have h2 : |v * √b - 1| ≤ ε := by
    rw [e, abs_mul, abs_of_pos (by linarith only [h1] : 0 < v * √b + 1)] at h
    exact (le_mul_of_one_le_right (abs_nonneg _) h1).trans h
  rw [show v - 1 / √b = (v * √b - 1) / √b by field_simp, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right h2 hs.le

/-- Two functions whose derivatives are within `δ` between `0` and `x`, `|x| ≤ 1`. -/
theorem close_of_deriv {f g f' g' : ℝ → ℝ} {δ x : ℝ} (hx : |x| ≤ 1)
    (hf : ∀ y ∈ Set.uIcc 0 x, HasDerivAt f (f' y) y) (hg : ∀ y ∈ Set.uIcc 0 x, HasDerivAt g (g' y) y)
    (hd : ∀ y ∈ Set.uIcc 0 x, |f' y - g' y| ≤ δ) : |f x - g x| ≤ |f 0 - g 0| + δ := by
  have h := (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le (C := δ)
    (f := fun y => f y - g y) (f' := fun y => f' y - g' y)
    (fun y hy => ((hf y hy).sub (hg y hy)).hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs]; exact hd y hy)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h
  have h0 : 0 ≤ δ := (abs_nonneg _).trans (hd 0 Set.left_mem_uIcc)
  have h1 : δ * |x| ≤ δ := mul_le_of_le_one_right h0 hx
  have h2 := abs_sub_abs_le_abs_sub (f x - g x) (f 0 - g 0)
  linarith only [h, h1, h2]

/-- `arcsin c` between two rationals, by their sines. -/
def anchorOK (c lo hi : ℚ) (d : ℕ) : Bool :=
  decide (0 ≤ lo) && decide (hi ≤ 157 / 100) && decide ((Enclosure.sin lo d).hi ≤ c) &&
    decide (c ≤ (Enclosure.sin hi d).lo) && decide (0 ≤ c) && decide (c ≤ 1) && decide (lo ≤ hi)

theorem asin_anchor {c lo hi : ℚ} {d : ℕ} (h : anchorOK c lo hi d = true) :
    (lo : ℝ) ≤ arcsin c ∧ arcsin c ≤ hi := by
  simp only [anchorOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have k1 := (Enclosure.contains_sin lo d).2
  have k2 := (Enclosure.contains_sin hi d).1
  have p := Real.pi_gt_d2
  have h1' : (0 : ℝ) ≤ lo := by exact_mod_cast h1
  have h2' : (hi : ℝ) ≤ 157 / 100 := by
    have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
  have h3' : ((Enclosure.sin lo d).hi : ℝ) ≤ c := by exact_mod_cast h3
  have h4' : (c : ℝ) ≤ (Enclosure.sin hi d).lo := by exact_mod_cast h4
  have h5' : (0 : ℝ) ≤ c := by exact_mod_cast h5
  have h6' : (c : ℝ) ≤ 1 := by exact_mod_cast h6
  have h7' : (lo : ℝ) ≤ hi := by exact_mod_cast h7
  constructor
  · rw [Real.le_arcsin_iff_sin_le ⟨by linarith only [h1', p], by linarith only [h7', h2', p]⟩
      ⟨by linarith only [h5'], h6'⟩]
    exact k1.trans h3'
  · rw [Real.arcsin_le_iff_le_sin ⟨by linarith only [h5'], h6'⟩
      ⟨by linarith only [h1', h7', p], by linarith only [h2', p]⟩]
    exact h4'.trans k2

section

variable {S C H : ℝ}

/-- The argument, at `x`. -/
theorem hasDerivAt_arg (y : ℝ) : HasDerivAt (fun y => (C + H * y) / S) (H / S) y := by
  simpa using (((hasDerivAt_id y).const_mul H).const_add C).div_const S

/-- **`Y ≈ arcsin a`**, from the derivative and the value at the centre. -/
theorem asin_close {Y V : List ℤ} {k ε δ e0 : ℝ} (hS : 0 < S) (hH : 0 ≤ H) (hk : 0 ≤ k)
    (hHC : H ≤ C) (hr : 2 * (C + H) ≤ S)
    (hV0 : ∀ y, |y| ≤ 1 → 0 ≤ ev V y)
    (hV : ∀ y, |y| ≤ 1 → |(ev V y / k) ^ 2 * (1 - ((C + H * y) / S) ^ 2) - 1| ≤ ε) (hk0 : 0 < k)
    (hY : ∀ y, |y| ≤ 1 → |ev (deriv Y) y - H / S * ev V y| ≤ δ)
    (h0 : |ev Y 0 - k * arcsin (C / S)| ≤ e0) {x : ℝ} (hx : |x| ≤ 1) :
    |ev Y x - k * arcsin ((C + H * x) / S)| ≤ e0 + (δ + 2 * k * ε) := by
  have hmem : ∀ y ∈ Set.uIcc 0 x, |y| ≤ 1 := fun y hy =>
    (Set.abs_sub_left_of_mem_uIcc hy |>.trans (by simpa using hx)) |> fun h => by simpa using h
  have harg : ∀ y, |y| ≤ 1 → 0 ≤ (C + H * y) / S ∧ (C + H * y) / S ≤ 1 / 2 := fun y hy => by
    obtain ⟨a, b⟩ := abs_le.1 hy
    have h1 := mul_le_mul_of_nonneg_left a hH
    have h2 := mul_le_mul_of_nonneg_left b hH
    exact ⟨div_nonneg (by linarith only [h1, hHC]) hS.le, by
      rw [div_le_iff₀ hS]; linarith only [h2, hr]⟩
  have hf : ∀ y ∈ Set.uIcc 0 x, HasDerivAt (fun y => k * arcsin ((C + H * y) / S))
      (k * (1 / √(1 - ((C + H * y) / S) ^ 2) * (H / S))) y := fun y hy => by
    obtain ⟨a, b⟩ := harg y (hmem y hy)
    exact ((Real.hasDerivAt_arcsin (by linarith only [a]) (by linarith only [b])).comp y
      (hasDerivAt_arg y)).const_mul k
  have h := close_of_deriv hx (fun y _ => hasDerivAt_ev Y y) hf (δ := δ + 2 * k * ε) (fun y hy => by
    have hy1 := hmem y hy
    obtain ⟨a, b⟩ := harg y hy1
    set t := (C + H * y) / S
    have hb : 3 / 4 ≤ 1 - t ^ 2 := by nlinarith only [a, b]
    have hb0 : 0 < 1 - t ^ 2 := by linarith only [hb]
    have hsq : 1 / 2 ≤ √(1 - t ^ 2) := Real.le_sqrt_of_sq_le (by linarith only [hb])
    have hs0 : 0 < √(1 - t ^ 2) := by linarith only [hsq]
    have c := invSqrt_close hb0 (div_nonneg (hV0 y hy1) hk) (hV y hy1)
    have hε : 0 ≤ ε := (abs_nonneg _).trans (hV y hy1)
    have c' : ε / √(1 - t ^ 2) ≤ 2 * ε := by
      rw [div_le_iff₀ hs0]; nlinarith only [hε, hsq]
    have hHS : H / S ≤ 1 := (div_le_one hS).2 (by linarith only [hr, hHC, hH])
    have hHS0 : 0 ≤ H / S := div_nonneg hH hS.le
    have e : ev (deriv Y) y - k * (1 / √(1 - t ^ 2) * (H / S)) =
        (ev (deriv Y) y - H / S * ev V y) + H / S * k * (ev V y / k - 1 / √(1 - t ^ 2)) := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (hY y hy1) ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg hHS0 hk)]
    calc H / S * k * |ev V y / k - 1 / √(1 - t ^ 2)| ≤ 1 * k * (2 * ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hHS hk) (c.trans c') (abs_nonneg _) (by linarith only [hk])
      _ = 2 * k * ε := by ring)
  refine h.trans (add_le_add_left ?_ _)
  simpa using h0

/-- **`√(1 - a)·Q ≈ D - κ·arcsin a`**, from the derivative and the value at the centre; `a` stays
`2^-24` below 1. -/
theorem sqrt_close {Q W : List ℤ} {k κ D ε δ e0 : ℝ} (hS : 0 < S) (hH : 0 ≤ H)
    (hHC : H ≤ C) (hc : C / S ≤ 1 - 1 / 2 ^ 24) (hHS : H ≤ S) (hk0 : 0 < k) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hW0 : ∀ y, |y| ≤ 1 → 0 ≤ ev W y)
    (hW : ∀ y, |y| ≤ 1 → |(ev W y / k) ^ 2 * (1 + (C + H * y) / S) - 1| ≤ ε)
    (hQ : ∀ y, |y| ≤ 1 →
      |H * ev Q y - 2 * (S - C - H * y) * ev (deriv Q) y - 2 * H * (κ * ev W y)| ≤ 2 * S * δ)
    (h0 : |√(1 - C / S) * ev Q 0 - (D - κ * (k * arcsin (C / S)))| ≤ e0)
    {x : ℝ} (hx : |x| ≤ 1) (hx1 : (C + H * x) / S ≤ 1 - 1 / 2 ^ 24) :
    |√(1 - (C + H * x) / S) * ev Q x - (D - κ * (k * arcsin ((C + H * x) / S)))| ≤
      e0 + 2 ^ 12 * (δ + k * ε) := by
  have hmem : ∀ y ∈ Set.uIcc 0 x, |y| ≤ 1 := fun y hy =>
    (Set.abs_sub_left_of_mem_uIcc hy |>.trans (by simpa using hx)) |> fun h => by simpa using h
  have harg : ∀ y ∈ Set.uIcc 0 x, 0 ≤ (C + H * y) / S ∧ (C + H * y) / S ≤ 1 - 1 / 2 ^ 24 := fun y hy => by
    obtain ⟨a, b⟩ := abs_le.1 (hmem y hy)
    have h1 := mul_le_mul_of_nonneg_left a hH
    refine ⟨div_nonneg (by linarith only [h1, hHC]) hS.le, ?_⟩
    rcases Set.mem_uIcc.1 hy with ⟨-, h2⟩ | ⟨-, h2⟩
    · refine le_trans (div_le_div_of_nonneg_right ?_ hS.le) hx1
      have := mul_le_mul_of_nonneg_left h2 hH; linarith only [this]
    · refine le_trans (div_le_div_of_nonneg_right ?_ hS.le) hc
      have := mul_le_mul_of_nonneg_left h2 hH; linarith only [this]
  have hf : ∀ y ∈ Set.uIcc 0 x, HasDerivAt (fun y => D - κ * (k * arcsin ((C + H * y) / S)))
      (-(κ * (k * (1 / √(1 - ((C + H * y) / S) ^ 2) * (H / S))))) y := fun y hy => by
    obtain ⟨a, b⟩ := harg y hy
    exact ((((Real.hasDerivAt_arcsin (by linarith only [a]) (by norm_num at b ⊢; linarith only [b])).comp y
      (hasDerivAt_arg y)).const_mul k).const_mul κ).const_sub D
  have hg : ∀ y ∈ Set.uIcc 0 x, HasDerivAt (fun y => √(1 - (C + H * y) / S) * ev Q y)
      (-(H / S) / (2 * √(1 - (C + H * y) / S)) * ev Q y +
        √(1 - (C + H * y) / S) * ev (deriv Q) y) y := fun y hy => by
    obtain ⟨a, b⟩ := harg y hy
    exact (((hasDerivAt_arg y).const_sub 1).sqrt (by norm_num at b ⊢; linarith only [b])).mul
      (hasDerivAt_ev Q y)
  have h := close_of_deriv hx hg hf (δ := 2 ^ 12 * (δ + k * ε)) (fun y hy => by
    have hy1 := hmem y hy
    obtain ⟨a, b⟩ := harg y hy
    have q := hQ y hy1
    have hw := hW y hy1
    have hw0 := hW0 y hy1
    set t := (C + H * y) / S with ht
    have hts : C + H * y = t * S := by rw [ht]; field_simp
    set s := √(1 - t) with hs
    have hs2 : s ^ 2 = 1 - t := Real.sq_sqrt (by norm_num at b; linarith only [b])
    have hs1 : 1 / 2 ^ 12 ≤ s := Real.le_sqrt_of_sq_le (by norm_num at b ⊢; linarith only [b])
    have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs1
    have hp : 0 < 1 + t := by linarith only [a]
    have hr0 : 0 < √(1 + t) := Real.sqrt_pos.2 hp
    have hr1 : 1 ≤ √(1 + t) := Real.one_le_sqrt.2 (by linarith only [a])
    have hprod : √(1 - t ^ 2) = s * √(1 + t) := by
      rw [hs, ← Real.sqrt_mul (by norm_num at b; linarith only [b])]; congr 1; ring
    have hε : 0 ≤ ε := (abs_nonneg _).trans hw
    have c := (invSqrt_close hp (div_nonneg hw0 hk0.le) hw).trans (div_le_self hε hr1)
    have hS1 : S - C - H * y = s ^ 2 * S := by rw [hs2]; linarith only [hts]
    rw [hS1] at q
    have hHS1 : H / S ≤ 1 := (div_le_one hS).2 hHS
    have hHS0 : 0 ≤ H / S := div_nonneg hH hS.le
    rw [hprod]
    have e : -(H / S) / (2 * s) * ev Q y + s * ev (deriv Q) y -
        -(κ * (k * (1 / (s * √(1 + t)) * (H / S)))) =
        1 / s * (-(H * ev Q y - 2 * (s ^ 2 * S) * ev (deriv Q) y - 2 * H * (κ * ev W y)) / (2 * S) -
          H / S * (κ * (k * (ev W y / k - 1 / √(1 + t))))) := by
      field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 1 / s)]
    have h12 : 1 / s ≤ 2 ^ 12 := by
      rw [div_le_iff₀ hs0]
      have := mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 2 ^ 12)
      norm_num at this ⊢; linarith only [this]
    refine mul_le_mul h12 ?_ (abs_nonneg _) (by norm_num)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_neg, abs_of_pos (by linarith only [hS] : 0 < 2 * S), div_le_iff₀ (by linarith only [hS])]
      linarith only [q]
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hHS0, abs_of_nonneg hκ, abs_of_pos hk0]
      calc H / S * (κ * (k * |ev W y / k - 1 / √(1 + t)|)) ≤ 1 * (1 * (k * ε)) := by
            refine mul_le_mul hHS1 (mul_le_mul hκ1 (mul_le_mul_of_nonneg_left c hk0.le)
              (by positivity) zero_le_one) (by positivity) zero_le_one
        _ = k * ε := by ring)
  refine h.trans (add_le_add_left ?_ _)
  simpa using h0

end

end Mathri.ArcCell
