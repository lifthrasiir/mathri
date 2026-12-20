/-
`log |Γ|` is convex on `(0, ∞)` and on every `(-n-1, -n)`, and the consequences the binary64
`lgamma` uses to bound it away from `0` outside its zero cells, from its values at a few rationals:

* `lgam_ge_left`, `lgam_ge_right`: beyond the larger end of a chord, at least that end;
* `lgam_le_seg`: inside a segment, at most the larger end.
-/
module

public import Mathri.Lgamma.Spec
public import Mathri.Real.LogGammaTM1
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

namespace Mathri.Lgamma

open Set Finset

/-- `log |Γ|` is convex on `(0, ∞)`. -/
theorem lgam_convex_pos : ConvexOn ℝ (Ioi 0) lgam :=
  Real.convexOn_log_Gamma.congr fun x hx => by
    simp only [Function.comp, lgam, abs_of_pos (Real.Gamma_pos_of_pos hx)]

private theorem neg_sum_convex (n : ℕ) :
    ∀ m : ℕ, m ≤ n + 1 →
      ConvexOn ℝ (Ioo (-(n : ℝ) - 1) (-n)) (fun x => -∑ j ∈ range m, Real.log (x + j))
  | 0, _ => by simpa using convexOn_const (0 : ℝ) (convex_Ioo (-(n : ℝ) - 1) (-n))
  | m + 1, hm => by
    have ih := neg_sum_convex n m (by omega)
    have hc : ConcaveOn ℝ ((fun z => (m : ℝ) + z) ⁻¹' Iio 0) (Real.log ∘ fun z => z + (m : ℝ)) :=
      strictConcaveOn_log_Iio.concaveOn.translate_left (m : ℝ)
    have hs : Ioo (-(n : ℝ) - 1) (-n) ⊆ (fun z => (m : ℝ) + z) ⁻¹' Iio 0 := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioo] at hx ⊢
      have : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
      linarith only [hx.2, this]
    have hv := (hc.subset hs (convex_Ioo _ _)).neg
    refine (ih.add hv).congr fun x _ => ?_
    simp only [Pi.add_apply, Pi.neg_apply, Function.comp, sum_range_succ]
    ring

/-- `log |Γ|` is convex on `(-n-1, -n)`. -/
theorem lgam_convex_neg (n : ℕ) : ConvexOn ℝ (Ioo (-(n : ℝ) - 1) (-n)) lgam := by
  have h1 : ConvexOn ℝ ((fun z => ((n + 1 : ℕ) : ℝ) + z) ⁻¹' Ioi 0)
      ((Real.log ∘ Real.Gamma) ∘ fun z => z + ((n + 1 : ℕ) : ℝ)) :=
    Real.convexOn_log_Gamma.translate_left _
  have hs : Ioo (-(n : ℝ) - 1) (-n) ⊆ (fun z => ((n + 1 : ℕ) : ℝ) + z) ⁻¹' Ioi 0 := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo] at hx ⊢
    push_cast; linarith only [hx.1]
  refine ((h1.subset hs (convex_Ioo _ _)).add (neg_sum_convex n (n + 1) le_rfl)).congr
    fun x hx => ?_
  simp only [Set.mem_Ioo] at hx
  have hm : 0 < x + ((n + 1 : ℕ) : ℝ) := by push_cast; linarith only [hx.1]
  have hj : ∀ j < n + 1, x + j ≠ 0 := by
    intro j hj
    have : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
    linarith only [hx.2, this]
  simp only [Pi.add_apply, Function.comp, lgam]
  rw [Mathri.Real.lgam_shift hm hj, sub_eq_add_neg]
  congr 2
  exact sum_congr rfl fun j _ => (Real.log_abs _).symm

/-- **Beyond the right end**: `a < b ≤ x`, `f(a) ≤ f(b)` give `f(b) ≤ f(x)`. -/
theorem lgam_ge_right {s : Set ℝ} (hf : ConvexOn ℝ s lgam) {a b x : ℝ} (ha : a ∈ s) (hx : x ∈ s)
    (hab : a < b) (hbx : b ≤ x) (h : lgam a ≤ lgam b) : lgam b ≤ lgam x :=
  hf.le_right_of_left_le'' ha hx hab hbx h

/-- **Beyond the left end**: `x ≤ a < b`, `f(b) ≤ f(a)` give `f(a) ≤ f(x)`. -/
theorem lgam_ge_left {s : Set ℝ} (hf : ConvexOn ℝ s lgam) {a b x : ℝ} (hx : x ∈ s) (hb : b ∈ s)
    (hxa : x ≤ a) (hab : a < b) (h : lgam b ≤ lgam a) : lgam a ≤ lgam x :=
  hf.le_left_of_right_le'' hx hb hxa hab h

/-- **Inside a segment**: at most the larger end. -/
theorem lgam_le_seg {s : Set ℝ} (hf : ConvexOn ℝ s lgam) {a b x : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hax : a ≤ x) (hxb : x ≤ b) : lgam x ≤ max (lgam a) (lgam b) :=
  hf.le_on_segment ha hb (by rw [segment_eq_Icc (hax.trans hxb)]; exact ⟨hax, hxb⟩)

end Mathri.Lgamma
