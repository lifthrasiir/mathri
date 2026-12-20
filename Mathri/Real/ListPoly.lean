/-
Polynomials with rational coefficients as lists, lowest degree first, and the computable operations
that the certificates of piecewise polynomial kernels evaluate in the kernel (`decide +kernel`):

* `pv p x = p₀ + x·(p₁ + x·(…))`, and `pv_padd`, `pv_psmul`, `pv_pmul`, `pv_pshift` (Taylor's shift
  `pv p (t + s) = pv (pshift p t) s`), `pv_pexpT` (Taylor's polynomial of `exp` of degree `M - 1`
  composed with `p`);
* `integral_pv`: `∫₀ʰ pv p = pv (pint p) h`;
* `abs_pv_le`: `|pv p s| ≤ pabs p r` for `|s| ≤ r` (the sum of `|pₖ|·r^k`), and `abs_pv_le_pbnd`,
  the same on `[a, a + m·w]` cut into `m` pieces, each bounded around its center;
* `abs_integral_exp_pv_sub_le`: `∫₀ʰ e^(pv u)` against `pv (pint (pexpT M u)) h`, from
  `Real.exp_bound`, where `|pv u| ≤ 1` on the way.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace Mathri.Real

open Finset

/-- `p₀ + x·(p₁ + x·(…))`. -/
noncomputable def pv : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * pv cs x

@[simp] theorem pv_nil (x : ℝ) : pv [] x = 0 := rfl
@[simp] theorem pv_cons (c : ℚ) (cs : List ℚ) (x : ℝ) : pv (c :: cs) x = c + x * pv cs x := rfl

theorem continuous_pv : ∀ p : List ℚ, Continuous (pv p)
  | [] => continuous_const
  | _ :: cs => continuous_const.add (continuous_id.mul (continuous_pv cs))

/-! ## Operations -/

/-- The sum. -/
def padd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

theorem pv_padd : ∀ (p q : List ℚ) (x : ℝ), pv (padd p q) x = pv p x + pv q x
  | [], q, x => by simp [padd]
  | a :: p, [], x => by simp [padd]
  | a :: p, b :: q, x => by simp only [padd, pv_cons, pv_padd p q x]; push_cast; ring

/-- The product by a constant. -/
def psmul (a : ℚ) (p : List ℚ) : List ℚ := p.map (a * ·)

theorem pv_psmul (a : ℚ) : ∀ (p : List ℚ) (x : ℝ), pv (psmul a p) x = a * pv p x
  | [], x => by simp [psmul]
  | c :: p, x => by
    have := pv_psmul a p x
    simp only [psmul, List.map_cons, pv_cons] at this ⊢
    rw [this]; push_cast; ring

/-- The product. -/
def pmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => padd (psmul a q) (0 :: pmul p q)

theorem pv_pmul : ∀ (p q : List ℚ) (x : ℝ), pv (pmul p q) x = pv p x * pv q x
  | [], q, x => by simp [pmul]
  | a :: p, q, x => by
    simp only [pmul, pv_padd, pv_psmul, pv_cons, pv_pmul p q x]; push_cast; ring

/-- The `n`-th power. -/
def ppow (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => pmul (ppow p n) p

theorem pv_ppow (p : List ℚ) (x : ℝ) : ∀ n, pv (ppow p n) x = pv p x ^ n
  | 0 => by simp [ppow]
  | n + 1 => by rw [ppow, pv_pmul, pv_ppow p x n, pow_succ]

/-- `Σ_{n<M} pⁿ/n!`, Taylor's polynomial of `exp` of degree `M - 1` composed with `p`. -/
def pexpT (p : List ℚ) : ℕ → List ℚ
  | 0 => []
  | M + 1 => padd (pexpT p M) (psmul (1 / (M.factorial : ℚ)) (ppow p M))

theorem pv_pexpT (p : List ℚ) (x : ℝ) :
    ∀ M, pv (pexpT p M) x = ∑ i ∈ range M, pv p x ^ i / (i.factorial : ℝ)
  | 0 => by simp [pexpT]
  | M + 1 => by
    rw [pexpT, pv_padd, pv_psmul, pv_pexpT p x M, sum_range_succ, pv_ppow]; push_cast; ring

/-- Taylor's shift: `pv (pshift p t) s = pv p (t + s)`. -/
def pshift : List ℚ → ℚ → List ℚ
  | [], _ => []
  | c :: cs, t => padd [c] (pmul [t, 1] (pshift cs t))

theorem pv_pshift : ∀ (p : List ℚ) (t : ℚ) (s : ℝ), pv (pshift p t) s = pv p (t + s)
  | [], _, _ => rfl
  | c :: cs, t, s => by
    simp only [pshift, pv_padd, pv_pmul, pv_cons, pv_nil, pv_pshift cs t s]; push_cast; ring

/-! ## The integral -/

/-- The coefficients `pₖ/(n + k)`. -/
def pdivFrom : List ℚ → ℕ → List ℚ
  | [], _ => []
  | c :: cs, n => c / n :: pdivFrom cs (n + 1)

/-- The antiderivative vanishing at `0`. -/
def pint (p : List ℚ) : List ℚ := 0 :: pdivFrom p 1

private theorem hasDerivAt_pdivFrom : ∀ (p : List ℚ) (n : ℕ) (x : ℝ), 1 ≤ n →
    HasDerivAt (fun y => y ^ n * pv (pdivFrom p n) y) (x ^ (n - 1) * pv p x) x
  | [], n, x, _ => by simpa [pdivFrom] using hasDerivAt_const x (0 : ℝ)
  | c :: cs, n, x, hn => by
    have ih := hasDerivAt_pdivFrom cs (n + 1) x (by omega)
    have hc := (hasDerivAt_pow n x).const_mul ((c / n : ℚ) : ℝ)
    have hsum := hc.add ih
    have hfun : (fun y : ℝ => y ^ n * pv (pdivFrom (c :: cs) n) y) =
        fun y => ((c / n : ℚ) : ℝ) * y ^ n + y ^ (n + 1) * pv (pdivFrom cs (n + 1)) y := by
      funext y; simp only [pdivFrom, pv_cons]; ring
    rw [hfun]
    convert hsum using 1
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pv_cons]
    push_cast
    field_simp
    ring

theorem hasDerivAt_pv_pint (p : List ℚ) (x : ℝ) : HasDerivAt (pv (pint p)) (pv p x) x := by
  have h := hasDerivAt_pdivFrom p 1 x le_rfl
  have hfun : pv (pint p) = fun y => y ^ 1 * pv (pdivFrom p 1) y := by
    funext y; simp [pint]
  rw [hfun]; simpa using h

/-- **The integral.** -/
theorem integral_pv (p : List ℚ) (h : ℝ) : ∫ s in (0 : ℝ)..h, pv p s = pv (pint p) h := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_pv_pint p x)
    ((continuous_pv p).intervalIntegrable 0 h)]
  simp [pint]

/-! ## Bounds -/

/-- `Σ |pₖ|·r^k`. -/
def pabs : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, r => |c| + r * pabs cs r

theorem pabs_nonneg {r : ℚ} (hr : 0 ≤ r) : ∀ p, 0 ≤ pabs p r
  | [] => le_rfl
  | c :: cs => by
    have := pabs_nonneg hr cs
    simp only [pabs]; have := abs_nonneg c; positivity

theorem abs_pv_le {r : ℚ} {s : ℝ} (hs : |s| ≤ r) : ∀ p, |pv p s| ≤ pabs p r
  | [] => by simp [pabs]
  | c :: cs => by
    have ih := abs_pv_le hs cs
    have hr : (0 : ℝ) ≤ r := (abs_nonneg s).trans hs
    simp only [pv_cons, pabs]; push_cast
    calc |(c : ℝ) + s * pv cs s| ≤ |(c : ℝ)| + |s| * |pv cs s| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |(c : ℝ)| + r * pabs cs r := by
          have := mul_le_mul hs ih (abs_nonneg _) hr; linarith only [this]

/-- The largest of the bounds on `m` pieces of width `w` from `a`, each around its center. -/
def pbnd (p : List ℚ) (a w : ℚ) : ℕ → ℚ
  | 0 => pabs (pshift p a) 0
  | m + 1 => max (pabs (pshift p (a + w / 2)) (w / 2)) (pbnd p (a + w) w m)

theorem abs_pv_le_pbnd (p : List ℚ) {w : ℚ} (hw : 0 ≤ w) :
    ∀ (m : ℕ) (a : ℚ) {s : ℝ}, (a : ℝ) ≤ s → s ≤ a + m * w → |pv p s| ≤ pbnd p a w m
  | 0, a, s, h1, h2 => by
    have hs : s = a := by push_cast at h2; linarith
    simp only [pbnd]
    have hrw : pv p s = pv (pshift p a) 0 := by rw [pv_pshift, hs, add_zero]
    rw [hrw]; exact abs_pv_le (by simp) _
  | m + 1, a, s, h1, h2 => by
    simp only [pbnd]; push_cast
    by_cases hs : s ≤ a + w
    · refine le_trans ?_ (le_max_left _ _)
      have hrw : pv p s = pv (pshift p (a + w / 2)) (s - (a + w / 2 : ℚ)) := by
        rw [pv_pshift]; congr 1; push_cast; ring
      rw [hrw]
      refine abs_pv_le ?_ _
      rw [abs_le]; push_cast; constructor <;> linarith
    · refine le_trans ?_ (le_max_right _ _)
      exact_mod_cast abs_pv_le_pbnd p hw m (a + w) (by push_cast; linarith)
        (by push_cast at h2 ⊢; linarith)

/-- A Lipschitz constant on `[-R, R]`: `Σ k·|pₖ|·R^(k-1)`, by Horner's scheme. -/
def plip : List ℚ → ℚ → ℚ
  | [], _ => 0
  | _ :: cs, R => pabs cs R + R * plip cs R

theorem plip_nonneg {R : ℚ} (hR : 0 ≤ R) : ∀ p, 0 ≤ plip p R
  | [] => le_rfl
  | _ :: cs => by
    have := plip_nonneg hR cs
    have := pabs_nonneg hR cs
    simp only [plip]; positivity

theorem abs_pv_sub_le {R : ℚ} {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    ∀ p, |pv p x - pv p y| ≤ plip p R * |x - y|
  | [] => by simp [plip]
  | c :: cs => by
    have ih := abs_pv_sub_le hx hy cs
    have hb := abs_pv_le hx cs
    simp only [pv_cons, plip]; push_cast
    have e : (c : ℝ) + x * pv cs x - (c + y * pv cs y) =
        (x - y) * pv cs x + y * (pv cs x - pv cs y) := by ring
    rw [e]
    calc |(x - y) * pv cs x + y * (pv cs x - pv cs y)|
        ≤ |x - y| * |pv cs x| + |y| * |pv cs x - pv cs y| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |x - y| * pabs cs R + R * (plip cs R * |x - y|) := by
          have : (0 : ℝ) ≤ R := (abs_nonneg x).trans hx
          gcongr
      _ = _ := by ring

theorem pv_append (x : ℝ) : ∀ l₁ l₂ : List ℚ, pv (l₁ ++ l₂) x = pv l₁ x + x ^ l₁.length * pv l₂ x
  | [], l₂ => by simp
  | c :: l₁, l₂ => by
    simp only [List.cons_append, pv_cons, pv_append x l₁ l₂, List.length_cons]; ring

theorem pv_map_range (f : ℕ → ℚ) (x : ℝ) :
    ∀ N, pv ((List.range N).map f) x = ∑ j ∈ range N, (f j : ℝ) * x ^ j
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.map_append, pv_append, pv_map_range f x N, sum_range_succ]
    simp [mul_comm]

/-! ## The exponential of a polynomial -/

/-- **`∫₀ʰ e^(pv u)` by Taylor's polynomial**, where `|pv u| ≤ U ≤ 1` between `0` and `h`. -/
theorem abs_integral_exp_pv_sub_le (u : List ℚ) {M : ℕ} (hM : 0 < M) {h U : ℝ}
    (hU : ∀ s ∈ Set.uIcc 0 h, |pv u s| ≤ U) (hU1 : U ≤ 1) :
    |(∫ s in (0 : ℝ)..h, Real.exp (pv u s)) - pv (pint (pexpT u M)) h| ≤
      U ^ M * ((M + 1 : ℝ) / (M.factorial * M)) * |h| := by
  have hc1 : Continuous fun s => Real.exp (pv u s) := Real.continuous_exp.comp (continuous_pv u)
  rw [← integral_pv, ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 h)
    ((continuous_pv _).intervalIntegrable 0 h)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h)
    (C := U ^ M * ((M + 1 : ℝ) / (M.factorial * M)))
    (f := fun s => Real.exp (pv u s) - pv (pexpT u M) s) (fun s hs => by
      have hs' := hU s (Set.uIoc_subset_uIcc hs)
      have hx : |pv u s| ≤ 1 := hs'.trans hU1
      have e := Real.exp_bound hx hM
      rw [Real.norm_eq_abs, pv_pexpT]
      refine e.trans ?_
      have hk : (0 : ℝ) ≤ (M.succ : ℝ) / (M.factorial * M) := by positivity
      have hp := pow_le_pow_left₀ (abs_nonneg _) hs' M
      push_cast at hk ⊢
      exact mul_le_mul_of_nonneg_right hp hk)
  simpa [Real.norm_eq_abs, sub_zero] using hb

end Mathri.Real
