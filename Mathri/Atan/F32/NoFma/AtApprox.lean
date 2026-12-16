/-
The polynomials of the FMA-free binary32 `atan` programs: `arctan q ≈ T(q) = q·A(q²)` on `[0, 1]`,
`A = hb l` for a list `l` of rationals (`1 :: P`, `P` the program's coefficients).

`T` has the derivative `D(q²)` (`Mathri.Atan.sqDer`). The kernel checks, as integer polynomials
nonnegative on boxes of `[0, 1]` (`Mathri.Atan.zboxes`), that `(D(v) - ε)·(1 + v) ≤ 1 ≤
(D(v) + ε)·(1 + v)` (`atPA`, `atPB`, with `D` scaled by `2^RS` to the integer list `R`), so
`|D(v) - 1/(1 + v)| ≤ ε` (`at_der`), and by the mean value theorem from `0`,
`|arctan q - T(q)| ≤ ε·q` (`atN_approx`). `arctan_ge` gives `arctan q ≥ 2q/3` on `[0, 1]`, which
turns a bound in `q` into one relative to `arctan q`.
-/
module

public import Mathri.Atan.F64.P0.SqApprox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Atan

open Mathri.Sinh

/-- `2^RS - (R - E)·(1 + v)`: nonnegative where `D - ε ≤ 1/(1 + v)`. -/
def atPA (R : List ℤ) (E : ℤ) (RS : ℕ) : List ℤ := zadd [2 ^ RS] (zmul (zadd R [-E]) [-1, -1])

/-- `(R + E)·(1 + v) - 2^RS`: nonnegative where `1/(1 + v) ≤ D + ε`. -/
def atPB (R : List ℤ) (E : ℤ) (RS : ℕ) : List ℤ := zadd (zmul (zadd R [E]) [1, 1]) [-(2 ^ RS)]

/-- **The derivative** within `E/2^RS` of `1/(1 + v)` on `[0, 1]`, from the kernel's checks. -/
theorem at_der {l : List ℚ} {R : List ℤ} {E : ℤ} {RS m n : ℕ} (hn : 0 < n)
    (hmn : (2 * n / 2 ^ m : ℝ) = 1) (hR : ∀ v : ℝ, zev R v = 2 ^ RS * sqDer l v)
    (hA : zboxes (zscale m (atPA R E RS)) n = true) (hB : zboxes (zscale m (atPB R E RS)) n = true)
    {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : |sqDer l v - 1 / (1 + v)| ≤ E / 2 ^ RS := by
  have pA := zpos hn hA h0 (by rw [hmn]; exact h1)
  have pB := zpos hn hB h0 (by rw [hmn]; exact h1)
  simp only [atPA, atPB, zev_add, zev_mul, zev, hR] at pA pB
  push_cast at pA pB
  have hv : 0 < 1 + v := by linarith only [h0]
  have h2 : (0 : ℝ) < 2 ^ RS := by positivity
  set D := sqDer l v
  -- `(D·2^RS - E)·(1 + v) ≤ 2^RS ≤ (D·2^RS + E)·(1 + v)`
  have kA : (D - E / 2 ^ RS) * (1 + v) ≤ 1 := by
    have e : (D - E / 2 ^ RS) * (1 + v) = ((2 ^ RS * D - E) * (1 + v)) / 2 ^ RS := by
      field_simp
    rw [e, div_le_one h2]; linarith only [pA]
  have kB : 1 ≤ (D + E / 2 ^ RS) * (1 + v) := by
    have e : (D + E / 2 ^ RS) * (1 + v) = ((2 ^ RS * D + E) * (1 + v)) / 2 ^ RS := by
      field_simp
    rw [e, le_div_iff₀ h2]; linarith only [pB]
  have l1 : D - E / 2 ^ RS ≤ 1 / (1 + v) := by rw [le_div_iff₀ hv]; exact kA
  have l2 : 1 / (1 + v) ≤ D + E / 2 ^ RS := by rw [div_le_iff₀ hv]; exact kB
  rw [abs_le]; constructor <;> linarith only [l1, l2]

/-- **A bound** `|hb l v| ≤ B/2^RS` on `[0, 1]`, from the kernel's checks that `B ∓ 2^RS·hb l` is
nonnegative there (`Pz` the integer list of `2^RS·hb l`). -/
theorem at_bound {l : List ℚ} {Pz : List ℤ} {B : ℤ} {RS m n : ℕ} (hn : 0 < n)
    (hmn : (2 * n / 2 ^ m : ℝ) = 1) (hP : ∀ v : ℝ, zev Pz v = 2 ^ RS * hb l v)
    (hA : zboxes (zscale m (zadd [B] (zmul Pz [-1]))) n = true)
    (hB : zboxes (zscale m (zadd [B] Pz)) n = true)
    {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : |hb l v| ≤ B / 2 ^ RS := by
  have pA := zpos hn hA h0 (by rw [hmn]; exact h1)
  have pB := zpos hn hB h0 (by rw [hmn]; exact h1)
  simp only [zev_add, zev_mul, zev, hP] at pA pB
  push_cast at pA pB
  have h2 : (0 : ℝ) < 2 ^ RS := by positivity
  have e : hb l v = (2 ^ RS * hb l v) / 2 ^ RS := by field_simp
  rw [abs_le, e]
  constructor
  · rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith only [pB]) h2.le
  · exact div_le_div_of_nonneg_right (by linarith only [pA]) h2.le

/-- **The polynomial**: `|arctan q - q·A(q²)| ≤ ε·q` on `[0, 1]`, from a derivative within `ε`. -/
theorem atN_approx {l : List ℚ} {ε : ℝ}
    (hd : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → |sqDer l v - 1 / (1 + v)| ≤ ε) {q : ℝ} (h0 : 0 ≤ q)
    (h1 : q ≤ 1) : |Real.arctan q - q * hb l (q ^ 2)| ≤ ε * q := by
  set g : ℝ → ℝ := fun t => Real.arctan t - t * hb l (t ^ 2)
  have hdg : ∀ t ∈ Set.Icc (0 : ℝ) q,
      HasDerivWithinAt g (1 / (1 + t ^ 2) - sqDer l (t ^ 2)) (Set.Icc 0 q) t := fun t _ =>
    ((Real.hasDerivAt_arctan t).sub (sq_hasDeriv l t)).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) q, ‖1 / (1 + t ^ 2) - sqDer l (t ^ 2)‖ ≤ ε := by
    intro t ht
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hd _ (sq_nonneg t) (by nlinarith only [ht.1, ht.2, h1])
  have := (convex_Icc (0 : ℝ) q).norm_image_sub_le_of_norm_hasDerivWithin_le hdg hb
    (Set.left_mem_Icc.2 h0) (Set.right_mem_Icc.2 h0)
  simp only [g, Real.arctan_zero, zero_mul, sub_zero, Real.norm_eq_abs, abs_of_nonneg h0] at this
  exact this

/-- `arctan q ≥ q - q³/3 ≥ 2q/3` on `[0, 1]`. -/
theorem arctan_ge {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 2 / 3 * q ≤ Real.arctan q := by
  set f : ℝ → ℝ := fun t => Real.arctan t - t + t ^ 3 / 3
  have hd : ∀ t : ℝ, HasDerivAt f (1 / (1 + t ^ 2) - 1 + t ^ 2) t := by
    intro t
    have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (t ^ 2) t := by
      have := (hasDerivAt_pow 3 t).div_const 3
      convert this using 1; push_cast; ring
    exact ((Real.hasDerivAt_arctan t).sub (hasDerivAt_id t)).add h3
  have hm : MonotoneOn f (Set.Icc 0 q) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 q)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
      fun t _ => ?_
    have hp : 0 < 1 + t ^ 2 := by positivity
    have e : 1 / (1 + t ^ 2) - 1 + t ^ 2 = t ^ 4 / (1 + t ^ 2) := by field_simp; ring
    rw [e]; positivity
  have := hm (Set.left_mem_Icc.2 h0) (Set.right_mem_Icc.2 h0) h0
  simp only [f, Real.arctan_zero] at this
  have h3 : q ^ 3 ≤ q := by
    have : q ^ 2 ≤ 1 := by nlinarith only [h0, h1]
    nlinarith only [this, h0]
  linarith only [this, h3]

end Mathri.Atan
