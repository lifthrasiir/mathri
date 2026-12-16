/-
The polynomial approximations of the binary64 `atan`, `asin` and `acos` pN programs, from the
kernel's checks of integer polynomials (`Mathri.Atan.zpos`), for any coefficients:

* `pn_atan_approx`: `T(z) = z·A(z²)` has the derivative `D(z²)` (`sqDer`); if the checks give
  `(D - ε)·(1 + v) ≤ 1 ≤ (D + ε)·(1 + v)` on `[0, 1]`, then `|D(v) - 1/(1 + v)| ≤ ε` and, by the
  mean value theorem, `arctan z` is within `ε·z` of `T(z)` on `[0, 1]`;
* `pn_asin_approx`: the same against `(1 - v)^(-1/2)` on `[0, 1/4]` (as `Mathri.Atan.sq_approx`):
  `arcsin z` within `ε·z` of `T(z)` on `[0, 1/2]`;
* `pn_lip`: a polynomial whose derivative is checked within `±L` on `[0, 1]` is `L`-Lipschitz there.

`ε = E/2^S` and `L = L'/2^S`, with the integer polynomials scaled by `2^S`.
-/
module

public import Mathri.Atan.F64.P0.SqApprox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Atan

open Mathri.Sinh

/-! ## `atan` -/

/-- `2^S - (R - E)·(1 + v)`. -/
def pnAtanPA (R : List ℤ) (S : ℕ) (E : ℤ) : List ℤ := zadd [2 ^ S] (zmul (zadd R [-E]) [-1, -1])

/-- `(R + E)·(1 + v) - 2^S`. -/
def pnAtanPB (R : List ℤ) (S : ℕ) (E : ℤ) : List ℤ := zadd (zmul (zadd R [E]) [1, 1]) [-(2 ^ S)]

/-- The derivative within `E/2^S` of `1/(1 + v)` on `[0, 1]`. -/
theorem pn_atan_der {A : List ℚ} {R : List ℤ} {S : ℕ} {E : ℤ} {m n : ℕ}
    (hR : ∀ v : ℝ, zev R v = 2 ^ S * sqDer A v) (hn : 0 < n) (hmn : (2 * n / 2 ^ m : ℝ) = 1)
    (hA : zboxes (zscale m (pnAtanPA R S E)) n = true)
    (hB : zboxes (zscale m (pnAtanPB R S E)) n = true) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    |1 / (1 + v) - sqDer A v| ≤ E / 2 ^ S := by
  have pa := zpos hn hA h0 (by rw [hmn]; exact h1)
  have pb := zpos hn hB h0 (by rw [hmn]; exact h1)
  simp only [pnAtanPA, pnAtanPB, zev_add, zev_mul, zev, hR] at pa pb
  push_cast at pa pb
  set D := sqDer A v
  have hs : (0 : ℝ) < 2 ^ S := by positivity
  have hv : 0 < 1 + v := by linarith only [h0]
  have k1 : (2 ^ S * D - E) * (1 + v) ≤ 2 ^ S := by linarith only [pa]
  have k2 : 2 ^ S ≤ (2 ^ S * D + E) * (1 + v) := by linarith only [pb]
  have e1 : (D - E / 2 ^ S) * (1 + v) = (2 ^ S * D - E) * (1 + v) / 2 ^ S := by field_simp
  have e2 : (D + E / 2 ^ S) * (1 + v) = (2 ^ S * D + E) * (1 + v) / 2 ^ S := by field_simp
  have l1 : D - E / 2 ^ S ≤ 1 / (1 + v) := by
    rw [le_div_iff₀ hv, e1, div_le_one hs]; exact k1
  have l2 : 1 / (1 + v) ≤ D + E / 2 ^ S := by
    rw [div_le_iff₀ hv, e2, le_div_iff₀ hs, one_mul]; exact k2
  rw [abs_le]; constructor <;> linarith only [l1, l2]

/-- **`arctan z` within `(E/2^S)·z` of `z·A(z²)`** on `[0, 1]`. -/
theorem pn_atan_approx {A : List ℚ} {R : List ℤ} {S : ℕ} {E : ℤ} {m n : ℕ}
    (hR : ∀ v : ℝ, zev R v = 2 ^ S * sqDer A v) (hn : 0 < n) (hmn : (2 * n / 2 ^ m : ℝ) = 1)
    (hA : zboxes (zscale m (pnAtanPA R S E)) n = true)
    (hB : zboxes (zscale m (pnAtanPB R S E)) n = true) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    |Real.arctan z - z * hb A (z ^ 2)| ≤ E / 2 ^ S * z := by
  set g : ℝ → ℝ := fun t => Real.arctan t - t * hb A (t ^ 2)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) z,
      HasDerivWithinAt g (1 / (1 + t ^ 2) - sqDer A (t ^ 2)) (Set.Icc 0 z) t := by
    intro t _
    exact ((Real.hasDerivAt_arctan t).sub (sq_hasDeriv A t)).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) z, ‖1 / (1 + t ^ 2) - sqDer A (t ^ 2)‖ ≤ E / 2 ^ S := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact pn_atan_der hR hn hmn hA hB (sq_nonneg t) (by nlinarith only [ht.1, ht.2, h1])
  have := (convex_Icc (0 : ℝ) z).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.left_mem_Icc.2 h0) (Set.right_mem_Icc.2 h0)
  simp only [g, Real.arctan_zero, zero_mul, sub_zero, Real.norm_eq_abs, abs_of_nonneg h0] at this
  exact this

/-! ## `asin` -/

/-- `2^(2S) - (R - E)²·(1 - v)`. -/
def pnAsinPA (R : List ℤ) (S : ℕ) (E : ℤ) : List ℤ :=
  zadd [2 ^ (2 * S)] (zmul (zmul (zadd R [-E]) (zadd R [-E])) [-1, 1])

/-- `(R + E)²·(1 - v) - 2^(2S)`. -/
def pnAsinPB (R : List ℤ) (S : ℕ) (E : ℤ) : List ℤ :=
  zadd (zmul (zmul (zadd R [E]) (zadd R [E])) [1, -1]) [-(2 ^ (2 * S))]

/-- `R + E`. -/
def pnAsinPC (R : List ℤ) (E : ℤ) : List ℤ := zadd R [E]

/-- The derivative within `E/2^S` of `(1 - v)^(-1/2)` on `[0, 1/4]`. -/
theorem pn_asin_der {A : List ℚ} {R : List ℤ} {S : ℕ} {E : ℤ} {m n mc nc : ℕ}
    (hR : ∀ v : ℝ, zev R v = 2 ^ S * sqDer A v) (hn : 0 < n) (hmn : (2 * n / 2 ^ m : ℝ) = 1 / 4)
    (hnc : 0 < nc) (hmnc : (2 * nc / 2 ^ mc : ℝ) = 1 / 4)
    (hA : zboxes (zscale m (pnAsinPA R S E)) n = true)
    (hB : zboxes (zscale m (pnAsinPB R S E)) n = true)
    (hC : zboxes (zscale mc (pnAsinPC R E)) nc = true) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 4) :
    |1 / √(1 - v) - sqDer A v| ≤ E / 2 ^ S := by
  have pa := zpos hn hA h0 (by rw [hmn]; exact h1)
  have pb := zpos hn hB h0 (by rw [hmn]; exact h1)
  have pc := zpos hnc hC h0 (by rw [hmnc]; exact h1)
  simp only [pnAsinPA, pnAsinPB, pnAsinPC, zev_add, zev_mul, zev, hR] at pa pb pc
  push_cast at pa pb pc
  set D := sqDer A v
  have hS : (0 : ℝ) < 2 ^ S := by positivity
  have h2S : (2 : ℝ) ^ (2 * S) = 2 ^ S * 2 ^ S := by rw [two_mul, pow_add]
  rw [h2S] at pa pb
  have hv : 0 < 1 - v := by linarith only [h1]
  set s := √(1 - v) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hv
  have hss : s * s = 1 - v := Real.mul_self_sqrt hv.le
  set ε := (E : ℝ) / 2 ^ S
  have eE : (E : ℝ) = ε * 2 ^ S := by simp only [ε]; field_simp
  rw [eE] at pa pb pc
  have qa : 2 ^ S * 2 ^ S * (1 - (D - ε) ^ 2 * (s * s)) ≥ 0 := by
    rw [hss]; nlinarith only [pa]
  have qb : 2 ^ S * 2 ^ S * ((D + ε) ^ 2 * (s * s) - 1) ≥ 0 := by
    rw [hss]; nlinarith only [pb]
  have hSS : (0 : ℝ) < 2 ^ S * 2 ^ S := by positivity
  have eA : (D - ε) ^ 2 * (s * s) ≤ 1 := by
    have := (mul_nonneg_iff_of_pos_left hSS).1 qa; linarith only [this]
  have eB : 1 ≤ (D + ε) ^ 2 * (s * s) := by
    have := (mul_nonneg_iff_of_pos_left hSS).1 qb; linarith only [this]
  have eC : 0 ≤ D + ε := by
    have : 0 ≤ 2 ^ S * (D + ε) := by linarith only [pc]
    exact (mul_nonneg_iff_of_pos_left hS).1 this
  have k1 : (D - ε) * s ≤ 1 := by
    have : ((D - ε) * s) ^ 2 ≤ 1 := by nlinarith only [eA]
    nlinarith only [this]
  have k2 : 1 ≤ (D + ε) * s := by
    have : 1 ≤ ((D + ε) * s) ^ 2 := by nlinarith only [eB]
    have : 0 ≤ (D + ε) * s := mul_nonneg eC hs0.le
    nlinarith only [this, ‹1 ≤ ((D + ε) * s) ^ 2›]
  have l1 : D - ε ≤ 1 / s := (le_div_iff₀ hs0).2 k1
  have l2 : 1 / s ≤ D + ε := (div_le_iff₀ hs0).2 k2
  rw [abs_le]; constructor <;> linarith only [l1, l2]

/-- **`arcsin z` within `(E/2^S)·z` of `z·A(z²)`** on `[0, 1/2]`. -/
theorem pn_asin_approx {A : List ℚ} {R : List ℤ} {S : ℕ} {E : ℤ} {m n mc nc : ℕ}
    (hR : ∀ v : ℝ, zev R v = 2 ^ S * sqDer A v) (hn : 0 < n) (hmn : (2 * n / 2 ^ m : ℝ) = 1 / 4)
    (hnc : 0 < nc) (hmnc : (2 * nc / 2 ^ mc : ℝ) = 1 / 4)
    (hA : zboxes (zscale m (pnAsinPA R S E)) n = true)
    (hB : zboxes (zscale m (pnAsinPB R S E)) n = true)
    (hC : zboxes (zscale mc (pnAsinPC R E)) nc = true) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) :
    |Real.arcsin z - z * hb A (z ^ 2)| ≤ E / 2 ^ S * z := by
  set g : ℝ → ℝ := fun t => Real.arcsin t - t * hb A (t ^ 2)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) z,
      HasDerivWithinAt g (1 / √(1 - t ^ 2) - sqDer A (t ^ 2)) (Set.Icc 0 z) t := by
    intro t ht
    have ht1 : t < 1 := by linarith only [ht.2, h1]
    have ht0 : -1 < t := by linarith only [ht.1]
    exact ((Real.hasDerivAt_arcsin ht0.ne' ht1.ne).sub (sq_hasDeriv A t)).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) z, ‖1 / √(1 - t ^ 2) - sqDer A (t ^ 2)‖ ≤ E / 2 ^ S := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact pn_asin_der hR hn hmn hnc hmnc hA hB hC (sq_nonneg t)
      (by nlinarith only [ht.1, ht.2, h1])
  have := (convex_Icc (0 : ℝ) z).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.left_mem_Icc.2 h0) (Set.right_mem_Icc.2 h0)
  simp only [g, Real.arcsin_zero, zero_mul, sub_zero, Real.norm_eq_abs, abs_of_nonneg h0] at this
  exact this

/-! ## Lipschitz constants -/

/-- The derivative of `hb l`. -/
noncomputable def hbD : List ℚ → ℝ → ℝ
  | [], _ => 0
  | _ :: cs, v => hb cs v + v * hbD cs v

theorem hb_hasDeriv (l : List ℚ) (v : ℝ) : HasDerivAt (hb l) (hbD l v) v := by
  induction l generalizing v with
  | nil => simp only [hb, hbD]; exact hasDerivAt_const v 0
  | cons c cs ih =>
    have e : hb (c :: cs) = fun t => (c : ℝ) + t * hb cs t := by funext t; simp only [hb]
    rw [e]
    have h := ((hasDerivAt_id v).mul (ih v)).const_add (c : ℝ)
    refine h.congr_deriv ?_
    simp only [hbD, id, one_mul]

/-- `L' - RD`. -/
def pnLipPA (RD : List ℤ) (L : ℤ) : List ℤ := zadd [L] (zmul [-1] RD)

/-- `L' + RD`. -/
def pnLipPB (RD : List ℤ) (L : ℤ) : List ℤ := zadd [L] RD

/-- **`hb A` is `(L/2^S)`-Lipschitz on `[0, 1]`** once its derivative `RD/2^S` is checked within
`±L/2^S` there. -/
theorem pn_lip {A : List ℚ} {RD : List ℤ} {S : ℕ} {L : ℤ} {m n : ℕ}
    (hRD : ∀ v : ℝ, zev RD v = 2 ^ S * hbD A v) (hn : 0 < n) (hmn : (2 * n / 2 ^ m : ℝ) = 1)
    (hA : zboxes (zscale m (pnLipPA RD L)) n = true)
    (hB : zboxes (zscale m (pnLipPB RD L)) n = true) {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : |hb A x - hb A y| ≤ L / 2 ^ S * |x - y| := by
  have hS : (0 : ℝ) < 2 ^ S := by positivity
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (hb A) (hbD A t) (Set.Icc 0 1) t :=
    fun t _ => (hb_hasDeriv A t).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖hbD A t‖ ≤ L / 2 ^ S := by
    intro t ht
    have pa := zpos hn hA ht.1 (by rw [hmn]; exact ht.2)
    have pb := zpos hn hB ht.1 (by rw [hmn]; exact ht.2)
    simp only [pnLipPA, pnLipPB, zev_add, zev_mul, zev, hRD] at pa pb
    push_cast at pa pb
    rw [Real.norm_eq_abs, abs_le, neg_le]
    constructor
    · rw [le_div_iff₀ hS]; linarith only [pb]
    · rw [le_div_iff₀ hS]; linarith only [pa]
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    ⟨hy0, hy1⟩ ⟨hx0, hx1⟩
  simpa only [Real.norm_eq_abs] using this

end Mathri.Atan
