/-
The real arithmetic of the magic-constant cube roots. `a > 0` and `r > 0` with `U = a·r^3`; the
computed `u = U·(1 + θ)`, `d = u - mid`, `P` the value of the polynomial with `|P·∛(mid + d)^2 - 1|
≤ ψ`
and an error `E`, and the result `y = σ·(a r)(1 + e₄)·r(1 + e₅)·P(1 + e₆)`.
Then `|y - σ∛a| ≤ (ψ + E + 8·2^-52)·∛a`.
-/
module

public import Mathri.Real.Cbrt

@[expose] public section

namespace Mathri.Cbrt.Magic

open Mathri.Real

/-- `∛(1 + θ)^-2` is within `|θ|` of `1`. -/
theorem ginv {θ : ℝ} (hθ : |θ| ≤ 1 / 100) : |(cbrt (1 + θ) ^ 2)⁻¹ - 1| ≤ |θ| := by
  have h1 := abs_le.1 hθ
  set g := cbrt (1 + θ) with hg
  have g3 : g ^ 3 = 1 + θ := cbrt_pow3 _
  have gpos : 0 < g := cbrt_pos (by linarith only [h1.1])
  have hg1 : 9 / 10 ≤ g := by
    by_contra h
    push Not at h
    have : g ^ 3 < (9 / 10) ^ 3 := pow_lt_pow_left₀ h gpos.le (by norm_num)
    linarith only [this, g3, h1.1]
  have hg2 : g ≤ 11 / 10 := by
    by_contra h
    push Not at h
    have : (11 / 10 : ℝ) ^ 3 < g ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    linarith only [this, g3, h1.2]
  have e1 : (g - 1) * (1 + g + g ^ 2) = θ := by nlinarith only [g3]
  have hs : 27 / 10 ≤ 1 + g + g ^ 2 := by nlinarith only [hg1]
  have hgm : |g - 1| ≤ |θ| / (27 / 10) := by
    rw [le_div_iff₀ (by norm_num)]
    have : |(g - 1) * (1 + g + g ^ 2)| = |g - 1| * (1 + g + g ^ 2) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + g + g ^ 2)]
    rw [e1] at this
    nlinarith only [abs_nonneg (g - 1), hs, this]
  have e2 : (g ^ 2)⁻¹ - 1 = (1 - g) * (1 + g) / g ^ 2 := by field_simp; ring
  rw [e2, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < g ^ 2), abs_sub_comm,
    abs_of_pos (by linarith only [gpos] : (0 : ℝ) < 1 + g), div_le_iff₀ (by positivity)]
  have hg3 : (81 / 100 : ℝ) ≤ g ^ 2 := by nlinarith only [hg1]
  have h4 : |g - 1| * (1 + g) ≤ |θ| / (27 / 10) * (21 / 10) :=
    mul_le_mul hgm (by linarith only [hg2]) (by linarith only [gpos]) (by positivity)
  have h5 : |θ| / (27 / 10) * (21 / 10) ≤ |θ| * (81 / 100) := by
    have := abs_nonneg θ
    nlinarith only [this]
  nlinarith only [h4, h5, hg3, abs_nonneg θ]


theorem prod3 {ε e1 e2 e3 : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10 ^ 15) (h1 : |e1| ≤ ε)
    (h2 : |e2| ≤ ε) (h3 : |e3| ≤ ε) : |(1 + e1) * (1 + e2) * (1 + e3) - 1| ≤ 31 / 10 * ε := by
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  have a3 := abs_le.1 h3
  have e : (1 + e1) * (1 + e2) * (1 + e3) - 1 =
      (e1 + e2 + e3) + (e1 * e2 + e1 * e3 + e2 * e3) + e1 * e2 * e3 := by ring
  have b12 : |e1 * e2| ≤ ε * ε := by rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hε
  have b13 : |e1 * e3| ≤ ε * ε := by rw [abs_mul]; exact mul_le_mul h1 h3 (abs_nonneg _) hε
  have b23 : |e2 * e3| ≤ ε * ε := by rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) hε
  have b123 : |e1 * e2 * e3| ≤ ε * ε * ε := by
    rw [abs_mul]; exact mul_le_mul b12 h3 (abs_nonneg _) (by positivity)
  have c1 := abs_le.1 b12
  have c2 := abs_le.1 b13
  have c3 := abs_le.1 b23
  have c4 := abs_le.1 b123
  have s1 : ε * ε ≤ ε / 10 ^ 15 := by nlinarith only [hε, hε1]
  have s2 : ε * ε * ε ≤ ε * ε := by nlinarith only [hε, hε1]
  rw [e, abs_le]
  constructor <;> nlinarith only [a1, a2, a3, c1, c2, c3, c4, s1, s2, hε]

/-- **The real arithmetic of the magic-constant cube roots.** -/
theorem final_real {a r σ ψ E ε e1 e2 e3 e4 e5 e6 Pc Pd y dc midR : ℝ} (S : σ = 1 ∨ σ = -1)
    (ha : 0 < a) (hr : 0 < r) (_hU1 : 6663 / 10000 ≤ a * r ^ 3) (hU2 : a * r ^ 3 ≤ 7903 / 10000)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10 ^ 15)
    (h1 : |e1| ≤ ε) (h2 : |e2| ≤ ε) (h3 : |e3| ≤ ε) (h4 : |e4| ≤ ε) (h5 : |e5| ≤ ε)
    (h6 : |e6| ≤ ε)
    (hu : midR + dc = a * r ^ 3 * ((1 + e1) * (1 + e2) * (1 + e3)))
    (hfit : |Pd * cbrt (midR + dc) ^ 2 - 1| ≤ ψ) (hψ0 : 0 ≤ ψ) (hψ : ψ ≤ 1 / 100)
    (hP : |Pc - Pd| ≤ E) (_hE0 : 0 ≤ E) (hE : E ≤ 1 / 1000)
    (hy : y = σ * (a * (1 + e4) * r * (1 + e5)) * r * Pc * (1 + e6)) :
    |y - σ * cbrt a| ≤ (ψ + E + 8 * ε) * cbrt a := by
  set C := cbrt a with hC
  have hCp : 0 < C := cbrt_pos ha
  have hC3 : C ^ 3 = a := cbrt_pow3 a
  set U := a * r ^ 3 with hU
  set W := cbrt U with hW
  have hWr : W = C * r := cbrt_eq_of_pow3 (by rw [mul_pow, hC3])
  have hWp : 0 < W := by rw [hWr]; positivity
  have hW3 : W ^ 3 = U := cbrt_pow3 U
  have hW1 : W ^ 2 ≤ 1 := by
    by_contra h
    push Not at h
    have : 1 < W := by nlinarith only [h, hWp]
    nlinarith only [this, hW3, hU2, pow_pos hWp 2, hWp]
  set θ := (1 + e1) * (1 + e2) * (1 + e3) - 1 with hθd
  have hθ : |θ| ≤ 31 / 10 * ε := prod3 hε hε1 h1 h2 h3
  have hθ' : |θ| ≤ 1 / 100 := hθ.trans (by nlinarith only [hε1, hε])
  have hcb : cbrt (midR + dc) = W * cbrt (1 + θ) := by
    rw [hu, ← cbrt_mul]; congr 1; rw [hθd]; ring
  set g := cbrt (1 + θ) with hg
  have hκ := ginv hθ'
  set κ := (g ^ 2)⁻¹ - 1 with hκd
  have hgp : 0 < g := cbrt_pos (by have := abs_le.1 hθ'; linarith only [this.1])
  have hη : |Pd * W ^ 2 * g ^ 2 - 1| ≤ ψ := by
    have : Pd * cbrt (midR + dc) ^ 2 = Pd * W ^ 2 * g ^ 2 := by rw [hcb]; ring
    rw [← this]; exact hfit
  set η := Pd * W ^ 2 * g ^ 2 - 1 with hηd
  have hPW : Pd * W ^ 2 = (1 + η) * (1 + κ) := by
    have : (1 + κ) = (g ^ 2)⁻¹ := by rw [hκd]; ring
    rw [this, hηd]; field_simp; ring
  set ξ := W ^ 2 * (Pc - Pd) with hξd
  have hξ : |ξ| ≤ E := by
    rw [hξd, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul hW1 hP (abs_nonneg _) (by norm_num)).trans (by linarith only [_hE0])
  set Z := (1 + η) * (1 + κ) + ξ with hZd
  have hWPc : W ^ 2 * Pc = Z := by rw [hZd, ← hPW, hξd]; ring
  set F := (1 + e4) * (1 + e5) * (1 + e6) with hFd
  have hF : |F - 1| ≤ 31 / 10 * ε := by
    have := prod3 hε hε1 h4 h5 h6; rw [hFd]; exact this
  have hyF : y - σ * C = σ * C * (F * Z - 1) := by
    have har : a * r ^ 2 = C * W ^ 2 := by rw [hWr, ← hC3]; ring
    have hy' : y = σ * C * (W ^ 2 * Pc) * F := by
      rw [hy, hFd]; linear_combination (σ * Pc * ((1 + e4) * (1 + e5) * (1 + e6))) * har
    rw [hy', hWPc]; ring
  have hσ : |σ| = 1 := by rcases S with h | h <;> simp [h]
  have hκ' : |κ| ≤ 31 / 10 * ε := hκ.trans hθ
  have hZ1 : |Z - 1| ≤ ψ + E + 32 / 10 * ε := by
    have e : Z - 1 = η + κ + η * κ + ξ := by rw [hZd]; ring
    have hηκ : |η * κ| ≤ ψ * (31 / 10 * ε) := by
      rw [abs_mul]; exact mul_le_mul hη hκ' (abs_nonneg _) hψ0
    have : ψ * (31 / 10 * ε) ≤ ε / 10 := by nlinarith only [hψ, hε]
    rw [e]
    have t1 := abs_add_le (η + κ + η * κ) ξ
    have t2 := abs_add_le (η + κ) (η * κ)
    have t3 := abs_add_le η κ
    linarith only [t1, t2, t3, hη, hκ', hηκ, this, hξ]
  have hZb : |Z| ≤ 102 / 100 := by
    have := abs_le.1 hZ1
    have h2 : 32 / 10 * ε ≤ 1 / 1000 := by nlinarith only [hε1, hε]
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hψ, hE, h2]
  have hFZ : |F * Z - 1| ≤ ψ + E + 8 * ε := by
    have e : F * Z - 1 = (F - 1) * Z + (Z - 1) := by ring
    have : |(F - 1) * Z| ≤ 31 / 10 * ε * (102 / 100) := by
      rw [abs_mul]; exact mul_le_mul hF hZb (abs_nonneg _) (by positivity)
    rw [e]
    have t1 := abs_add_le ((F - 1) * Z) (Z - 1)
    have h3 : 31 / 10 * ε * (102 / 100) ≤ 8 * ε := by nlinarith only [hε]
    linarith only [t1, this, h3, hZ1]
  rw [hyF, abs_mul, abs_mul, hσ, one_mul, abs_of_pos hCp]
  nlinarith only [hFZ, hCp]

end Mathri.Cbrt.Magic
