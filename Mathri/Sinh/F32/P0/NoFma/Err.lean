/-
The errors of the FMA-free binary32 `sinh` and `cosh` kernels. With `N`, `ρ = a - N·log 2` of the
reduction (`nfRed`),

    sinh a = sinh(N·log 2)·cosh ρ + cosh(N·log 2)·sinh ρ,   sinh(N·log 2) = (2^N - 2^-N)/2
                                                                                  (`nf_ident`),

`C` and `S` are within `2^-31` and `2^-35` of `cosh ρ` and `sinh ρ` (`nfCS`, through the
polynomials and `nf_lip`), and `X·C + Y·S`, with `X`, `Y` within `2^-53` of `Xt`, `Yt ≤ P`, is
within `Xt/2^31 + Yt/2^35 + P/2^48` of `Xt·cosh ρ + Yt·sinh ρ` (`nf_comb`).
-/
module

public import Mathri.Sinh.F32.P0.NoFma.Red
public import Mathri.Sinh.F32.P0.NoFma.Poly
import Mathri.Real.Sinh
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## Real facts -/

/-- `e^t` on `|t| ≤ 0.3467`. -/
theorem nf_expb {t : ℝ} (ht : |t| ≤ 3467 / 10000) :
    6533 / 10000 ≤ Real.exp t ∧ Real.exp t ≤ 142 / 100 := by
  have h1 := Real.add_one_le_exp t
  have h2 := (abs_le.1 (Mathri.Real.exp_taylor5 (t := t) (ht.trans (by norm_num)))).2
  have ha := abs_nonneg t
  have p : ∀ k : ℕ, t ^ k ≤ |t| ^ k := fun k => (le_abs_self _).trans (abs_pow t k).le
  have q : ∀ k : ℕ, |t| ^ k ≤ (3467 / 10000) ^ k := fun k => pow_le_pow_left₀ ha ht k
  have l0 := (abs_le.1 ht).1
  constructor
  · linarith only [h1, l0]
  · have p1 := le_abs_self t
    have p2 := p 2; have p3 := p 3; have p4 := p 4; have p5 := p 5
    have q2 := q 2; have q3 := q 3; have q4 := q 4; have q5 := q 5; have q6 := q 6
    linarith only [h2, p1, p2, p3, p4, p5, ht, q2, q3, q4, q5, q6]

/-- `cosh` and `sinh` move by at most `2^-42` over `2^-44`, around `|ρ| ≤ 0.3466`. -/
theorem nf_lip {R ρ : ℝ} (hρ : |ρ| ≤ 3466 / 10000) (hd : |R - ρ| ≤ 1 / 2 ^ 44) :
    |Real.cosh R - Real.cosh ρ| ≤ 1 / 2 ^ 42 ∧ |Real.sinh R - Real.sinh ρ| ≤ 1 / 2 ^ 42 := by
  have e1 : Real.exp R - Real.exp ρ = Real.exp ρ * (Real.exp (R - ρ) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  have e2 : Real.exp (-R) - Real.exp (-ρ) = Real.exp (-ρ) * (Real.exp (-(R - ρ)) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  have d1 := Real.abs_exp_sub_one_le (x := R - ρ) (hd.trans (by norm_num))
  have d2 := Real.abs_exp_sub_one_le (x := -(R - ρ)) (by rw [abs_neg]; exact hd.trans (by norm_num))
  rw [abs_neg] at d2
  obtain ⟨-, u1⟩ := nf_expb (t := ρ) (hρ.trans (by norm_num))
  obtain ⟨-, u2⟩ := nf_expb (t := -ρ) (by rw [abs_neg]; exact hρ.trans (by norm_num))
  have k1 : |Real.exp R - Real.exp ρ| ≤ 142 / 100 * (2 * (1 / 2 ^ 44)) := by
    rw [e1, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul u1 (d1.trans (by linarith only [hd])) (abs_nonneg _) (by norm_num)
  have k2 : |Real.exp (-R) - Real.exp (-ρ)| ≤ 142 / 100 * (2 * (1 / 2 ^ 44)) := by
    rw [e2, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul u2 (d2.trans (by linarith only [hd])) (abs_nonneg _) (by norm_num)
  rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
  constructor
  · have e : (Real.exp R + Real.exp (-R)) / 2 - (Real.exp ρ + Real.exp (-ρ)) / 2 =
        ((Real.exp R - Real.exp ρ) + (Real.exp (-R) - Real.exp (-ρ))) / 2 := by ring
    rw [e, abs_div, abs_two]
    have := abs_add_le (Real.exp R - Real.exp ρ) (Real.exp (-R) - Real.exp (-ρ))
    linarith only [this, k1, k2]
  · have e : (Real.exp R - Real.exp (-R)) / 2 - (Real.exp ρ - Real.exp (-ρ)) / 2 =
        ((Real.exp R - Real.exp ρ) - (Real.exp (-R) - Real.exp (-ρ))) / 2 := by ring
    rw [e, abs_div, abs_two]
    have := abs_sub (Real.exp R - Real.exp ρ) (Real.exp (-R) - Real.exp (-ρ))
    linarith only [this, k1, k2]

/-- `cosh ρ` and `sinh ρ` on `|ρ| ≤ 0.3466`. -/
theorem nf_csb {ρ : ℝ} (hρ : |ρ| ≤ 3466 / 10000) :
    1 ≤ Real.cosh ρ ∧ Real.cosh ρ ≤ 142 / 100 ∧ |Real.sinh ρ| ≤ 384 / 1000 := by
  obtain ⟨l1, u1⟩ := nf_expb (t := ρ) (hρ.trans (by norm_num))
  obtain ⟨l2, u2⟩ := nf_expb (t := -ρ) (by rw [abs_neg]; exact hρ.trans (by norm_num))
  refine ⟨Real.one_le_cosh ρ, ?_, ?_⟩
  · rw [Real.cosh_eq]; linarith only [u1, u2]
  · rw [Real.sinh_eq, abs_le]; constructor <;> linarith only [l1, u1, l2, u2]

/-- **The identity** behind the kernels. -/
theorem nf_ident (N : ℕ) (ρ : ℝ) :
    Real.sinh (N * Real.log 2 + ρ) = (2 ^ N / 2 - 1 / (2 ^ N * 2)) * Real.cosh ρ +
        (2 ^ N / 2 + 1 / (2 ^ N * 2)) * Real.sinh ρ ∧
      Real.cosh (N * Real.log 2 + ρ) = (2 ^ N / 2 + 1 / (2 ^ N * 2)) * Real.cosh ρ +
        (2 ^ N / 2 - 1 / (2 ^ N * 2)) * Real.sinh ρ := by
  have hE : Real.exp (N * Real.log 2) = 2 ^ N := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have hE' : Real.exp (-(N * Real.log 2)) = 1 / 2 ^ N := by rw [Real.exp_neg, hE, one_div]
  rw [Real.sinh_add, Real.cosh_add, Real.sinh_eq (N * Real.log 2), Real.cosh_eq (N * Real.log 2),
    hE, hE']
  constructor <;> ring

/-! ## `C` and `S` -/

/-- `C` and `S` against `cosh ρ` and `sinh ρ`, and `S` against `sinh r`. -/
theorem nfCS {a : Binary64} {ρ : ℝ} (fr : Fin64 (nfR a)) (hρ : |ρ| ≤ 3466 / 10000)
    (hr : |val (nfR a) - ρ| ≤ 1 / 2 ^ 44) :
    Fin64 (nfC a) ∧ |val (nfC a) - Real.cosh ρ| ≤ 1 / 2 ^ 31 ∧
      Fin64 (nfS a) ∧ |val (nfS a) - Real.sinh ρ| ≤ 1 / 2 ^ 35 ∧
      |val (nfS a) - Real.sinh (val (nfR a))| ≤ |val (nfR a)| / 2 ^ 34 + 1 / 2 ^ 196 := by
  have hR : |val (nfR a)| ≤ 3467 / 10000 := by
    have := abs_le_of_sub hr; linarith only [this, hρ]
  obtain ⟨fC, eC⟩ := nfCP_spec fr hR
  obtain ⟨fS, eS⟩ := nfSP_spec fr hR
  have pC := nfCR_spec hR
  have pS := nfSR_spec hR
  obtain ⟨lC, lS⟩ := nf_lip hρ hr
  have hRa := abs_nonneg (val (nfR a))
  have tS : |val (nfS a) - Real.sinh (val (nfR a))| ≤ |val (nfR a)| / 2 ^ 34 + 1 / 2 ^ 196 := by
    have e : val (nfS a) - Real.sinh (val (nfR a)) =
        (val (nfS a) - nfSR (val (nfR a))) + (nfSR (val (nfR a)) - Real.sinh (val (nfR a))) := by
      ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    unfold nfS; linarith only [eS, pS, hRa]
  refine ⟨fC, ?_, fS, ?_, tS⟩
  · have e : val (nfC a) - Real.cosh ρ = (val (nfC a) - nfCR (val (nfR a))) +
        (nfCR (val (nfR a)) - Real.cosh (val (nfR a))) + (Real.cosh (val (nfR a)) - Real.cosh ρ) := by
      ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have := abs_add_le (val (nfC a) - nfCR (val (nfR a)))
      (nfCR (val (nfR a)) - Real.cosh (val (nfR a)))
    unfold nfC at *; linarith only [this, eC, pC, lC]
  · have e : val (nfS a) - Real.sinh ρ = (val (nfS a) - Real.sinh (val (nfR a))) +
        (Real.sinh (val (nfR a)) - Real.sinh ρ) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [tS, lS, hR, hRa]

/-! ## Combining -/

/-- `X·C + Y·S` with `X`, `Y` within `2^-53` of `Xt`, `Yt ≤ P` and `C`, `S` within `2^-31` and
`2^-35` of `c`, `σ`. -/
theorem nf_comb {X Y C S : Binary64} {Xt Yt c σ P : ℝ} (fX : Fin64 X) (fY : Fin64 Y)
    (fC : Fin64 C) (fS : Fin64 S) (hP1 : 1 ≤ P) (hP2 : P ≤ 2 ^ 131)
    (hX0 : 0 ≤ Xt) (hX1 : Xt ≤ P) (hY0 : 0 ≤ Yt) (hY1 : Yt ≤ P)
    (eX : |val X - Xt| ≤ 1 / 9007199254740992 * |Xt| + 1 / 2 ^ 200)
    (eY : |val Y - Yt| ≤ 1 / 9007199254740992 * |Yt| + 1 / 2 ^ 200)
    (eC : |val C - c| ≤ 1 / 2 ^ 31) (hc : |c| ≤ 142 / 100)
    (eS : |val S - σ| ≤ 1 / 2 ^ 35) (hσ : |σ| ≤ 1 / 2) :
    Fin64 (X * C + Y * S) ∧
      |val (X * C + Y * S) - (Xt * c + Yt * σ)| ≤ Xt / 2 ^ 31 + Yt / 2 ^ 35 + P / 2 ^ 48 := by
  rw [abs_of_nonneg hX0] at eX
  rw [abs_of_nonneg hY0] at eY
  have hXa : |val X| ≤ 2 * P := by
    have := abs_le_of_sub eX; rw [abs_of_nonneg hX0] at this; linarith only [this, hX1, hP1]
  have hYa : |val Y| ≤ 2 * P := by
    have := abs_le_of_sub eY; rw [abs_of_nonneg hY0] at this; linarith only [this, hY1, hP1]
  have hCa : |val C| ≤ 143 / 100 := by have := abs_le_of_sub eC; linarith only [this, hc]
  have hSa : |val S| ≤ 51 / 100 := by have := abs_le_of_sub eS; linarith only [this, hσ]
  have b1 : |val X * val C| ≤ 2 * P * (143 / 100) := pm hXa hCa
  have b2 : |val Y * val S| ≤ 2 * P * (51 / 100) := pm hYa hSa
  have hB : (2 : ℝ) ^ 131 * 3 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨f1, e1⟩ := st_mul fX fC (b1.trans (by linarith only [hP2, hB]))
  obtain ⟨f2, e2⟩ := st_mul fY fS (b2.trans (by linarith only [hP2, hB]))
  have d1 : |val X * val C - Xt * c| ≤
      (1 / 9007199254740992 * Xt + 1 / 2 ^ 200) * (143 / 100) + Xt * (1 / 2 ^ 31) :=
    err_mul eX eC (by rw [abs_of_nonneg hX0]) hCa
  have d2 : |val Y * val S - Yt * σ| ≤
      (1 / 9007199254740992 * Yt + 1 / 2 ^ 200) * (51 / 100) + Yt * (1 / 2 ^ 35) :=
    err_mul eY eS (by rw [abs_of_nonneg hY0]) hSa
  have g1 : |val (X * C) - Xt * c| ≤ Xt / 2 ^ 31 + 1 / 2 ^ 50 * P := by
    have e : val (X * C) - Xt * c = (val (X * C) - val X * val C) + (val X * val C - Xt * c) := by
      ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [e1, d1, b1, hX1, hP1]
  have g2 : |val (Y * S) - Yt * σ| ≤ Yt / 2 ^ 35 + 1 / 2 ^ 50 * P := by
    have e : val (Y * S) - Yt * σ = (val (Y * S) - val Y * val S) + (val Y * val S - Yt * σ) := by
      ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [e2, d2, b2, hY1, hP1]
  have hXc : |Xt * c| ≤ P * (142 / 100) := pm (by rw [abs_of_nonneg hX0]; exact hX1) hc
  have hYs : |Yt * σ| ≤ P * (1 / 2) := pm (by rw [abs_of_nonneg hY0]; exact hY1) hσ
  have b3 : |val (X * C) + val (Y * S)| ≤ 2 * P := by
    refine (abs_add_le _ _).trans ?_
    have := abs_le_of_sub g1; have := abs_le_of_sub g2
    linarith only [this, ‹|val (X * C)| ≤ _›, hXc, hYs, hX1, hY1, hP1]
  obtain ⟨f3, e3⟩ := st_add f1 f2 (b3.trans (by linarith only [hP2, hB]))
  refine ⟨f3, ?_⟩
  have e : val (X * C + Y * S) - (Xt * c + Yt * σ) = (val (X * C + Y * S) -
      (val (X * C) + val (Y * S))) + ((val (X * C) - Xt * c) + (val (Y * S) - Yt * σ)) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have := abs_add_le (val (X * C) - Xt * c) (val (Y * S) - Yt * σ)
  linarith only [this, e3, g1, g2, b3, hP1]

end Mathri.Sinh
