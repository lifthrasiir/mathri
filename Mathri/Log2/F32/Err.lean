/-
The error of the binary64 kernel of the binary32 `log2`, on real numbers.

With `|w| ≤ 1/256`, the Horner scheme `p = w·(C1 + w·(C2 + … + w·C7))`, rounded at every operation,
is within `2.92·u·|w| + η` of `w·P(w)` (`l2Inner_real`, `l2Q_real`), and `w·P(w)` is within
`2^-54·|w|` of `log2 (1 + w)` under the polynomial obligation (`l2Approx`).

The last two operations, `t = p + Ll` and `y = (k + Lh) + t`, give the bound against
`ℓ = k + λ + log2 (1 + w)` (`λ = -log2 R ≈ Lh + Ll`), relative to `|ℓ|`: `7·u` near `1`, where
`|w|` is at most `1.1·|ℓ|` (`l2Near_real`), and `1.75·u` when `|ℓ| ≥ 1/32` (`l2Far_real`).
-/
module

import Mathri.Sin.F32.CR.Kernel
public import Mathri.Real.Log2
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Log2

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Sin

/-- The inner polynomial `C1 + w·(C2 + … + w·C7)`. -/
noncomputable def l2InnerR (c1 c2 c3 c4 c5 c6 c7 w : ℝ) : ℝ :=
  c1 + w * (c2 + w * (c3 + w * (c4 + w * (c5 + w * (c6 + w * c7)))))

/-- One Horner step `a' = RN(c + RN(w·a))`, with `a` within `δ` of `P`. -/
private theorem l2Step {w c a P m a' δ A C A' δ' : ℝ} (hw : |w| ≤ 1 / 256) (hc : |c| ≤ C)
    (ha : |a - P| ≤ δ) (hA : |a| ≤ A)
    (em : |m - w * a| ≤ u * |w * a| + η) (ea : |a' - (c + m)| ≤ u * |c + m| + η)
    (hA' : (C + 2 * A / 256) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 190 ≤ A')
    (hδ' : (C + 3 * A / 256) / 2 ^ 53 + δ / 256 + 3 / 2 ^ 200 ≤ δ') :
    |a' - (c + w * P)| ≤ δ' ∧ |a'| ≤ A' := by
  replace em := weaken_η em
  replace ea := weaken_η ea
  have hA0 : 0 ≤ A := (abs_nonneg a).trans hA
  have hwa : |w * a| ≤ A / 256 := by
    have := pm hw hA; linarith only [this]
  have hwd : |w * a - w * P| ≤ δ / 256 := by
    rw [← mul_sub]; have := pm hw ha; linarith only [this]
  have hm : |m| ≤ 2 * A / 256 + 1 / 2 ^ 200 := by
    have := abs_le_of_sub em; linarith only [this, hwa, hA0]
  have hcm : |c + m| ≤ C + 2 * A / 256 + 1 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [hc, hm])
  have hmP : |m - w * P| ≤ 1 / 9007199254740992 * (A / 256) + 1 / 2 ^ 200 + δ / 256 := by
    have e : m - w * P = (m - w * a) + (w * a - w * P) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : 1 / 9007199254740992 * |w * a| ≤ 1 / 9007199254740992 * (A / 256) :=
      mul_le_mul_of_nonneg_left hwa (by norm_num)
    linarith only [em, hwd, this]
  have hcm' : 1 / 9007199254740992 * |c + m| ≤
      1 / 9007199254740992 * (C + 2 * A / 256 + 1 / 2 ^ 200) :=
    mul_le_mul_of_nonneg_left hcm (by norm_num)
  constructor
  · have e : a' - (c + w * P) = (a' - (c + m)) + (m - w * P) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [ea, hmP, hcm', hδ']
  · have := abs_le_of_sub ea
    have hC0 : 0 ≤ C := (abs_nonneg c).trans hc
    linarith only [this, hcm, hcm', hA', hC0, hA0]

/-- The inner polynomial, rounded at every operation: each error hypothesis is one operation. -/
theorem l2Inner_real {w c1 c2 c3 c4 c5 c6 c7 m7 a6 m6 a5 m5 a4 m4 a3 m3 a2 m2 a1 : ℝ}
    (hw : |w| ≤ 1 / 256) (hc1 : |c1| ≤ 1443 / 1000) (hc2 : |c2| ≤ 73 / 100)
    (hc3 : |c3| ≤ 49 / 100) (hc4 : |c4| ≤ 37 / 100) (hc5 : |c5| ≤ 29 / 100) (hc6 : |c6| ≤ 1 / 4)
    (hc7 : |c7| ≤ 21 / 100)
    (em7 : |m7 - w * c7| ≤ u * |w * c7| + η) (ea6 : |a6 - (c6 + m7)| ≤ u * |c6 + m7| + η)
    (em6 : |m6 - w * a6| ≤ u * |w * a6| + η) (ea5 : |a5 - (c5 + m6)| ≤ u * |c5 + m6| + η)
    (em5 : |m5 - w * a5| ≤ u * |w * a5| + η) (ea4 : |a4 - (c4 + m5)| ≤ u * |c4 + m5| + η)
    (em4 : |m4 - w * a4| ≤ u * |w * a4| + η) (ea3 : |a3 - (c3 + m4)| ≤ u * |c3 + m4| + η)
    (em3 : |m3 - w * a3| ≤ u * |w * a3| + η) (ea2 : |a2 - (c2 + m3)| ≤ u * |c2 + m3| + η)
    (em2 : |m2 - w * a2| ≤ u * |w * a2| + η) (ea1 : |a1 - (c1 + m2)| ≤ u * |c1 + m2| + η) :
    |a1 - l2InnerR c1 c2 c3 c4 c5 c6 c7 w| ≤ 147 / 100 / 2 ^ 53 ∧ |a1| ≤ 145 / 100 := by
  have z7 : |c7 - c7| ≤ 0 := by simp
  obtain ⟨d6, b6⟩ := l2Step (A' := 252 / 1000) (δ' := 26 / 100 / 2 ^ 53) hw hc6 z7 hc7 em7 ea6
    (by norm_num) (by norm_num)
  obtain ⟨d5, b5⟩ := l2Step (A' := 293 / 1000) (δ' := 30 / 100 / 2 ^ 53) hw hc5 d6 b6 em6 ea5
    (by norm_num) (by norm_num)
  obtain ⟨d4, b4⟩ := l2Step (A' := 373 / 1000) (δ' := 38 / 100 / 2 ^ 53) hw hc4 d5 b5 em5 ea4
    (by norm_num) (by norm_num)
  obtain ⟨d3, b3⟩ := l2Step (A' := 494 / 1000) (δ' := 50 / 100 / 2 ^ 53) hw hc3 d4 b4 em4 ea3
    (by norm_num) (by norm_num)
  obtain ⟨d2, b2⟩ := l2Step (A' := 735 / 1000) (δ' := 75 / 100 / 2 ^ 53) hw hc2 d3 b3 em3 ea2
    (by norm_num) (by norm_num)
  obtain ⟨d1, b1⟩ := l2Step (A' := 145 / 100) (δ' := 147 / 100 / 2 ^ 53) hw hc1 d2 b2 em2 ea1
    (by norm_num) (by norm_num)
  exact ⟨d1, b1⟩

/-- The last product `q = RN(w·a1)`, relative to `|w|`. -/
theorem l2Q_real {w a1 P q : ℝ} (ha : |a1 - P| ≤ 147 / 100 / 2 ^ 53) (hA : |a1| ≤ 145 / 100)
    (eq : |q - w * a1| ≤ u * |w * a1| + η) :
    |q - w * P| ≤ 292 / 100 / 2 ^ 53 * |w| + η := by
  rw [u_eq] at eq
  have h1 : |w * a1 - w * P| ≤ |w| * (147 / 100 / 2 ^ 53) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg w)
  have h2 : |w * a1| ≤ |w| * (145 / 100) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hA (abs_nonneg w)
  have e : q - w * P = (q - w * a1) + (w * a1 - w * P) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have : 1 / 9007199254740992 * |w * a1| ≤ 1 / 9007199254740992 * (|w| * (145 / 100)) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  linarith only [eq, h1, this]

/-- The Taylor polynomial of `log (1 + w)` of degree `7`, over `log 2`, is within `2^-55·|w|` of
`log2 (1 + w)` on `|w| ≤ 1/256`. -/
theorem l2Rem {w : ℝ} (hw : |w| ≤ 1 / 256) :
    |(Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4 + w ^ 5 / 5 - w ^ 6 / 6 + w ^ 7 / 7)) /
      Real.log 2| ≤ |w| / 2 ^ 55 := by
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hL1 : 69 / 100 ≤ L := by have := Mathri.Real.log2_gt; linarith
  have hT := Mathri.Real.log_one_add_taylor7 (w := w) (hw.trans_lt (by norm_num))
  have hw0 := abs_nonneg w
  have hR : |w| ^ 8 / (1 - |w|) / L ≤ |w| / 2 ^ 55 := by
    have h7 : |w| ^ 7 ≤ (1 / 256) ^ 7 := pow_le_pow_left₀ hw0 hw 7
    have hd : (255 / 256 : ℝ) ≤ 1 - |w| := by linarith
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have e : |w| ^ 8 = |w| * |w| ^ 7 := by ring
    rw [e]
    have h3 : |w| * |w| ^ 7 * 2 ^ 55 ≤ |w| * ((1 / 256) ^ 7 * 2 ^ 55) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) hw0
    have h4 : |w| * ((1 / 256) ^ 7 * 2 ^ 55) ≤ |w| * ((1 - |w|) * L) := by
      apply mul_le_mul_of_nonneg_left _ hw0
      have : (255 / 256 : ℝ) * (69 / 100) ≤ (1 - |w|) * L := mul_le_mul hd hL1 (by norm_num) (by linarith)
      linarith only [this]
    linarith only [h3, h4]
  rw [abs_div, abs_of_pos hL0]
  exact (div_le_div_of_nonneg_right hT hL0.le).trans hR

/-- **The approximation**: `w·P(w)` against `log2 (1 + w)`, from the obligation `hob` on the
difference of the coefficients with the Taylor ones, `(-1)^(j+1)/(j·log 2)`. -/
theorem l2Approx {c1 c2 c3 c4 c5 c6 c7 : ℝ}
    (hob : ∀ w ∈ Set.Icc (-1 / 256 : ℝ) (1 / 256),
      ∀ L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi,
        |w * (c1 - 1 / (1 * L)) + w ^ 2 * (c2 - -1 / (2 * L)) + w ^ 3 * (c3 - 1 / (3 * L)) +
          w ^ 4 * (c4 - -1 / (4 * L)) + w ^ 5 * (c5 - 1 / (5 * L)) + w ^ 6 * (c6 - -1 / (6 * L)) +
          w ^ 7 * (c7 - 1 / (7 * L))| ≤ |w| / 2 ^ 55)
    {w : ℝ} (hw : |w| ≤ 1 / 256) :
    |w * l2InnerR c1 c2 c3 c4 c5 c6 c7 w - Real.logb 2 (1 + w)| ≤ |w| / 2 ^ 54 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hob' := hob w ⟨by linarith [(abs_le.1 hw).1], (abs_le.1 hw).2⟩ L ⟨h1, h2⟩
  have hT' := l2Rem hw
  set S := w - w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4 + w ^ 5 / 5 - w ^ 6 / 6 + w ^ 7 / 7 with hS
  have e : w * l2InnerR c1 c2 c3 c4 c5 c6 c7 w - Real.logb 2 (1 + w) =
      (w * (c1 - 1 / (1 * L)) + w ^ 2 * (c2 - -1 / (2 * L)) + w ^ 3 * (c3 - 1 / (3 * L)) +
        w ^ 4 * (c4 - -1 / (4 * L)) + w ^ 5 * (c5 - 1 / (5 * L)) + w ^ 6 * (c6 - -1 / (6 * L)) +
        w ^ 7 * (c7 - 1 / (7 * L))) - (Real.log (1 + w) - S) / L := by
    rw [Mathri.Real.logb2_eq, hS]; unfold l2InnerR; field_simp; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith only [hob', hT']

theorem le_add_η2 (a : ℝ) : a + η ≤ a + 2 * η := by
  have h : (0 : ℝ) ≤ η := by positivity
  generalize η = E at h ⊢
  linarith only [h]

/-- **Near `1`**: the last two operations, with `|w| ≤ 1.1·|ℓ|`, the table's contributions small
against `|ℓ|`, and the tail's approximation `p` within `A·|w| + 2η` of `log2 (1 + w)`. -/
theorem l2NearA {ℓ ℓ1 lam w p t s0 y ll lh k A : ℝ}
    (hℓ : ℓ = k + lam + ℓ1) (hs0 : s0 = k + lh) (hA0 : 0 ≤ A) (hA : A ≤ 1 / 2 ^ 20)
    (hw : |w| ≤ 11 / 10 * |ℓ|) (hℓ1 : |ℓ1| ≤ 1449 / 1000 * |w|)
    (hp : |p - ℓ1| ≤ A * |w| + 2 * η)
    (hll : |ll| ≤ |ℓ| / 2 ^ 30) (hlam : |lh + ll - lam| ≤ |ℓ| / 2 ^ 60)
    (et : |t - (p + ll)| ≤ u * |p + ll| + η) (ey : |y - (s0 + t)| ≤ u * |s0 + t| + η) :
    |y - ℓ| ≤ (27 / 10 * u + 11 / 10 * A) * |ℓ| + 8 * η := by
  rw [u_eq] at et ey ⊢
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  generalize η = E at hη0 hη1 hp et ey ⊢
  have hℓ0 := abs_nonneg ℓ
  have hAw : A * |w| ≤ A * (11 / 10 * |ℓ|) := mul_le_mul_of_nonneg_left hw hA0
  have hAℓ : A * |ℓ| ≤ 1 / 2 ^ 20 * |ℓ| := mul_le_mul_of_nonneg_right hA hℓ0
  have a3 : |p - ℓ1| ≤ 11 / 10 * (A * |ℓ|) + 2 * E := by linarith only [hp, hAw]
  have hpl : |p + ll| ≤ 16 / 10 * |ℓ| + 2 * E := by
    have e : p + ll = ℓ1 + (p - ℓ1) + ll := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have := abs_add_le ℓ1 (p - ℓ1)
    linarith only [this, hll, a3, hAℓ, hw, hℓ1, hℓ0]
  have hst : |s0 + t| ≤ |ℓ| + |t - (p + ll)| + |p - ℓ1| + |lh + ll - lam| := by
    have e : s0 + t = ℓ + (t - (p + ll)) + (p - ℓ1) + (lh + ll - lam) := by rw [hℓ, hs0]; ring
    rw [e]; exact abs_add4 _ _ _ _
  have e : y - ℓ = (y - (s0 + t)) + (t - (p + ll)) + (p - ℓ1) + (lh + ll - lam) := by
    rw [hℓ, hs0]; ring
  rw [e]
  refine (abs_add4 _ _ _ _).trans ?_
  have a1 : 1 / 9007199254740992 * |p + ll| ≤ 1 / 9007199254740992 * (16 / 10 * |ℓ| + 2 * E) :=
    mul_le_mul_of_nonneg_left hpl (by norm_num)
  have a2 : |t - (p + ll)| ≤ 1 / 9007199254740992 * (16 / 10 * |ℓ| + 2 * E) + E := by
    linarith only [et, a1]
  have a6 : |s0 + t| ≤ |ℓ| * (1 + 1 / 2 ^ 19) + 5 * E := by
    linarith only [hst, a2, a3, hAℓ, hlam, hℓ0, hη0]
  have a7 : 1 / 9007199254740992 * |s0 + t| ≤
      1 / 9007199254740992 * (|ℓ| * (1 + 1 / 2 ^ 19) + 5 * E) :=
    mul_le_mul_of_nonneg_left a6 (by norm_num)
  have e2 : (27 / 10 * (1 / 9007199254740992) + 11 / 10 * A) * |ℓ| =
      27 / 10 * (1 / 9007199254740992) * |ℓ| + 11 / 10 * (A * |ℓ|) := by ring
  rw [e2]
  linarith only [ey, a7, a2, a3, hlam, hℓ0, hη0, hη1]

/-- **Near `1`**, for the tail of `l2KerF`. -/
private theorem l2Near_real {ℓ ℓ1 lam w p t s0 y ll lh k : ℝ}
    (hℓ : ℓ = k + lam + ℓ1) (hs0 : s0 = k + lh)
    (hw : |w| ≤ 11 / 10 * |ℓ|) (hℓ1 : |ℓ1| ≤ 1449 / 1000 * |w|)
    (hp : |p - ℓ1| ≤ 35 / 10 / 2 ^ 53 * |w| + η)
    (hll : |ll| ≤ |ℓ| / 2 ^ 30) (hlam : |lh + ll - lam| ≤ |ℓ| / 2 ^ 60)
    (et : |t - (p + ll)| ≤ u * |p + ll| + η) (ey : |y - (s0 + t)| ≤ u * |s0 + t| + η) :
    |y - ℓ| ≤ 7 * u * |ℓ| + 8 * η := by
  have h := l2NearA hℓ hs0 (by norm_num) (by norm_num) hw hℓ1 (hp.trans (le_add_η2 _)) hll hlam et ey
  have hc : (27 / 10 * u + 11 / 10 * (35 / 10 / 2 ^ 53)) * |ℓ| ≤ 7 * u * |ℓ| := by
    rw [u_eq]; exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg ℓ)
  exact h.trans (add_le_add_left hc _)

/-- **Away from `1`**: the last two operations, with `|ℓ| ≥ 1/32`, `|w| ≤ 1/256`, and the tail's
approximation `p` within `A·|w| + 2η` of `log2 (1 + w)`. -/
theorem l2FarA {ℓ ℓ1 lam w p t s0 y ll lh k A : ℝ}
    (hℓ : ℓ = k + lam + ℓ1) (hs0 : s0 = k + lh) (hℓ0 : 1 / 32 ≤ |ℓ|) (hA0 : 0 ≤ A)
    (hA : A ≤ 1 / 2 ^ 20)
    (hw : |w| ≤ 1 / 256) (hℓ1 : |ℓ1| ≤ 1449 / 1000 * |w|)
    (hp : |p - ℓ1| ≤ A * |w| + 2 * η)
    (hll : |ll| ≤ 1 / 2 ^ 44) (hlam : |lh + ll - lam| ≤ 1 / 2 ^ 90)
    (et : |t - (p + ll)| ≤ u * |p + ll| + η) (ey : |y - (s0 + t)| ≤ u * |s0 + t| + η) :
    |y - ℓ| ≤ (6 / 5 * u + A / 8) * |ℓ| + 8 * η := by
  rw [u_eq] at et ey ⊢
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  generalize η = E at hη0 hη1 hp et ey ⊢
  have hw0 := abs_nonneg w
  have hAw : A * |w| ≤ A * (1 / 256) := mul_le_mul_of_nonneg_left hw hA0
  have hAℓ : A * (1 / 32) ≤ A * |ℓ| := mul_le_mul_of_nonneg_left hℓ0 hA0
  have a3 : |p - ℓ1| ≤ A / 256 + 2 * E := by linarith only [hp, hAw]
  have hpl : |p + ll| ≤ 1 / 170 + 2 * E := by
    have e : p + ll = ℓ1 + (p - ℓ1) + ll := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have := abs_add_le ℓ1 (p - ℓ1)
    linarith only [this, hll, a3, hA, hw, hℓ1, hw0]
  have hst : |s0 + t| ≤ |ℓ| + |t - (p + ll)| + |p - ℓ1| + |lh + ll - lam| := by
    have e : s0 + t = ℓ + (t - (p + ll)) + (p - ℓ1) + (lh + ll - lam) := by rw [hℓ, hs0]; ring
    rw [e]; exact abs_add4 _ _ _ _
  have e : y - ℓ = (y - (s0 + t)) + (t - (p + ll)) + (p - ℓ1) + (lh + ll - lam) := by
    rw [hℓ, hs0]; ring
  rw [e]
  refine (abs_add4 _ _ _ _).trans ?_
  have a1 : 1 / 9007199254740992 * |p + ll| ≤ 1 / 9007199254740992 * (1 / 170 + 2 * E) :=
    mul_le_mul_of_nonneg_left hpl (by norm_num)
  have a2 : |t - (p + ll)| ≤ 1 / 9007199254740992 * (1 / 170 + 2 * E) + E := by
    linarith only [et, a1]
  have a6 : |s0 + t| ≤ |ℓ| + 1 / 2 ^ 27 + 5 * E := by
    linarith only [hst, a2, a3, hA, hlam, hη0, hη1]
  have a7 : 1 / 9007199254740992 * |s0 + t| ≤
      1 / 9007199254740992 * (|ℓ| + 1 / 2 ^ 27 + 5 * E) :=
    mul_le_mul_of_nonneg_left a6 (by norm_num)
  have e2 : (6 / 5 * (1 / 9007199254740992) + A / 8) * |ℓ| =
      6 / 5 * (1 / 9007199254740992) * |ℓ| + (A * |ℓ|) / 8 := by ring
  rw [e2]
  linarith only [ey, a7, a2, a3, hAℓ, hlam, hℓ0, hη0, hη1]

/-- **Away from `1`**, for the tail of `l2KerF`. -/
private theorem l2Far_real {ℓ ℓ1 lam w p t s0 y ll lh k : ℝ}
    (hℓ : ℓ = k + lam + ℓ1) (hs0 : s0 = k + lh) (hℓ0 : 1 / 32 ≤ |ℓ|)
    (hw : |w| ≤ 1 / 256) (hℓ1 : |ℓ1| ≤ 1449 / 1000 * |w|)
    (hp : |p - ℓ1| ≤ 35 / 10 / 2 ^ 53 * |w| + η)
    (hll : |ll| ≤ 1 / 2 ^ 44) (hlam : |lh + ll - lam| ≤ 1 / 2 ^ 90)
    (et : |t - (p + ll)| ≤ u * |p + ll| + η) (ey : |y - (s0 + t)| ≤ u * |s0 + t| + η) :
    |y - ℓ| ≤ 7 / 4 * u * |ℓ| + 8 * η := by
  have h := l2FarA hℓ hs0 hℓ0 (by norm_num) (by norm_num) hw hℓ1 (hp.trans (le_add_η2 _)) hll hlam
    et ey
  have hc : (6 / 5 * u + 35 / 10 / 2 ^ 53 / 8) * |ℓ| ≤ 7 / 4 * u * |ℓ| := by
    rw [u_eq]; exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg ℓ)
  exact h.trans (add_le_add_left hc _)

end Mathri.Log2
