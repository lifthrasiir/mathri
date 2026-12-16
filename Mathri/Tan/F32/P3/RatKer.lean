/-
The rational kernel of `tanf` on the reduced argument `r`, `S = r²`:

    n = fma(r·s, P'(s), r)       ≈ r·P(S),  P(S) = 1 + S·P'(S)     (`Mathri.Kernel.oddPolyF`)
    d = fma(s, …, 1)              ≈ Q(S)                             (`Mathri.Kernel.hornerF`)

`r·P(S)/Q(S)` approximates `tan r` and `Q(S)/(r·P(S))` approximates `cot r`. This module proves:

* `ratKer_spec`: the relative errors of `n` and `d` from inequalities in `S` alone;
* `rat_approx`: the approximation error from the Taylor polynomials of `sin` and `cos`, as one
  inequality in `S` (`|P·C - Q·S'| + … ≤ ea·Q·L`) that an instance checks with `interval`;
* `tan_of_approx`, `cot_of_approx`: the relative error against `tan r` and `cot r`;
* `tan_pert`, `cot_pert`: from `tan r`, `cot r` to `tan ρ`, `cot ρ` for `r` within `εr` of `ρ`;
* `quot_close`: the binary32 quotient of two values with small relative errors, within `2^3` ulp
  of the value their exact quotient approximates.
-/
module

public import Mathri.Sin.F32.OddPoly
public import Mathri.Real.CosTaylor
import Mathri.Sin.OddPolyApprox
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Tan

open Mathri.F32 Mathri.Kernel Mathri.Real FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## Taylor polynomials -/

/-- `cos` through `x^12`, at `S = x²`. -/
noncomputable abbrev cosT (S : ℝ) : ℝ :=
  1 - S / 2 + S ^ 2 / 24 - S ^ 3 / 720 + S ^ 4 / 40320 - S ^ 5 / 3628800 + S ^ 6 / 479001600

/-- `sin x / x` through `x^12`, at `S = x²`. -/
noncomputable abbrev sinT (S : ℝ) : ℝ :=
  1 - S / 6 + S ^ 2 / 120 - S ^ 3 / 5040 + S ^ 4 / 362880 - S ^ 5 / 39916800 +
    S ^ 6 / 6227020800

theorem cos_sub_cosT (x : ℝ) : |Real.cos x - cosT (x ^ 2)| ≤ |x| ^ 14 / 87178291200 := by
  have h := abs_cos_sub_taylor_le x 13
  rw [show (13 : ℕ) + 1 = 2 * 6 + 2 from rfl, cos_taylor_even x 6] at h
  have e : ∑ j ∈ Finset.range (6 + 1), (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) * x ^ (2 * j) =
      cosT (x ^ 2) := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [e] at h
  have : ((2 * 6 + 2).factorial : ℝ) = 87178291200 := by norm_num [Nat.factorial]
  rw [this] at h
  exact h

theorem sin_sub_sinT (x : ℝ) : |Real.sin x - x * sinT (x ^ 2)| ≤ |x| ^ 14 / 87178291200 := by
  have h := abs_sin_sub_taylor_le x 13
  rw [show (13 : ℕ) + 1 = 2 * 6 + 2 from rfl, sin_taylor_odd x 6] at h
  have e : ∑ j ∈ Finset.range (6 + 1), (-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ) * x ^ (2 * j + 1) =
      x * sinT (x ^ 2) := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [e] at h
  have : ((2 * 6 + 2).factorial : ℝ) = 87178291200 := by norm_num [Nat.factorial]
  rw [this] at h
  exact h

/-- **The approximation**: `|x·P·cos x - Q·sin x| ≤ ea·Q·|sin x|` on `|x| ≤ B`, from one
inequality in `S = x²` with the Taylor polynomials and constant bounds `tc`, `ts` on their
remainders over `|x|`. -/
theorem rat_approx {Pf Qf : ℝ → ℝ} {B ea tc ts : ℝ} (hB1 : B ≤ 1) (hea : 0 ≤ ea)
    (htc : B ^ 13 / 87178291200 ≤ tc) (hts : B ^ 13 / 87178291200 ≤ ts)
    (hQ : ∀ S ∈ Set.Icc 0 (B ^ 2), 0 < Qf S)
    (h : ∀ S ∈ Set.Icc 0 (B ^ 2),
      |Pf S * cosT S - Qf S * sinT S| + |Pf S| * tc + |Qf S| * ts ≤ ea * Qf S * sinL S)
    (x : ℝ) (hx : |x| ≤ B) :
    |x * Pf (x ^ 2) * Real.cos x - Qf (x ^ 2) * Real.sin x| ≤ ea * Qf (x ^ 2) * |Real.sin x| := by
  have hS : x ^ 2 ∈ Set.Icc 0 (B ^ 2) :=
    ⟨sq_nonneg _, by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2⟩
  have hQ0 := hQ _ hS
  have hh := h _ hS
  generalize Pf (x ^ 2) = P at hh ⊢
  generalize Qf (x ^ 2) = Q at hh hQ0 ⊢
  have hc := cos_sub_cosT x
  have hs := sin_sub_sinT x
  have hx0 := abs_nonneg x
  have hx1 : |x| ≤ 1 := hx.trans hB1
  have hBn : 0 ≤ B ^ 13 / 87178291200 := by have : 0 ≤ B := hx0.trans hx; positivity
  have h13 : |x| ^ 14 ≤ |x| * B ^ 13 := by
    rw [show |x| ^ 14 = |x| * |x| ^ 13 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx 13) hx0
  have e : x * P * Real.cos x - Q * Real.sin x =
      x * (P * cosT (x ^ 2) - Q * sinT (x ^ 2)) + x * P * (Real.cos x - cosT (x ^ 2)) -
        Q * (Real.sin x - x * sinT (x ^ 2)) := by ring
  have hL := abs_sin_ge' x
  have hb1 : |x * P * (Real.cos x - cosT (x ^ 2))| ≤ |x| * (|P| * tc) := by
    rw [abs_mul, abs_mul]
    have : |Real.cos x - cosT (x ^ 2)| ≤ tc :=
      hc.trans (by
        have : |x| ^ 14 / 87178291200 ≤ |x| * B ^ 13 / 87178291200 := by gcongr
        refine this.trans ?_
        calc |x| * B ^ 13 / 87178291200 = |x| * (B ^ 13 / 87178291200) := by ring
          _ ≤ 1 * (B ^ 13 / 87178291200) := mul_le_mul_of_nonneg_right hx1 hBn
          _ ≤ tc := by linarith)
    calc |x| * |P| * |Real.cos x - cosT (x ^ 2)| ≤ |x| * |P| * tc := by gcongr
      _ = |x| * (|P| * tc) := by ring
  have hb2 : |Q * (Real.sin x - x * sinT (x ^ 2))| ≤ |x| * (|Q| * ts) := by
    rw [abs_mul]
    have : |Real.sin x - x * sinT (x ^ 2)| ≤ |x| * ts := by
      refine hs.trans ?_
      calc |x| ^ 14 / 87178291200 ≤ |x| * B ^ 13 / 87178291200 := by gcongr
        _ = |x| * (B ^ 13 / 87178291200) := by ring
        _ ≤ |x| * ts := by gcongr
    calc |Q| * |Real.sin x - x * sinT (x ^ 2)| ≤ |Q| * (|x| * ts) := by gcongr
      _ = |x| * (|Q| * ts) := by ring
  rw [e]
  calc _ ≤ |x * (P * cosT (x ^ 2) - Q * sinT (x ^ 2))| + |x * P * (Real.cos x - cosT (x ^ 2))| +
        |Q * (Real.sin x - x * sinT (x ^ 2))| := abs_sub _ _ |>.trans (by
          gcongr; exact abs_add_le _ _)
    _ ≤ |x| * |P * cosT (x ^ 2) - Q * sinT (x ^ 2)| + |x| * (|P| * tc) + |x| * (|Q| * ts) := by
        rw [abs_mul x]; gcongr
    _ = |x| * (|P * cosT (x ^ 2) - Q * sinT (x ^ 2)| + |P| * tc + |Q| * ts) := by ring
    _ ≤ |x| * (ea * Q * sinL (x ^ 2)) := by gcongr
    _ = ea * Q * (|x| * sinL (x ^ 2)) := by ring
    _ ≤ ea * Q * |Real.sin x| := by
        have : 0 ≤ ea * Q := mul_nonneg hea hQ0.le
        gcongr

/-- From the approximation to `tan`. -/
theorem tan_of_approx {x P Q ea : ℝ} (hQ : 0 < Q) (hc : Real.cos x ≠ 0)
    (h : |x * P * Real.cos x - Q * Real.sin x| ≤ ea * Q * |Real.sin x|) :
    |x * P / Q - Real.sin x / Real.cos x| ≤ ea * |Real.sin x / Real.cos x| := by
  have hc0 : 0 < |Real.cos x| := abs_pos.2 hc
  have e : x * P / Q - Real.sin x / Real.cos x =
      (x * P * Real.cos x - Q * Real.sin x) / (Q * Real.cos x) := by
    field_simp
  rw [e, abs_div, abs_mul, abs_of_pos hQ, abs_div, div_le_iff₀ (mul_pos hQ hc0)]
  calc _ ≤ ea * Q * |Real.sin x| := h
    _ = ea * (|Real.sin x| / |Real.cos x|) * (Q * |Real.cos x|) := by
        field_simp

/-- From the approximation to `cot`. -/
theorem cot_of_approx {x P Q ea : ℝ} (hQ : 0 < Q) (hc : Real.cos x ≠ 0) (hs : Real.sin x ≠ 0)
    (hP : x * P ≠ 0) (hea1 : ea < 1)
    (h : |x * P * Real.cos x - Q * Real.sin x| ≤ ea * Q * |Real.sin x|) :
    |Q / (x * P) - Real.cos x / Real.sin x| ≤ ea / (1 - ea) * |Real.cos x / Real.sin x| := by
  have ht := tan_of_approx hQ hc h
  set A := x * P / Q with hA
  set T := Real.sin x / Real.cos x with hT
  have hT0 : T ≠ 0 := div_ne_zero hs hc
  have hA0 : A ≠ 0 := div_ne_zero hP hQ.ne'
  have hTa : 0 < |T| := abs_pos.2 hT0
  have hAa : (1 - ea) * |T| ≤ |A| := by
    have := abs_sub_abs_le_abs_sub T A
    rw [abs_sub_comm] at ht
    linarith
  have e1 : Q / (x * P) = 1 / A := by rw [hA]; field_simp
  have e2 : Real.cos x / Real.sin x = 1 / T := by rw [hT]; field_simp
  rw [e1, e2]
  have e3 : 1 / A - 1 / T = (T - A) / (A * T) := by field_simp
  rw [e3, abs_div, abs_mul, one_div, abs_inv]
  have h1e : 0 < 1 - ea := by linarith
  have hAp : 0 < |A| := abs_pos.2 hA0
  rw [div_le_iff₀ (mul_pos hAp hTa)]
  rw [abs_sub_comm] at ht
  have hea0 : 0 ≤ ea := (mul_nonneg_iff_of_pos_right hTa).1 ((abs_nonneg _).trans ht)
  calc |T - A| ≤ ea * |T| := ht
    _ = ea / (1 - ea) * ((1 - ea) * |T|) := by field_simp
    _ ≤ ea / (1 - ea) * |A| := by gcongr
    _ = ea / (1 - ea) * |T|⁻¹ * (|A| * |T|) := by field_simp

/-! ## From `r` to `ρ` -/

/-- `tan r` against `tan ρ` for `r` within `εr` relative of `ρ`. -/
theorem tan_pert {r ρ εr Lm Cm B : ℝ} (hρ0 : ρ ≠ 0) (hρB : |ρ| ≤ B) (hrB : |r| ≤ B)
    (hεr : 0 ≤ εr) (hεr1 : εr < 1) (hLm : 0 < Lm) (hL : ∀ t ∈ Set.Icc 0 (B ^ 2), Lm ≤ sinL t)
    (hCm : 0 < Cm) (hC : Cm ≤ 1 - B ^ 2 / 2) (hred : |r - ρ| ≤ εr * |ρ|) :
    |Real.sin r / Real.cos r - Real.sin ρ / Real.cos ρ| ≤
      εr / ((1 - εr) * Lm * Cm) * |Real.sin ρ / Real.cos ρ| := by
  have hcos : ∀ y : ℝ, |y| ≤ B → Cm ≤ |Real.cos y| := by
    intro y hy
    have h1 := Real.one_sub_sq_div_two_le_cos (x := y)
    have : y ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    exact hC.trans ((by linarith : 1 - B ^ 2 / 2 ≤ Real.cos y).trans (le_abs_self _))
  have hcr := hcos r hrB
  have hcρ := hcos ρ hρB
  have hρa : 0 < |ρ| := abs_pos.2 hρ0
  have hsρ : Lm * |ρ| ≤ |Real.sin ρ| := by
    have := abs_sin_ge' ρ
    have h2 := hL (ρ ^ 2) ⟨sq_nonneg _, by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρB 2⟩
    have := mul_le_mul_of_nonneg_left h2 (abs_nonneg ρ)
    linarith
  have hcr0 : 0 < |Real.cos r| := lt_of_lt_of_le hCm hcr
  have hcρ0 : 0 < |Real.cos ρ| := lt_of_lt_of_le hCm hcρ
  have e : Real.sin r / Real.cos r - Real.sin ρ / Real.cos ρ =
      Real.sin (r - ρ) / (Real.cos r * Real.cos ρ) := by
    rw [Real.sin_sub]
    field_simp [abs_pos.1 hcr0, abs_pos.1 hcρ0]
  rw [e, abs_div, abs_mul, abs_div]
  have hsd : |Real.sin (r - ρ)| ≤ εr * |ρ| := (Real.abs_sin_le_abs).trans hred
  rw [div_le_iff₀ (mul_pos hcr0 hcρ0)]
  have h1e : 0 < 1 - εr := by linarith
  have hK : 0 < (1 - εr) * Lm * Cm := by positivity
  calc |Real.sin (r - ρ)| ≤ εr * |ρ| := hsd
    _ ≤ εr * (|Real.sin ρ| / Lm) := by
        gcongr; rw [le_div_iff₀ hLm]; linarith
    _ = εr / ((1 - εr) * Lm * Cm) * (|Real.sin ρ| / |Real.cos ρ|) *
          (((1 - εr) * Cm) * |Real.cos ρ|) := by field_simp
    _ ≤ εr / ((1 - εr) * Lm * Cm) * (|Real.sin ρ| / |Real.cos ρ|) *
          (|Real.cos r| * |Real.cos ρ|) := by
        gcongr
        calc (1 - εr) * Cm ≤ 1 * Cm := by gcongr; linarith
          _ ≤ |Real.cos r| := by linarith

/-- `cot r` against `cot ρ` for `r` within `εr` relative of `ρ`. -/
theorem cot_pert {r ρ εr Lm Cm B : ℝ} (hρ0 : ρ ≠ 0) (hρB : |ρ| ≤ B) (hrB : |r| ≤ B)
    (hεr : 0 ≤ εr) (hεr1 : εr < 1) (hLm : 0 < Lm) (hL : ∀ t ∈ Set.Icc 0 (B ^ 2), Lm ≤ sinL t)
    (hCm : 0 < Cm) (hC : Cm ≤ 1 - B ^ 2 / 2) (hred : |r - ρ| ≤ εr * |ρ|) :
    |Real.cos r / Real.sin r - Real.cos ρ / Real.sin ρ| ≤
      εr / ((1 - εr) * Lm * Cm) * |Real.cos ρ / Real.sin ρ| := by
  have hsin : ∀ y : ℝ, |y| ≤ B → Lm * |y| ≤ |Real.sin y| := by
    intro y hy
    have := abs_sin_ge' y
    have h2 := hL (y ^ 2) ⟨sq_nonneg _, by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2⟩
    have := mul_le_mul_of_nonneg_left h2 (abs_nonneg y)
    linarith
  have hcρ : Cm ≤ |Real.cos ρ| := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := ρ)
    have : ρ ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρB 2
    exact hC.trans ((by linarith : 1 - B ^ 2 / 2 ≤ Real.cos ρ).trans (le_abs_self _))
  have hρa : 0 < |ρ| := abs_pos.2 hρ0
  have h1e : 0 < 1 - εr := by linarith
  have hra : (1 - εr) * |ρ| ≤ |r| := by
    have := abs_sub_abs_le_abs_sub ρ r
    rw [abs_sub_comm] at this
    linarith
  have hsr : Lm * ((1 - εr) * |ρ|) ≤ |Real.sin r| :=
    (mul_le_mul_of_nonneg_left hra hLm.le).trans (hsin r hrB)
  have hsρ := hsin ρ hρB
  have hsr0 : 0 < |Real.sin r| := lt_of_lt_of_le (by positivity) hsr
  have hsρ0 : 0 < |Real.sin ρ| := lt_of_lt_of_le (by positivity) hsρ
  have e : Real.cos r / Real.sin r - Real.cos ρ / Real.sin ρ =
      Real.sin (ρ - r) / (Real.sin r * Real.sin ρ) := by
    rw [Real.sin_sub]
    field_simp [abs_pos.1 hsr0, abs_pos.1 hsρ0]
  rw [e, abs_div, abs_mul, abs_div]
  have hsd : |Real.sin (ρ - r)| ≤ εr * |ρ| := by
    refine (Real.abs_sin_le_abs).trans ?_
    rw [abs_sub_comm]; exact hred
  rw [div_le_iff₀ (mul_pos hsr0 hsρ0)]
  calc |Real.sin (ρ - r)| ≤ εr * |ρ| := hsd
    _ = εr / ((1 - εr) * Lm * Cm) * (Cm / |Real.sin ρ|) *
          ((Lm * ((1 - εr) * |ρ|)) * |Real.sin ρ|) := by field_simp
    _ ≤ εr / ((1 - εr) * Lm * Cm) * (|Real.cos ρ| / |Real.sin ρ|) *
          (|Real.sin r| * |Real.sin ρ|) := by gcongr

/-! ## The kernel's rounding errors -/

/-- `n ≈ r·P(S)` and `d ≈ Q(S)` within relative `e1`, `e2`. -/
theorem ratKer_spec (a : Binary32) (as : List Binary32) (ONE : Binary32) (bs : List Binary32)
    (ha : Fin32 a) (has : ∀ c ∈ as, Fin32 c) (hONE : Fin32 ONE) (hONEv : val ONE = 1)
    (hbs : ∀ c ∈ bs, Fin32 c) {B rlo e1 e2 : ℝ} (hB4 : B ≤ 4) (hrlo : 0 < rlo)
    (hsafe : ∀ S ∈ Set.Icc 0 (B ^ 2),
      kSafe (val a) (as.map val) S ∧ hornerSafe S (kEs S) 1 (bs.map val))
    (hpos : ∀ S ∈ Set.Icc 0 (B ^ 2),
      0 < 1 + S * hornerR S (val a) (as.map val) ∧ 0 < hornerR S 1 (bs.map val))
    (hN : ∀ S ∈ Set.Icc 0 (B ^ 2),
      kA (val a) (as.map val) S + kB (val a) (as.map val) S / rlo ≤
        e1 * (1 + S * hornerR S (val a) (as.map val)))
    (hD : ∀ S ∈ Set.Icc 0 (B ^ 2),
      hornerE S (kEs S) 1 (bs.map val) ≤ e2 * hornerR S 1 (bs.map val))
    (r : Binary32) (hr : Fin32 r) (hlo : rlo ≤ |val r|) (hhi : |val r| ≤ B) :
    Fin32 (oddPolyF a as r) ∧ Fin32 (hornerF (r * r) ONE bs) ∧
      |val (oddPolyF a as r) - val r * (1 + val r ^ 2 * hornerR (val r ^ 2) (val a) (as.map val))|
        ≤ e1 * |val r * (1 + val r ^ 2 * hornerR (val r ^ 2) (val a) (as.map val))| ∧
      |val (hornerF (r * r) ONE bs) - hornerR (val r ^ 2) 1 (bs.map val)| ≤
        e2 * |hornerR (val r ^ 2) 1 (bs.map val)| := by
  have hS : val r ^ 2 ∈ Set.Icc 0 (B ^ 2) :=
    ⟨sq_nonneg _, by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hhi 2⟩
  obtain ⟨hks, hhs⟩ := hsafe _ hS
  obtain ⟨hP0, hQ0⟩ := hpos _ hS
  obtain ⟨hnf, hne⟩ := oddPoly_spec a as ha has r hr (hhi.trans hB4) hks
  -- `s = fl(r·r)`
  have hr4 : |val r| ≤ 4 := hhi.trans hB4
  have hsf : Fin32 (r * r) := mul_fin hr hr (by
    rw [abs_mul, two_127]
    have := mul_le_mul hr4 hr4 (abs_nonneg _) (by norm_num)
    linarith)
  have hse : |val (r * r) - val r ^ 2| ≤ kEs (val r ^ 2) := by
    have := mul_err hsf
    rw [show val r * val r = val r ^ 2 by ring, abs_of_nonneg (sq_nonneg (val r))] at this
    unfold kEs; exact this
  have hONE' : (ONE :: bs).map val = 1 :: bs.map val := by simp [hONEv]
  obtain ⟨hdf, hde⟩ := horner_spec (r * r) (val r ^ 2) (kEs (val r ^ 2)) hsf hse ONE bs hONE hbs
    (by rw [hONEv]; exact hhs)
  rw [hONEv] at hde
  refine ⟨hnf, hdf, ?_, ?_⟩
  · have e : oddPolyR (val a) (as.map val) (val r) =
        val r * (1 + val r ^ 2 * hornerR (val r ^ 2) (val a) (as.map val)) := by
      unfold oddPolyR; ring
    rw [abs_mul, abs_of_pos hP0, ← e]
    refine hne.trans ?_
    have hn := hN _ hS
    have hB0 : 0 ≤ kB (val a) (as.map val) (val r ^ 2) := by
      unfold kB
      have := hornerE_nonneg (val r ^ 2) (kEs (val r ^ 2)) (by unfold kEs; positivity) (val a)
        (as.map val)
      have : (0 : ℝ) ≤ η := by positivity
      have : (0 : ℝ) ≤ u := by positivity
      positivity
    have hkb : kB (val a) (as.map val) (val r ^ 2) ≤
        |val r| * (kB (val a) (as.map val) (val r ^ 2) / rlo) := by
      rw [mul_div_assoc', le_div_iff₀ hrlo, mul_comm (|val r|)]
      exact mul_le_mul_of_nonneg_left hlo hB0
    calc _ ≤ |val r| * kA (val a) (as.map val) (val r ^ 2) +
          |val r| * (kB (val a) (as.map val) (val r ^ 2) / rlo) := by linarith
      _ = |val r| * (kA (val a) (as.map val) (val r ^ 2) +
          kB (val a) (as.map val) (val r ^ 2) / rlo) := by ring
      _ ≤ |val r| * (e1 * (1 + val r ^ 2 * hornerR (val r ^ 2) (val a) (as.map val))) :=
          mul_le_mul_of_nonneg_left hn (abs_nonneg _)
      _ = _ := by ring
  · rw [abs_of_pos hQ0]; exact hde.trans (hD _ hS)

/-! ## The quotient -/

private theorem div_fin32 {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hb0 : val b ≠ 0)
    (hr : |val a / val b| ≤ 2 ^ (127 : ℤ)) : Fin32 (a / b) := by
  unfold Fin32 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hDiv]
  refine Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee ha hb ?_
    (hr.trans big_le_posMax)
  cases hz : (ExecFloat.Binary.toModel b).isZero
  · rfl
  · exact absurd (Model.toReal_eq_zero_of_isZero _ hz) hb0

private theorem div_val32 {a b : Binary32} (hb : Fin32 b) (h : Fin32 (a / b)) :
    val (a / b) = Model.roundAt fmt (val a / val b) := by
  have h' : (Model.div (ExecFloat.Binary.toModel a)
      (ExecFloat.Binary.toModel b)).isFinite = true := by
    unfold Fin32 ExecFloat.Binary.isFinite at h; rwa [ExecFloat.Binary.toModel_hDiv] at h
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_hDiv]
  exact Model.toReal_div_eq_roundAt _ _ fmt_ieee hb h'

/-- The quotient error, before the rounding (`Mathri.Tan`'s `quot_err` of `mathri_tanf_p3`). -/
private theorem quot_err {x1 x2 Y1 Y2 e1 e2 : ℝ} (h1 : |x1 - Y1| ≤ e1 * |Y1|)
    (h2 : |x2 - Y2| ≤ e2 * |Y2|) (he1' : e1 ≤ 1 / 2 ^ 20) (he2' : e2 ≤ 1 / 2 ^ 20)
    (hY2 : Y2 ≠ 0) :
    x2 ≠ 0 ∧ |x1 / x2 - Y1 / Y2| ≤ (e1 + e2) * |Y1 / Y2| + 1 / 2 ^ 38 * |Y1 / Y2| := by
  have hA2 : 0 < |Y2| := abs_pos.2 hY2
  have hx2 : (1 - e2) * |Y2| ≤ |x2| := by
    have := abs_sub_abs_le_abs_sub Y2 x2
    rw [abs_sub_comm] at this
    linarith only [this, h2]
  have hx20 : x2 ≠ 0 := by
    intro h; rw [h, abs_zero] at hx2
    have : 0 < (1 - e2) * |Y2| := mul_pos (by linarith only [he2']) hA2
    linarith only [this, hx2]
  refine ⟨hx20, ?_⟩
  set Z := Y1 / Y2
  set d := |x1 / x2 - Z|
  have hY1 : Y1 = Z * Y2 := by simp only [Z]; field_simp
  have hd0 : 0 ≤ d := abs_nonneg _
  have hA : 0 ≤ |Z| := abs_nonneg _
  have he20 : 0 ≤ e2 := (mul_nonneg_iff_of_pos_right hA2).1 ((abs_nonneg _).trans h2)
  have key : d * |x2| ≤ (e1 + e2) * |Z| * |Y2| := by
    have e : d * |x2| = |(x1 - Y1) - Z * (x2 - Y2)| := by
      simp only [d]; rw [← abs_mul]; congr 1; rw [hY1]; field_simp; ring
    rw [e]
    have hm : |Z * (x2 - Y2)| ≤ |Z| * (e2 * |Y2|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 hA
    have hY1' : |Y1| = |Z| * |Y2| := by rw [hY1, abs_mul]
    have := abs_sub (x1 - Y1) (Z * (x2 - Y2))
    rw [hY1'] at h1
    nlinarith only [this, hm, h1]
  have k2 : d * ((1 - e2) * |Y2|) ≤ d * |x2| := mul_le_mul_of_nonneg_left hx2 hd0
  have k3 : d * (1 - e2) ≤ (e1 + e2) * |Z| := by
    have : (d * (1 - e2)) * |Y2| ≤ ((e1 + e2) * |Z|) * |Y2| := by linarith only [k2, key]
    exact le_of_mul_le_mul_right this hA2
  have k4 : (e1 + e2) * |Z| ≤ (2 / 2 ^ 20) * |Z| :=
    mul_le_mul_of_nonneg_right (by linarith only [he1', he2']) hA
  have k5 : e2 * d ≤ (1 / 2 ^ 20) * d := mul_le_mul_of_nonneg_right he2' hd0
  have k6 : d ≤ 2 * (2 / 2 ^ 20) * |Z| := by nlinarith only [k3, k4, k5, hd0, he20]
  nlinarith only [k3, k5, k6]

set_option maxRecDepth 8000 in
/-- **The binary32 quotient** of `a ≈ Y1` and `b ≈ Y2`, where `Y1/Y2` is within `ε0` of `Z`, is
within `2^3` ulp of `Z`. -/
theorem quot_close {a b : Binary32} {Y1 Y2 Z e1 e2 ε0 : ℝ} (ha : Fin32 a) (hb : Fin32 b)
    (h1 : |val a - Y1| ≤ e1 * |Y1|) (h2 : |val b - Y2| ≤ e2 * |Y2|) (he10 : 0 ≤ e1)
    (he20 : 0 ≤ e2) (he1 : e1 ≤ 1 / 2 ^ 20) (he2 : e2 ≤ 1 / 2 ^ 20) (hY2 : Y2 ≠ 0)
    (hA : |Y1 / Y2 - Z| ≤ ε0 * |Z|) (hZlo : 1 / 2 ^ 32 ≤ |Z|) (hZhi : |Z| ≤ 2 ^ 32)
    (hE : u * (1 + ((e1 + e2 + 1 / 2 ^ 38) * (1 + ε0) + ε0)) +
      ((e1 + e2 + 1 / 2 ^ 38) * (1 + ε0) + ε0) + 1 / 2 ^ 60 ≤ 1 / 2 ^ 21) :
    Fin32 (a / b) ∧ |val (a / b) - Z| ≤ 2 ^ (3 : ℤ) * ulp Z := by
  obtain ⟨hb0, hq⟩ := quot_err h1 h2 he1 he2 hY2
  set Y := Y1 / Y2
  set z := val a / val b
  set E := (e1 + e2 + 1 / 2 ^ 38) * (1 + ε0) + ε0 with hEdef
  have hZ0 := abs_nonneg Z
  have hY : |Y| ≤ (1 + ε0) * |Z| := by
    have := abs_sub_abs_le_abs_sub Y Z; linarith
  have hε00 : 0 ≤ ε0 := (mul_nonneg_iff_of_pos_right (lt_of_lt_of_le (by norm_num) hZlo)).1
    ((abs_nonneg _).trans hA)
  have hzZ : |z - Z| ≤ E * |Z| := by
    have h3 : |z - Y| ≤ (e1 + e2 + 1 / 2 ^ 38) * |Y| := by linarith
    have h4 : (e1 + e2 + 1 / 2 ^ 38) * |Y| ≤ (e1 + e2 + 1 / 2 ^ 38) * ((1 + ε0) * |Z|) :=
      mul_le_mul_of_nonneg_left hY (by positivity)
    have := abs_sub_le z Y Z
    rw [hEdef]; linarith
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  have hE1 : E ≤ 1 := by
    have : u * (1 + E) ≥ 0 := by unfold u; positivity
    have : (1 : ℝ) / 2 ^ 21 ≤ 1 := by norm_num
    linarith
  have hz : |z| ≤ (1 + E) * |Z| := by
    have := abs_sub_abs_le_abs_sub z Z; linarith
  have hf : Fin32 (a / b) := div_fin32 ha hb hb0 (by
    rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 by norm_num]
    have : (1 + E) * |Z| ≤ 2 * 2 ^ 32 :=
      mul_le_mul (by linarith) hZhi hZ0 (by norm_num)
    linarith)
  refine ⟨hf, ?_⟩
  have hr := round_err z
  rw [← div_val32 hb hf] at hr
  have hU := ulp_ge Z
  have hu : (0 : ℝ) ≤ u := by unfold u; positivity
  have hη : η ≤ 1 / 2 ^ 60 * |Z| := by
    unfold η
    calc (2 : ℝ) ^ (-150 : ℤ) ≤ 1 / 2 ^ 60 * (1 / 2 ^ 32) := by norm_num
      _ ≤ 1 / 2 ^ 60 * |Z| := by gcongr
  have h24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  rw [h24] at hU
  rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  have huz : u * |z| ≤ u * ((1 + E) * |Z|) := mul_le_mul_of_nonneg_left hz hu
  have := abs_sub_le (val (a / b)) z Z
  have hfin : (u * (1 + E) + E + 1 / 2 ^ 60) * |Z| ≤ 1 / 2 ^ 21 * |Z| :=
    mul_le_mul_of_nonneg_right hE hZ0
  linarith

end Mathri.Tan
