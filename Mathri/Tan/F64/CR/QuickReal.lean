/-
The first stage of the correctly rounded binary64 `tan`, on real numbers: the bounds of a cell
(`tq_cell`), and the cheap approximations of `sin X` and `cos X` from which its first quotient comes
(`tq_apx`): one row of the table on `ρ + A3·ρ³` and `1 - ρ²/2 + C4·ρ⁴`, good to about `2^-34`.
-/
module

public import Mathri.F64.Err
import Mathri.Sin.F64.CR.QuickKernel
public import Mathri.Sin.F64.CR.QuickReal
import Mathri.Sin.F32.CR.Poly

@[expose] public section

namespace Mathri.Tan

open Mathri.F64 Mathri.Sin

/-! ## `|sin X|·|cos X|` against the reduced argument -/

/-- The facts of a cell: `r` below `1.02·m`, and the two rows weighted by the other side. -/
theorem tq_cell (k : ℤ) {X r s c S C : ℝ} (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hs : s = Real.sin X) (hc : c = Real.cos X)
    (hsX : s = Real.sin (k * Real.pi / 128 + r)) (hcX : c = Real.cos (k * Real.pi / 128 + r))
    (hS : S = Real.sin (k * Real.pi / 128)) (hC : C = Real.cos (k * Real.pi / 128)) :
    99 / 100 * |r| ≤ |s| * |c| ∧ |S| * |c| + |C| * |s| ≤ 303 / 100 * (|s| * |c|) ∧
      |s| + |c| ≤ 1 + |s| * |c| ∧ |s| * |c| ≤ 1 / 2 ∧ 1 ≤ |s| + |c| := by
  have hs0 := abs_nonneg s
  have hc0 := abs_nonneg c
  have hr0 := abs_nonneg r
  have hsc : |s| * |s| + |c| * |c| = 1 := by
    rw [abs_mul_abs_self, abs_mul_abs_self, hs, hc]
    have := Real.sin_sq_add_cos_sq X; linarith only [this]
  have h1 : 99 / 100 * |r| ≤ |s| * |c| := by
    have h := qk_sin_ge_of (N := 64) (by norm_num) k (r := 2 * r) (by
      rw [abs_mul, abs_two]; push_cast; linarith only [hr])
    have e : (k : ℝ) * Real.pi / ((64 : ℤ) : ℝ) + 2 * r = 2 * (k * Real.pi / 128 + r) := by
      push_cast; ring
    rw [e, Real.sin_two_mul, ← hsX, ← hcX, abs_mul, abs_mul, abs_mul, abs_two] at h
    linarith only [h]
  have h3 : |s| + |c| ≤ 1 + |s| * |c| := by
    refine (pow_le_pow_iff_left₀ (add_nonneg hs0 hc0) (by positivity) two_ne_zero).1 ?_
    nlinarith only [hsc, mul_nonneg hs0 hc0]
  have h4 : |s| * |c| ≤ 1 / 2 := by nlinarith only [hsc, sq_nonneg (|s| - |c|)]
  have h5 : 1 ≤ |s| + |c| := by nlinarith only [hsc, mul_nonneg hs0 hc0, hs0, hc0]
  have hS1 : |S| ≤ |s| + |r| := by
    have a := Real.abs_sin_sub_sin_le (k * Real.pi / 128) (k * Real.pi / 128 + r)
    rw [← hS, ← hsX, show k * Real.pi / 128 - (k * Real.pi / 128 + r) = -r by ring, abs_neg] at a
    have b := abs_sub_abs_le_abs_sub S s
    linarith only [a, b]
  have hC1 : |C| ≤ |c| + |r| := by
    have a := Real.abs_cos_sub_cos_le (k * Real.pi / 128) (k * Real.pi / 128 + r)
    rw [← hC, ← hcX, show k * Real.pi / 128 - (k * Real.pi / 128 + r) = -r by ring, abs_neg] at a
    have b := abs_sub_abs_le_abs_sub C c
    linarith only [a, b]
  have hr1 : |r| ≤ 123 / 10000 := by have := Real.pi_lt_d4; linarith only [hr, this]
  refine ⟨h1, ?_, h3, h4, h5⟩
  have p1 := mul_le_mul_of_nonneg_right hS1 hc0
  have p2 := mul_le_mul_of_nonneg_right hC1 hs0
  have p3 := mul_le_mul_of_nonneg_left h3 hr0
  have p4 := mul_le_mul_of_nonneg_right hr1 (mul_nonneg hs0 hc0)
  linarith only [p1, p2, p3, p4, h1, mul_nonneg hs0 hc0]

/-! ## The approximations -/

def tqA3 : ℚ := -6004762064641099 / 2 ^ 55

private theorem tq_cubic {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 1 / 6561) :
    |X * (-1 / 6 - (tqA3 : ℝ)) + X * X / 120| ≤ 36 / 10 ^ 12 := by
  unfold tqA3
  push_cast
  rw [abs_le]
  constructor
  · nlinarith only [sq_nonneg (X - 414 / 1000 / 6561)]
  · nlinarith only [mul_nonneg h0 (sub_nonneg.2 h1), h0, h1]

/-- `ρ + A3·ρ³` is `sin ρ` to `4·10^-11`, relatively. -/
theorem tq_sin {ρ X : ℝ} (hX : X = ρ * ρ) (h1 : X ≤ 1 / 6561) :
    |Real.sin ρ - (ρ * X * tqA3 + ρ)| ≤ 4 / 10 ^ 11 * |ρ| := by
  have h0 : 0 ≤ X := hX ▸ mul_self_nonneg ρ
  have hρ0 := abs_nonneg ρ
  have hT := sin_taylor7 ρ
  have hXX : X * X ≤ 1 / 6561 * (1 / 6561) := mul_le_mul h1 h1 h0 (by norm_num)
  have hX3 : X * X * X ≤ 1 / 6561 * (1 / 6561) * (1 / 6561) := mul_le_mul hXX h1 h0 (by norm_num)
  have hX4 : X * X * X * X ≤ 1 / 6561 * (1 / 6561) * (1 / 6561) * (1 / 6561) :=
    mul_le_mul hX3 h1 h0 (by norm_num)
  have h9 : |ρ| ^ 9 = |ρ| * (X * X * X * X) := by
    rw [hX, show |ρ| ^ 9 = |ρ| * (|ρ| * |ρ|) ^ 4 by ring, abs_mul_abs_self]; ring
  rw [h9] at hT
  have a := pm (le_refl |ρ|) (tq_cubic h0 h1)
  have b : |ρ * (X * X * X / 5040)| ≤ |ρ| * (1 / 10 ^ 12) := by
    refine pm le_rfl ?_
    rw [abs_of_nonneg (by positivity)]
    linarith only [hX3]
  have c := mul_le_mul_of_nonneg_left hX4 hρ0
  have e : Real.sin ρ - (ρ * X * tqA3 + ρ) =
      (Real.sin ρ - (ρ - ρ ^ 3 / 6 + ρ ^ 5 / 120 - ρ ^ 7 / 5040)) +
        ρ * (X * (-1 / 6 - (tqA3 : ℝ)) + X * X / 120) - ρ * (X * X * X / 5040) := by
    rw [hX]; ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [hT, a, b, c, hρ0]

/-- **An approximation of a row**: `C·v1 + (S·z·q1 + S)` against `Sr·cos ρ + Cr·sin ρ`. -/
theorem tq_apx {ρ X r z r3 q1 v1 g b A S C Sr Cr : ℝ} (hX : X = ρ * ρ) (h1 : X ≤ 1 / 6561)
    (hr : |r - ρ| ≤ 3 / 2 * (1 / 9007199254740992) * |ρ| + 1 / 2 ^ 190)
    (ez : |z - r * r| ≤ 1 / 9007199254740992 * |r * r| + 1 / 2 ^ 200)
    (e3 : |r3 - r * z| ≤ 1 / 9007199254740992 * |r * z| + 1 / 2 ^ 200)
    (eq1 : |q1 - (z * qkC4 + -1 / 2)| ≤ 1 / 9007199254740992 * |z * qkC4 + -1 / 2| + 1 / 2 ^ 200)
    (ev : |v1 - (r3 * tqA3 + r)| ≤ 1 / 9007199254740992 * |r3 * tqA3 + r| + 1 / 2 ^ 200)
    (eg : |g - S * z| ≤ 1 / 9007199254740992 * |S * z| + 1 / 2 ^ 200)
    (eb : |b - (g * q1 + S)| ≤ 1 / 9007199254740992 * |g * q1 + S| + 1 / 2 ^ 200)
    (eA : |A - (C * v1 + b)| ≤ 1 / 9007199254740992 * |C * v1 + b| + 1 / 2 ^ 200)
    (hC : |C| ≤ 1) (hSr : |S - Sr| ≤ 1 / 2 ^ 51 * |Sr|) (hCr : |C - Cr| ≤ 1 / 2 ^ 51) :
    |A - (Sr * Real.cos ρ + Cr * Real.sin ρ)| ≤ 5 / 10 ^ 11 * |ρ| + 1 / 2 ^ 44 * |Sr| + 1 / 2 ^ 180 := by
  have h0 : 0 ≤ X := hX ▸ mul_self_nonneg ρ
  have hρ0 := abs_nonneg ρ
  have hS0 := abs_nonneg S
  have hSr0 := abs_nonneg Sr
  have hXa : |X| ≤ X := (abs_of_nonneg h0).le
  obtain ⟨hz, hzb, hrb⟩ := qk_z hX h1 hr ez
  have hzb' : |z| ≤ 1 / 6560 := by linarith only [hzb, h1]
  have hzX : |z - X| ≤ 1 / 2 ^ 62 := by linarith only [hz, h1]
  have a3 : |(tqA3 : ℝ)| ≤ 1 / 5 := by unfold tqA3; push_cast; norm_num [abs_le]
  have c4 : |(qkC4 : ℝ)| ≤ 1 / 23 := by unfold qkC4; push_cast; norm_num [abs_le]
  have d4 : |(1 / 24 - (qkC4 : ℝ))| ≤ 1 / 2 ^ 38 := by unfold qkC4; push_cast; norm_num [abs_le]
  have hsin := tq_sin hX h1
  have hcos := cos_taylor6 ρ
  have hSb : |S| ≤ (1 + 1 / 2 ^ 51) * |Sr| := by have := abs_le_of_sub hSr; linarith only [this]
  generalize (tqA3 : ℝ) = A3 at *
  generalize (qkC4 : ℝ) = C4 at *
  -- the sine part
  have hrz : |r * z - ρ * X| ≤ 1 / 2 ^ 61 * |ρ| + 1 / 2 ^ 187 := by
    have k := err_mul hr hzX (le_refl |ρ|) hzb'
    linarith only [k, hρ0]
  have hrzb : |r * z| ≤ 1 / 6000 * |ρ| + 1 / 2 ^ 186 := by
    have k := pm hrb hzb'; linarith only [k, hρ0]
  have hr3 : |r3 - ρ * X| ≤ 1 / 2 ^ 60 * |ρ| + 1 / 2 ^ 186 := by
    rw [show r3 - ρ * X = (r3 - r * z) + (r * z - ρ * X) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [e3, hrzb, hrz, hρ0]
  have hr3b : |r3| ≤ 1 / 5900 * |ρ| + 1 / 2 ^ 185 := by
    have := abs_le_of_sub e3; linarith only [this, hrzb, hρ0]
  have m1 : |r3 * A3 + r| ≤ 2 * |ρ| + 1 / 2 ^ 184 := by
    have k := pm hr3b a3
    refine (abs_add_le _ _).trans ?_; linarith only [k, hrb, hρ0]
  have hv : |v1 - Real.sin ρ| ≤ 41 / 10 ^ 12 * |ρ| + 1 / 2 ^ 184 := by
    have k := pm hr3 a3
    rw [show v1 - Real.sin ρ = (v1 - (r3 * A3 + r)) + (r3 - ρ * X) * A3 + (r - ρ) -
      (Real.sin ρ - (ρ * X * A3 + ρ)) by ring]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_three _ _ _) le_rfl).trans ?_)
    linarith only [ev, m1, k, hr, hsin, hρ0]
  have hsρ : |Real.sin ρ| ≤ |ρ| := Real.abs_sin_le_abs
  have hvb : |v1| ≤ 2 * |ρ| + 1 / 2 ^ 184 := by
    have := abs_le_of_sub hv; linarith only [this, hsρ, hρ0]
  -- the cosine part
  have k1 := pm hzb' c4
  have m2 : |z * C4 + -1 / 2| ≤ 1 := by
    refine (abs_add_le _ _).trans ?_
    rw [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith only [k1]
  have bq : |q1| ≤ 2 := by have := abs_le_of_sub eq1; linarith only [this, m2]
  have dq : |q1 - (X * C4 + -1 / 2)| ≤ 1 / 2 ^ 52 := by
    have k := pm hzX c4
    rw [show q1 - (X * C4 + -1 / 2) = (q1 - (z * C4 + -1 / 2)) + (z - X) * C4 by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [eq1, m2, k]
  have dzq : |z * q1 - X * (X * C4 + -1 / 2)| ≤ 1 / 2 ^ 60 := by
    have := err_mul hzX dq (hXa.trans h1) bq; linarith only [this]
  have hXX : X * X ≤ 1 / 6561 * (1 / 6561) := mul_le_mul h1 h1 h0 (by norm_num)
  have hX3 : X * X * X ≤ 1 / 6561 * (1 / 6561) * (1 / 6561) := mul_le_mul hXX h1 h0 (by norm_num)
  have hX4 : X * X * X * X ≤ 1 / 6561 * (1 / 6561) * (1 / 6561) * (1 / 6561) :=
    mul_le_mul hX3 h1 h0 (by norm_num)
  have hc : |z * q1 + 1 - Real.cos ρ| ≤ 1 / 2 ^ 46 := by
    have h8 : |ρ| ^ 8 = X * X * X * X := by
      rw [hX, show |ρ| ^ 8 = (|ρ| * |ρ|) ^ 4 by ring, abs_mul_abs_self]; ring
    rw [h8] at hcos
    have k2 : |X * X * (1 / 24 - C4)| ≤ 1 / 6561 * (1 / 6561) * (1 / 2 ^ 38) :=
      pm (by rw [abs_of_nonneg (mul_nonneg h0 h0)]; exact hXX) d4
    have k3 : |X * X * X / 720| ≤ 1 / 2 ^ 47 := by
      rw [abs_of_nonneg (by positivity)]; linarith only [hX3]
    rw [show z * q1 + 1 - Real.cos ρ = (z * q1 - X * (X * C4 + -1 / 2)) -
      (Real.cos ρ - (1 - ρ ^ 2 / 2 + ρ ^ 4 / 24 - ρ ^ 6 / 720)) - X * X * (1 / 24 - C4) +
        X * X * X / 720 by rw [hX]; ring]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
      (add_le_add (abs_sub _ _) le_rfl)) le_rfl).trans ?_)
    linarith only [dzq, hcos, k2, k3, hX4]
  -- `S·z·q1 + S`
  have k4 : |S * z| ≤ 1 / 6560 * |S| := by
    have := pm (le_refl |S|) hzb'; linarith only [this]
  have hg : |g| ≤ 1 / 6000 * |S| + 1 / 2 ^ 199 := by
    have := abs_le_of_sub eg; linarith only [this, k4, hS0]
  have k5 := pm hg bq
  have m3 : |g * q1 + S| ≤ 2 * |S| + 1 / 2 ^ 198 :=
    (abs_add_le _ _).trans (by linarith only [k5, hS0])
  have hb : |b - S * Real.cos ρ| ≤ 1 / 2 ^ 45 * |S| + 1 / 2 ^ 190 := by
    have k6 := pm (le_refl |S|) hc
    have k7 := pm eg bq
    have k8 : |(g - S * z) * q1| ≤ 1 / 2 ^ 60 * |S| + 1 / 2 ^ 198 := by
      refine k7.trans ?_; linarith only [k4, hS0]
    rw [show b - S * Real.cos ρ = (b - (g * q1 + S)) + (g - S * z) * q1 +
      S * (z * q1 + 1 - Real.cos ρ) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [eb, m3, k6, k8, hS0]
  have hbb : |b| ≤ 3 * |S| + 1 / 2 ^ 189 := by
    have := abs_le_of_sub eb; linarith only [this, m3, hS0]
  -- the sum
  have hCv : |C * v1| ≤ |v1| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hC
  have m4 : |C * v1 + b| ≤ 2 * |ρ| + 3 * |S| + 1 / 2 ^ 183 :=
    (abs_add_le _ _).trans (by linarith only [hCv, hvb, hbb])
  have t1 : |C * (v1 - Real.sin ρ)| ≤ 41 / 10 ^ 12 * |ρ| + 1 / 2 ^ 184 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hC).trans hv
  have t2 := pm hCr hsρ
  have t3 : |(S - Sr) * Real.cos ρ| ≤ 1 / 2 ^ 51 * |Sr| := by
    have := pm hSr (Real.abs_cos_le_one ρ); linarith only [this]
  rw [show A - (Sr * Real.cos ρ + Cr * Real.sin ρ) = (A - (C * v1 + b)) + C * (v1 - Real.sin ρ) +
    (C - Cr) * Real.sin ρ + (b - S * Real.cos ρ) + (S - Sr) * Real.cos ρ by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add4 _ _ _ _) le_rfl).trans ?_)
  linarith only [eA, m4, t1, t2, hb, t3, hSb, hρ0, hSr0]

end Mathri.Tan
