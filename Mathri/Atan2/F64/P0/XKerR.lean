/-
The table branch of the binary64 `atan2_p0` core with FMA (`Mathri.Atan2.a2KX`) on real numbers.
With `Q = A/B` (`B ∈ [1/2, 1]`, `A ≤ B`), `q0 = RN(Q) ≥ 129/32768`, the table point `t` within
`2^-7·q0` of `q0`, and `H = (Q - t)/(1 + Q·t)` (so `arctan Q = arctan t + arctan H`):

* `t` is within `(2^-7 + 2^-50)·Q` of `Q`, so `|H| ≤ 0.52·2^-7` and `|H| ≤ (33/32)·2^-7·arctan Q`
  (`a2X_Hb`);
* `n = RN(A - B·t)` and `d = RN(A·t + B)` (two FMAs) have `(A - B·t)/(A·t + B) = H`, and
  `z = RN(n/d)` is within `6u·|H|` of `H` (`a2X_red`);
* with `y` within `1.5u·|z|` of `arctan z` (`Mathri.Atan.a64_poly7`) and `L = RN(Tl + y)`, `Th + L`
  is within `2^-56·arctan Q` of `arctan Q` (`a2XB_real`).
-/
module

public import Mathri.F64.Err
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The table point against `Q`, and `Q`'s range. -/
theorem a2X_Qt {A B q0 t : ℝ} (hB1 : 1 / 2 ≤ B) (hA0 : 0 ≤ A) (hAB : A ≤ B)
    (hq : 129 / 32768 ≤ q0) (eq : |q0 - A / B| ≤ u * |A / B| + η) (hqt : |q0 - t| ≤ q0 / 2 ^ 7) :
    |A / B - t| ≤ A / B / 2 ^ 7 + A / B / 2 ^ 50 ∧ 1 / 256 ≤ A / B ∧ A / B ≤ 1 := by
  have hB0 : 0 < B := by linarith only [hB1]
  have hQ0 : 0 ≤ A / B := div_nonneg hA0 hB0.le
  have hQ1 : A / B ≤ 1 := (div_le_one hB0).2 hAB
  replace eq := weaken_η eq
  rw [abs_of_nonneg hQ0] at eq
  obtain ⟨e1, e2⟩ := abs_le.1 eq
  obtain ⟨t1, t2⟩ := abs_le.1 hqt
  have hQ : 1 / 256 ≤ A / B := by linarith only [e1, e2, hq]
  refine ⟨?_, hQ, hQ1⟩
  rw [abs_le]; constructor <;> linarith only [e1, e2, t1, t2, hQ]

/-- `Q ≤ 51/100·(1 + (99/100)·Q²)` for every `Q`. -/
private theorem a2X_peak (Q : ℝ) : Q ≤ 51 / 100 * (1 + 99 / 100 * Q ^ 2) := by
  nlinarith only [sq_nonneg (Q - 1)]

/-- **The reduced argument** `H = (Q - t)/(1 + Q·t)`: small, and small against `arctan Q`. -/
theorem a2X_Hb {Q t : ℝ} (hQ0 : 0 < Q) (hQt : |Q - t| ≤ Q / 2 ^ 7 + Q / 2 ^ 50) :
    |(Q - t) / (1 + Q * t)| ≤ 33 / 32 / 2 ^ 7 * Real.arctan Q ∧
      |(Q - t) / (1 + Q * t)| ≤ 52 / 100 / 2 ^ 7 ∧ 0 < t := by
  obtain ⟨ht1, ht2⟩ := abs_le.1 hQt
  have htq : 99 / 100 * Q ≤ t := by linarith only [ht2, hQ0]
  have hqt : 99 / 100 * Q ^ 2 ≤ Q * t := by
    have := mul_le_mul_of_nonneg_left htq hQ0.le; linarith only [this]
  have hD : 0 < 1 + Q * t := by nlinarith only [hqt, hQ0]
  refine ⟨?_, ?_, by linarith only [htq, hQ0]⟩
  · rw [abs_div, abs_of_pos hD]
    have hA := Mathri.Real.div_one_add_sq_le_arctan hQ0.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hA (by norm_num))
    rw [div_le_iff₀ hD, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hQt (by positivity : (0 : ℝ) ≤ 1 + Q ^ 2)
    have h2 : (Q / 2 ^ 7 + Q / 2 ^ 50) * (1 + Q ^ 2) ≤ 33 / 32 / 2 ^ 7 * Q * (1 + Q * t) := by
      have := mul_le_mul_of_nonneg_left hqt hQ0.le
      linarith only [this, hQ0, pow_nonneg hQ0.le 3]
    linarith only [h1, h2]
  · rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have := a2X_peak Q
    have : Q / 2 ^ 7 + Q / 2 ^ 50 ≤ 52 / 100 / 2 ^ 7 * (1 + Q * t) := by
      nlinarith only [this, hqt, hQ0]
    linarith only [hQt, this]

/-- **The reduction** `z = RN(RN(A - B·t)/RN(A·t + B))` against `H`. -/
theorem a2X_red {A B t n d z : ℝ} (hB1 : 1 / 2 ≤ B) (hA0 : 0 ≤ A) (ht0 : 0 ≤ t)
    (hH1 : |(A / B - t) / (1 + A / B * t)| ≤ 52 / 100 / 2 ^ 7)
    (en : |n - (-B * t + A)| ≤ u * |-B * t + A| + η)
    (ed : |d - (A * t + B)| ≤ u * |A * t + B| + η) (hd : 1 / 2 ≤ d)
    (ez : |z - n / d| ≤ u * |n / d| + η) :
    |z - (A / B - t) / (1 + A / B * t)| ≤
        6 / 2 ^ 53 * |(A / B - t) / (1 + A / B * t)| + 1 / 2 ^ 197 ∧ |z| ≤ 1 / 127 := by
  replace en := weaken_η en
  replace ed := weaken_η ed
  replace ez := weaken_η ez
  have hB0 : 0 < B := by linarith only [hB1]
  set D := A * t + B with hDd
  set N := -B * t + A with hNd
  set H := (A / B - t) / (1 + A / B * t) with hHd
  have hD1 : 1 / 2 ≤ D := by have := mul_nonneg hA0 ht0; linarith only [this, hB1]
  have hD0 : 0 < D := by linarith only [hD1]
  have hd0 : 0 < d := by linarith only [hd]
  have eNH : N = H * D := by
    rw [hHd, hNd, hDd]
    have : 1 + A / B * t = (A * t + B) / B := by field_simp; ring
    rw [this]; field_simp; ring
  rw [abs_of_pos hD0] at ed
  obtain ⟨hdl, hdr⟩ := abs_le.1 ed
  have hHa := abs_nonneg H
  have hNa : |N| = |H| * D := by rw [eNH, abs_mul, abs_of_pos hD0]
  -- `n/d` against `H`
  have e : n / d - H = ((n - N) - H * (d - D)) / d := by rw [eNH]; field_simp; ring
  have hnd : |n / d - H| ≤ 3 / 2 ^ 53 * |H| + 4 / 2 ^ 200 := by
    rw [e, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h1 : |H| * |d - D| ≤ |H| * (1 / 9007199254740992 * D + 1 / 2 ^ 200) :=
      mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith only [hdl, hdr]) hHa
    have h2 : |H| * D * (1 - 1 / 2 ^ 51) ≤ |H| * d := by
      have : D * (1 - 1 / 2 ^ 51) ≤ d := by linarith only [hdl, hD1]
      have := mul_le_mul_of_nonneg_left this hHa; linarith only [this]
    rw [hNa] at en
    have h3 : |H| ≤ 1 := by linarith only [hH1]
    have hHD := mul_nonneg hHa hD0.le
    linarith only [en, h1, h2, h3, hHa, hd, hD1, hHD]
  have hnda := abs_le_of_sub hnd
  have hzH : |z - H| ≤ 6 / 2 ^ 53 * |H| + 1 / 2 ^ 197 := by
    rw [show z - H = (z - n / d) + (n / d - H) by ring]
    refine (abs_add_le _ _).trans ?_
    have hu2 : 1 / 9007199254740992 * (3 / 2 ^ 53 * |H|) ≤ 1 / 2 ^ 53 * |H| := by
      nlinarith only [hHa]
    linarith only [ez, hnd, hnda, hHa, hu2]
  refine ⟨hzH, ?_⟩
  have := abs_le_of_sub hzH
  linarith only [this, hH1]

/-- **The error of the table branch**, on real numbers. -/
theorem a2XB_real {Q t Th Tl h y L : ℝ} (hQ0 : 1 / 256 ≤ Q) (hQ1 : Q ≤ 1) (ht0 : 0 < t)
    (hTab : |Th + Tl - Real.arctan t| ≤ Real.arctan t / 2 ^ 100) (hTl : |Tl| ≤ Th / 2 ^ 52)
    (hh : |h - (Q - t) / (1 + Q * t)| ≤ 6 / 2 ^ 53 * |(Q - t) / (1 + Q * t)| + 1 / 2 ^ 197)
    (hHA : |(Q - t) / (1 + Q * t)| ≤ 33 / 32 / 2 ^ 7 * Real.arctan Q)
    (hH1 : |(Q - t) / (1 + Q * t)| ≤ 52 / 100 / 2 ^ 7)
    (hy : |y - Real.arctan h| ≤ 3 / 2 * (1 / 2 ^ 53) * |h| + 1 / 2 ^ 198)
    (eL : |L - (Tl + y)| ≤ u * |Tl + y| + η) :
    |Th + L - Real.arctan Q| ≤ Real.arctan Q / 2 ^ 56 ∧ |L| ≤ 1 / 2 ^ 6 ∧ Th ≤ 4 / 5 ∧
      0 ≤ Real.arctan Q ∧ Real.arctan Q ≤ 4 / 5 := by
  replace eL := weaken_η eL
  have hq0 : 0 < Q := by linarith only [hQ0]
  have hsub := Mathri.Real.arctan_sub_eq (q := Q) (t := t) (by nlinarith only [hq0, ht0])
  set H := (Q - t) / (1 + Q * t) with hHd
  set A := Real.arctan Q with hAd
  set θ := Real.arctan t with hθd
  have hθ0 : 0 ≤ θ := Real.arctan_nonneg.2 ht0.le
  have hA1 : A ≤ 3 / 4 + 1 / 25 := by
    have h1 : A ≤ Real.arctan 1 := Real.arctan_strictMono.monotone hQ1
    rw [Real.arctan_one] at h1
    have := Real.pi_lt_d2
    linarith only [h1, this]
  have hHa := abs_nonneg H
  have hθA : θ = A - Real.arctan H := by rw [← hsub]; ring
  have hθ1 : θ ≤ 4 / 5 - 1 / 200 := by
    have := Mathri.Real.abs_arctan_le H
    have := neg_abs_le (Real.arctan H)
    linarith
  obtain ⟨hT1, hT2⟩ := abs_le.1 hTab
  obtain ⟨hTl1, hTl2⟩ := abs_le.1 hTl
  have hTh : Th ≤ 4 / 5 := by linarith only [hT2, hTl1, hθ0, hθ1]
  have hTla : |Tl| ≤ 1 / 2 ^ 52 := by linarith only [hTl, hTh]
  -- `A ≥ 2^-9`
  have hA : 1 / 2 ^ 9 ≤ A := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hq0.le)
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hQ0, hQ1]
  -- `h`, `y`
  have hha : |h| ≤ |H| * (1 + 6 / 2 ^ 53) + 1 / 2 ^ 197 := by
    have := abs_le_of_sub hh; linarith only [this]
  have hh1 : |h| ≤ 1 / 127 := by linarith only [hha, hH1]
  have hya : |y| ≤ |h| * (1 + 2 / 2 ^ 53) + 1 / 2 ^ 198 := by
    have h1 := abs_le_of_sub hy
    have h2 := Mathri.Real.abs_arctan_le h
    linarith only [h1, h2, abs_nonneg h]
  -- `arctan h` against `arctan H`
  have hp : |h * H| ≤ 1 / 127 * (1 / 127) := pm hh1 (hH1.trans (by norm_num))
  have hp' := neg_abs_le (h * H)
  have hat : |Real.arctan h - Real.arctan H| ≤ |h - H| * (16129 / 16128) := by
    refine (Mathri.Real.abs_arctan_sub_le (by linarith only [hp, hp'])).trans ?_
    rw [div_le_iff₀ (by linarith only [hp, hp'])]
    have hdd := mul_le_mul_of_nonneg_left
      (show (16128 / 16129 : ℝ) ≤ 1 + h * H by linarith only [hp, hp']) (abs_nonneg (h - H))
    linarith only [hdd]
  have hTyl : |Tl + y| ≤ |Tl| + |y| := abs_add_le _ _
  refine ⟨?_, ?_, hTh, by linarith only [hA], by linarith only [hA1]⟩
  · have e : Th + L - A = (L - (Tl + y)) + (Th + Tl - θ) + (y - Real.arctan h) +
        (Real.arctan h - Real.arctan H) := by rw [hθA]; ring
    rw [e]
    refine (abs_add4 _ _ _ _).trans ?_
    linarith only [eL, hTyl, hTla, hya, hTab, hθ1, hy, hat, hh, hha, hHA, hA, hHa]
  · have := abs_le_of_sub eL
    linarith only [this, hTyl, hTla, hya, hha, hH1]

end Mathri.Atan2
