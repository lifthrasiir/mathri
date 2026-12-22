/-
What the polynomial of the binary64 `asin` and `acos` pN programs satisfies (`AsinPolyOK`), the
programs' common bound `D` (`pnAsinD`), and the two uses of the polynomial on real numbers:

* `pn_asin_poly`: `z + z·W·P(W)` within `(ε + L·2^-54)·z` of `arcsin z`, `0 ≤ z ≤ 1/2`, when `W`
  is `z²` rounded once;
* `pn_asin_sqrt`: `2zh + 2zh·W·P(W)` within `2√W·(ε + (1 + MP/4)·2^-53) + 2^-190` of
  `2·arcsin √W`, `0 ≤ W ≤ 1/4`, when `zh` is `√W` rounded once.

`ε` bounds the approximation (`|arcsin z - (z + z³·P(z²))| ≤ ε·z` on `[0, 1/2]`), `L` the
Lipschitz constant of `v·P(v)`, `EP` the evaluation error and `MP` a bound of `|P|`, on `[0, 1/4]`.
-/
module

public import Mathri.Atan.F64.PnTail
public import Mathri.F64.Word
import Mathri.Atan.F64.P0.SqCore

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What the polynomial `P` (on real numbers) and its evaluation `pe` satisfy: `EP` is the error
bound that the tail needs (`pnK`), the evaluation itself is within `pnEP0 nf EP MP`. -/
def AsinPolyOK (pe : Binary64 → Binary64) (P : ℝ → ℝ) (ε L EP MP : ℝ) (nf : Bool := false) :
    Prop :=
  (∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 → |Real.arcsin z - (z + z ^ 3 * P (z ^ 2))| ≤ ε * z) ∧
  (∀ x y : ℝ, 0 ≤ x → x ≤ 1 / 4 → 0 ≤ y → y ≤ 1 / 4 → |x * P x - y * P y| ≤ L * |x - y|) ∧
  (∀ w : Binary64, Fin64 w → 0 ≤ val w → val w ≤ 1 / 4 →
    Fin64 (pe w) ∧ |val (pe w) - P (val w)| ≤ pnEP0 nf EP MP) ∧
  (∀ v : ℝ, 0 ≤ v → v ≤ 1 / 4 → |P v| ≤ MP) ∧ 0 ≤ ε ∧ 0 ≤ L ∧ L ≤ 1 ∧ EP ≤ 1 ∧ MP ≤ 2

/-- The common bound of the `asin` and `acos` programs before the last rounding: relative to
`arcsin a` or `2·arcsin √w`, or absolute when the result is at least `1/2`. -/
noncomputable def pnAsinD (ε L EP MP : ℝ) : ℝ :=
  ε + L / 2 ^ 54 + pnK EP MP * (1 + 1 / 2 ^ 50) / 4 + (1 + MP / 4) / 2 ^ 53 + 1 / 2 ^ 89

theorem AsinPolyOK.nonneg {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ}
    (ok : AsinPolyOK pe P ε L EP MP nf) : 0 ≤ ε ∧ 0 ≤ L ∧ 0 ≤ EP ∧ 0 ≤ MP ∧ 0 ≤ pnK EP MP := by
  obtain ⟨-, -, hpe, hP, hε, hL0, -, -, -⟩ := id ok
  have hw := hpe (d64 wZero64) sp64_zero64.1 (le_of_eq sp64_zero64.2.symm)
    (by rw [sp64_zero64.2]; norm_num)
  have hMP0 : 0 ≤ MP := (abs_nonneg _).trans (hP 0 le_rfl (by norm_num))
  have hEP0 : 0 ≤ EP := pnEP_nonneg nf hMP0 ((abs_nonneg _).trans hw.2)
  exact ⟨hε, hL0, hEP0, hMP0, by unfold pnK; positivity⟩

/-- **Below `1/2`, on real numbers**: `z + z·W·P(W)` within `(ε + L·2^-54)·z` of `arcsin z`. -/
theorem pn_asin_poly {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ}
    (ok : AsinPolyOK pe P ε L EP MP nf) {z W : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) (hW0 : 0 ≤ W)
    (hW1 : W ≤ 1 / 4) (hW : |W - z * z| ≤ 1 / 9007199254740992 * |z * z| + 1 / 2 ^ 200) :
    |z + z * W * P W - Real.arcsin z| ≤ (ε + L / 2 ^ 54) * z := by
  obtain ⟨hap, hlip, -, -, -, hL0, -, -, -⟩ := id ok
  have hzz : z * z ≤ 1 / 4 := by nlinarith only [hz0, hz1]
  have hzz0 : 0 ≤ z * z := mul_nonneg hz0 hz0
  have ha := hap z hz0 hz1
  have hl := hlip W (z * z) hW0 hW1 hzz0 hzz
  rw [abs_of_nonneg hzz0] at hW
  have hW' : |W - z * z| ≤ 1 / 2 ^ 54 := by linarith only [hW, hzz]
  have hl' : |W * P W - z * z * P (z * z)| ≤ L / 2 ^ 54 :=
    hl.trans (by
      have := mul_le_mul_of_nonneg_left hW' hL0
      linarith only [this])
  have e : z + z * W * P W - Real.arcsin z =
      z * (W * P W - z * z * P (z * z)) - (Real.arcsin z - (z + z ^ 3 * P (z ^ 2))) := by
    rw [sq]; ring
  rw [e]
  have h1 : |z * (W * P W - z * z * P (z * z))| ≤ z * (L / 2 ^ 54) := by
    rw [abs_mul, abs_of_nonneg hz0]; exact mul_le_mul_of_nonneg_left hl' hz0
  have h2 := abs_sub (z * (W * P W - z * z * P (z * z))) (Real.arcsin z - (z + z ^ 3 * P (z ^ 2)))
  have h3 : z * (L / 2 ^ 54) = L / 2 ^ 54 * z := by ring
  have h4 : (ε + L / 2 ^ 54) * z = ε * z + L / 2 ^ 54 * z := by ring
  linarith only [h1, h2, ha, h3, h4]

/-- **From `1/2` up, on real numbers**: `2zh + 2zh·W·P(W)` against `2·arcsin √W`. -/
theorem pn_asin_sqrt {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ}
    (ok : AsinPolyOK pe P ε L EP MP nf) {W zh : ℝ} (hW0 : 0 ≤ W) (hW1 : W ≤ 1 / 4)
    (ez : |zh - √W| ≤ 1 / 9007199254740992 * √W + 1 / 2 ^ 200) :
    |2 * zh + 2 * zh * W * P W - 2 * Real.arcsin √W| ≤
      2 * √W * (ε + (1 + MP / 4) / 2 ^ 53) + 1 / 2 ^ 190 := by
  obtain ⟨hap, -, -, hP, -, -, -, -, hMP⟩ := id ok
  set z := √W with hzd
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz1 : z ≤ 1 / 2 := sq_sqrt_le hW0 hW1
  have hzz : z ^ 2 = W := Real.sq_sqrt hW0
  have ha := hap z hz0 hz1
  rw [hzz, show z ^ 3 = z * W by rw [← hzz]; ring] at ha
  have hPW := hP W hW0 hW1
  have hMP0 : 0 ≤ MP := (abs_nonneg _).trans hPW
  have hWP : |1 + W * P W| ≤ 1 + MP / 4 := by
    have k1 : |W * P W| ≤ 1 / 4 * MP := by
      rw [abs_mul, abs_of_nonneg hW0]; exact mul_le_mul hW1 hPW (abs_nonneg _) (by norm_num)
    have k2 := abs_add_le 1 (W * P W)
    rw [abs_one] at k2; linarith only [k1, k2]
  have e : 2 * zh + 2 * zh * W * P W - 2 * Real.arcsin z =
      2 * ((zh - z) * (1 + W * P W)) - 2 * (Real.arcsin z - (z + z * W * P W)) := by ring
  rw [e]
  have h1 : |(zh - z) * (1 + W * P W)| ≤
      (1 / 9007199254740992 * z + 1 / 2 ^ 200) * (1 + MP / 4) := pm ez hWP
  have h2 := abs_sub (2 * ((zh - z) * (1 + W * P W))) (2 * (Real.arcsin z - (z + z * W * P W)))
  have q1 : |2 * ((zh - z) * (1 + W * P W))| = 2 * |(zh - z) * (1 + W * P W)| := by
    rw [abs_mul, abs_two]
  have q2 : |2 * (Real.arcsin z - (z + z * W * P W))| = 2 * |Real.arcsin z - (z + z * W * P W)| :=
      by
    rw [abs_mul, abs_two]
  rw [q1, q2] at h2
  have hzm : 0 ≤ z * MP := mul_nonneg hz0 hMP0
  have e2 : 2 * z * (ε + (1 + MP / 4) / 2 ^ 53) =
      2 * (ε * z) + 2 / 2 ^ 53 * z + 2 / 2 ^ 55 * (z * MP) := by ring
  rw [e2]
  have e3 : (1 / 9007199254740992 * z + 1 / 2 ^ 200) * (1 + MP / 4) =
      1 / 9007199254740992 * z + 1 / 9007199254740992 / 4 * (z * MP) + 1 / 2 ^ 200 +
        1 / 2 ^ 202 * MP := by ring
  rw [e3] at h1
  linarith only [h1, h2, ha, hMP, hMP0, hzm]

end Mathri.Atan
