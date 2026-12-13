/-
The core of the binary64 `atan`, `asin`, `acos` fast path as the function proofs use it:
`A64K2OK W`, the contract of `Mathri.Atan.a64K2` (`a64K2_spec` of `Mathri.Atan.F64.CR.FastKer`)
taken as a hypothesis, and the core on a double-double within `3·2^-67` relative of `r`
(`fk_ker`: `KNear2`, within `2^-65` relative of `arctan r`).

* `fk_atan_pert`: `arctan` moves by at most `δ·arctan r` (and a hair) when `r` moves by `δ·r`;
* `fk_sqrt_rel`, `fk_divA_rel`, `fk_divS_rel`: relative errors through `√`, `a/s`, `s/a`, with the
  `2^-67` reductions of `Mathri.Atan.F64.CR.FastRedDiv`, `FastRedSqrt`, `FastRedW`.
-/
module

public import Mathri.Atan.F64.CR.FastInst
public import Mathri.Atan.F64.SpecReal

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The contract of the core `a64K2 W` (that of `a64K2_spec`). -/
def A64K2OK (W : A64CRWords) : Prop :=
  ∀ qh ql : Binary64, Fin64 qh → Fin64 ql → 1 / 2 ^ 56 ≤ val qh → val qh ≤ 1 →
    |val ql| ≤ val qh / 2 ^ 50 →
    Fin64 (a64K2 W qh ql).1 ∧ Fin64 (a64K2 W qh ql).2 ∧
      0 ≤ val (a64K2 W qh ql).1 ∧ val (a64K2 W qh ql).1 ≤ 4 / 5 ∧
      |val (a64K2 W qh ql).2| ≤ Real.arctan (val qh + val ql) / 2 ^ 14 ∧
      |val (a64K2 W qh ql).1 + val (a64K2 W qh ql).2 - Real.arctan (val qh + val ql)| ≤
        Real.arctan (val qh + val ql) / 2 ^ 68

/-- A core result `(H, L)` within `2^-65` relative of `T ∈ [2^-60, 4/5]`, with the bounds the
combinations and Ziv's test ask. -/
def KNear2 (k : Binary64 × Binary64) (T : ℝ) : Prop :=
  Fin64 k.1 ∧ Fin64 k.2 ∧ 0 ≤ val k.1 ∧ val k.1 ≤ 4 / 5 ∧ |val k.2| ≤ T / 2 ^ 14 + T / 2 ^ 70 ∧
    1 / 2 ^ 60 ≤ T ∧ T ≤ 4 / 5 ∧ |val k.1 + val k.2 - T| ≤ T / 2 ^ 65

/-- **`arctan` of a perturbed argument**: `|Q - r| ≤ δ·r` moves `arctan` by `δ·(1 + 2^-59)·arctan r`. -/
private theorem fk_atan_pert {Q r δ : ℝ} (hr : 0 < r) (hQ : 0 ≤ Q) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 60)
    (h : |Q - r| ≤ r * δ) :
    |Real.arctan Q - Real.arctan r| ≤ Real.arctan r * (δ * (1 + 1 / 2 ^ 59)) := by
  have hQr : 0 ≤ Q * r := mul_nonneg hQ hr.le
  have h1 := Mathri.Real.abs_arctan_sub_le (a := Q) (b := r) (by linarith only [hQr])
  have hp : 0 < 1 + Q * r := by linarith only [hQr]
  have hT := Mathri.Real.div_one_add_sq_le_arctan hr.le
  set A := r / (1 + r ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hAe : A * (1 + r ^ 2) = r := by rw [hA]; field_simp
  -- `1 + r² ≤ (1 + 2^-59)(1 + Q·r)`
  have hQ' : r - r * δ ≤ Q := by have := (abs_le.1 h).1; linarith only [this]
  have hrr : r * r - r * r * δ ≤ Q * r := by
    have := mul_le_mul_of_nonneg_right hQ' hr.le; linarith only [this]
  have hrd : r * r * δ ≤ r * r * (1 / 2 ^ 60) := mul_le_mul_of_nonneg_left hδ (by positivity)
  have hk : 1 + r ^ 2 ≤ (1 + 1 / 2 ^ 59) * (1 + Q * r) := by
    have hrr0 : 0 ≤ r * r * δ := by positivity
    nlinarith only [hrr, hrd, hrr0, hQr]
  have h2 : |Q - r| / (1 + Q * r) ≤ A * (δ * (1 + 1 / 2 ^ 59)) := by
    rw [div_le_iff₀ hp]
    have := mul_le_mul_of_nonneg_left hk (mul_nonneg hA0 hδ0)
    calc |Q - r| ≤ r * δ := h
      _ = A * (1 + r ^ 2) * δ := by rw [hAe]
      _ = A * δ * (1 + r ^ 2) := by ring
      _ ≤ A * δ * ((1 + 1 / 2 ^ 59) * (1 + Q * r)) := this
      _ = _ := by ring
  have h3 : A * (δ * (1 + 1 / 2 ^ 59)) ≤ Real.arctan r * (δ * (1 + 1 / 2 ^ 59)) :=
    mul_le_mul_of_nonneg_right hT (by positivity)
  linarith only [h1, h2, h3]

/-- **The core near `r`**: on `qh + ql` within `3·2^-67` relative of `r > 0`. -/
theorem fk_ker {W : A64CRWords} (hK : A64K2OK W) {qh ql : Binary64} (fqh : Fin64 qh)
    (fql : Fin64 ql) (h0 : 1 / 2 ^ 56 ≤ val qh) (h1 : val qh ≤ 1) (hl : |val ql| ≤ val qh / 2 ^ 50)
    {r : ℝ} (hr : 0 < r) (hQr : |val qh + val ql - r| ≤ r * (3 / 2 ^ 67)) :
    KNear2 (a64K2 W qh ql) (Real.arctan r) := by
  obtain ⟨fH, fL, hH0, hH1, hL, hE⟩ := hK qh ql fqh fql h0 h1 hl
  have hl' := abs_le.1 hl
  have hQ0 : 0 ≤ val qh + val ql := by linarith only [hl'.1, h0]
  have hp := fk_atan_pert hr hQ0 (by norm_num) (by norm_num) hQr
  have hq' := abs_le.1 hQr
  have hr2 : r ≤ 1 + 1 / 2 ^ 49 := by linarith only [hq'.1, hl'.2, h1, hr]
  have hr0 : 1 / 2 ^ 57 ≤ r := by linarith only [hq'.2, hl'.1, h0, hr]
  generalize val qh + val ql = Q at hQ0 hQr hp hL hE
  have hT0 : 0 ≤ Real.arctan r := Real.arctan_nonneg.2 hr.le
  have hT : r / 5 ≤ Real.arctan r := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hr.le)
    apply div_le_div_of_nonneg_left hr.le (by positivity)
    nlinarith only [hr2, hr]
  have hp' := abs_le.1 hp
  refine ⟨fH, fL, hH0, hH1, ?_, by linarith only [hT, hr0], ?_, ?_⟩
  · linarith only [hL, hp'.2, hT0]
  · have := sp64_atan_le_four_fifths hr2; linarith only [this]
  · have h3 := abs_sub_le (val (a64K2 W qh ql).1 + val (a64K2 W qh ql).2) (Real.arctan Q)
      (Real.arctan r)
    linarith only [h3, hE, hp, hp'.2, hT0]

/-! ## Relative errors -/

/-- `√` of a value `2^-67` relative from `w`, rounded `2^-67` relative, is `7·2^-69` relative
from `√w`. -/
theorem fk_sqrt_rel {W w S : ℝ} (hw : 0 < w) (hW : |W - w| ≤ w / 2 ^ 67)
    (hS : |S - √W| ≤ √W / 2 ^ 67) : |S - √w| ≤ √w * (7 / 2 ^ 69) := by
  have sw := Real.sqrt_pos.2 hw
  have hW' := abs_le.1 hW
  have hW0 : 0 ≤ W := by linarith only [hW'.1, hw]
  have sW := Real.sqrt_nonneg W
  have ew : √w * √w = w := Real.mul_self_sqrt hw.le
  have eW : √W * √W = W := Real.mul_self_sqrt hW0
  -- `√W ≥ √w·(1 - 2^-67)`
  have hlo : √w * (1 - 1 / 2 ^ 67) ≤ √W := by
    rw [Real.le_sqrt (by positivity) hW0]
    have e : (√w * (1 - 1 / 2 ^ 67)) ^ 2 = w * (1 - 1 / 2 ^ 67) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hw.le]
    rw [e]
    have : w * (1 - 1 / 2 ^ 67) ^ 2 ≤ w * (1 - 1 / 2 ^ 67) :=
      mul_le_mul_of_nonneg_left (by norm_num) hw.le
    linarith only [this, hW'.1]
  have hd : |√W - √w| * (√w * (2 - 1 / 2 ^ 67)) ≤ √w * √w / 2 ^ 67 := by
    have e : |√W - √w| * (√W + √w) = |W - w| := by
      rw [← abs_of_nonneg (by linarith only [sW, sw] : 0 ≤ √W + √w), ← abs_mul]
      congr 1; linear_combination eW - ew
    have : |√W - √w| * (√w * (2 - 1 / 2 ^ 67)) ≤ |√W - √w| * (√W + √w) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlo]) (abs_nonneg _)
    linarith only [this, e, hW, ew]
  have hd' : |√W - √w| * (2 - 1 / 2 ^ 67) ≤ √w / 2 ^ 67 := by
    have : |√W - √w| * (2 - 1 / 2 ^ 67) * √w ≤ √w / 2 ^ 67 * √w :=
      calc |√W - √w| * (2 - 1 / 2 ^ 67) * √w = |√W - √w| * (√w * (2 - 1 / 2 ^ 67)) := by ring
        _ ≤ √w * √w / 2 ^ 67 := hd
        _ = _ := by ring
    exact le_of_mul_le_mul_right this sw
  have hk : |√W - √w| ≤ √w * (1 / 2 ^ 68 + 1 / 2 ^ 130) := by
    linarith only [hd', sw, abs_nonneg (√W - √w)]
  have h3 : √W ≤ √w + √w * (1 / 2 ^ 68 + 1 / 2 ^ 130) := by
    have := (abs_le.1 hk).2; linarith only [this]
  have h2 := abs_sub_le S (√W) (√w)
  linarith only [h2, hS, hk, h3, sw]

/-- `Q ≈ a/S` with `S` `7·2^-69` relative from `s`: `Q` is `3·2^-67` relative from `a/s`. -/
theorem fk_divA_rel {a s S Q : ℝ} (ha : 0 < a) (hs : 0 < s) (hS : |S - s| ≤ s * (7 / 2 ^ 69))
    (hQ : |Q - a / S| ≤ a / S / 2 ^ 67) : |Q - a / s| ≤ a / s * (3 / 2 ^ 67) := by
  have hS0 : s * (1 - 7 / 2 ^ 69) ≤ S := by have := (abs_le.1 hS).1; linarith only [this]
  have hSp : 0 < S := lt_of_lt_of_le (by positivity) hS0
  have hq : a / S ≤ a / s * (1 + 1 / 2 ^ 64) := by
    rw [div_le_iff₀ hSp]
    have e : a / s * (1 + 1 / 2 ^ 64) * S = a * (S / s) * (1 + 1 / 2 ^ 64) := by ring
    rw [e]
    have : 1 - 7 / 2 ^ 69 ≤ S / s := by rw [le_div_iff₀ hs]; linarith only [hS0]
    have h2 : a * (1 - 7 / 2 ^ 69) ≤ a * (S / s) := mul_le_mul_of_nonneg_left this ha.le
    nlinarith only [h2, ha]
  have hd : |a / S - a / s| ≤ a / S * (7 / 2 ^ 69) := by
    have e : a / S - a / s = a / S * ((s - S) / s) := by field_simp
    rw [e, abs_mul, abs_of_pos (div_pos ha hSp), abs_div, abs_of_pos hs, abs_sub_comm]
    have : |S - s| / s ≤ 7 / 2 ^ 69 := by rw [div_le_iff₀ hs]; linarith only [hS]
    exact mul_le_mul_of_nonneg_left this (div_pos ha hSp).le
  have h2 := abs_sub_le Q (a / S) (a / s)
  have hp : 0 ≤ a / s := (div_pos ha hs).le
  linarith only [h2, hQ, hd, hq, hp]

/-- `Q ≈ S/a` with `S` `7·2^-69` relative from `s`: `Q` is `3·2^-67` relative from `s/a`. -/
theorem fk_divS_rel {a s S Q : ℝ} (ha : 0 < a) (hs : 0 < s) (hS : |S - s| ≤ s * (7 / 2 ^ 69))
    (hQ : |Q - S / a| ≤ S / a / 2 ^ 67) : |Q - s / a| ≤ s / a * (3 / 2 ^ 67) := by
  have hd : |S / a - s / a| ≤ s / a * (7 / 2 ^ 69) := by
    rw [← sub_div, abs_div, abs_of_pos ha]
    calc |S - s| / a ≤ s * (7 / 2 ^ 69) / a := div_le_div_of_nonneg_right hS ha.le
      _ = s / a * (7 / 2 ^ 69) := by ring
  have hq : S / a ≤ s / a * (1 + 7 / 2 ^ 69) := by
    have := (abs_le.1 hd).2; linarith only [this]
  have h2 := abs_sub_le Q (S / a) (s / a)
  have hp : 0 ≤ s / a := (div_pos hs ha).le
  linarith only [h2, hQ, hd, hq, hp]

end Mathri.Atan
