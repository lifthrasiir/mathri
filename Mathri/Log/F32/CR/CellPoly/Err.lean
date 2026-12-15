/-
The kernel of `mathri_logf_cr` (one polynomial, `Mathri.Log2.lcpKerEM`) in any rounding mode `m`:
the kernel of `mathri_log2f_cr`, `y2 ≈ log2 x`, times `LN2 = RN(log 2)`, rounded in `m`.

* Against `log x` (`lcpKerEM_err`): with `|LN2 - log 2| ≤ 2^-55`, the product adds `2^-52` and
  `2^-54` to the relative error `e2` of `y2` (`mul_ln2_err`), so `12·2^-52·|log x|` near `1` and
  `3.7·2^-52·|log x|` elsewhere.
* Against `s·Q`, `s` the value of `LN2` and `Q` the real result of `y2` (`lcpKerEM_Q`): within
  `lcpE lnS`, for the rational check of the inputs near the grid (`Mathri.Log2.lcpNearOK`).
-/
module

public import Mathri.Log2.F32.CR.CellPoly.Near
import Mathri.Log2.F32.Spec
import Mathri.Real.Log2
import Mathri.Real.Exp2
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log

open Mathri.Log2 Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The value of the word `wLn2`, `RN(log 2)`. -/
def ln2S : ℚ := 6243314768165359 / 9007199254740992

/-- The factor of `logf`'s result, for `Mathri.Log2.lcpNearOK`. -/
def lnS : Option ℚ := some ln2S

private theorem ln2S_dec : decodes wLn2 ln2S = true := by decide +kernel

/-- `|LN2 - log 2| ≤ 2^-55`. -/
theorem ln2S_err : |(ln2S : ℝ) - Real.log 2| ≤ 1 / 2 ^ 55 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have a : (Mathri.Real.ln2Hi : ℝ) - ln2S ≤ 1 / 2 ^ 55 := by
    unfold Mathri.Real.ln2Hi ln2S; push_cast; norm_num
  have b : (ln2S : ℝ) - Mathri.Real.ln2Lo ≤ 1 / 2 ^ 55 := by
    unfold Mathri.Real.ln2Lo ln2S; push_cast; norm_num
  rw [abs_le]; constructor <;> linarith

/-- **The product by `LN2`** on real numbers: `y ≈ S·y2` with `y2` within `e2·|ℓ| + 16H` of `ℓ`
gives `y` within `(e2 + 2^-52 + 2^-54)·|L·ℓ| + 16H` of `L·ℓ`. -/
theorem mul_ln2_err {y y2 l S L e2 H : ℝ} (hS : |S - L| ≤ 1 / 2 ^ 55) (hL1 : 69 / 100 ≤ L)
    (hL2 : L ≤ 7 / 10) (he0 : 0 ≤ e2) (he : e2 ≤ 11 / 2 ^ 52) (hH : 0 ≤ H)
    (h2 : |y2 - l| ≤ e2 * |l| + 16 * H) (hy : |y - S * y2| ≤ 1 / 2 ^ 52 * |S * y2| + 2 * H) :
    |y - L * l| ≤ (e2 + 1 / 2 ^ 52 + 1 / 2 ^ 54) * |L * l| + 16 * H := by
  set A := |l| with hA
  have hA0 : 0 ≤ A := abs_nonneg l
  have hLl : |L * l| = L * A := by rw [abs_mul, abs_of_pos (by linarith)]
  rw [hLl]
  have hSb := abs_le.1 hS
  have hS0 : 0 < S := by linarith
  have hS1 : S ≤ L + 1 / 2 ^ 55 := by linarith
  -- `|y2| ≤ (1 + e2)·A + 16H`
  have hy2 : |y2| ≤ (1 + e2) * A + 16 * H := by
    have := abs_sub_abs_le_abs_sub y2 l
    linarith
  have hSy2 : |S * y2| ≤ S * ((1 + e2) * A + 16 * H) := by
    rw [abs_mul, abs_of_pos hS0]; exact mul_le_mul_of_nonneg_left hy2 hS0.le
  -- the three parts
  have p1 : |S * (y2 - l)| ≤ S * (e2 * A + 16 * H) := by
    rw [abs_mul, abs_of_pos hS0]; exact mul_le_mul_of_nonneg_left h2 hS0.le
  have p2 : |(S - L) * l| ≤ 1 / 2 ^ 55 * A := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hS hA0
  have e : y - L * l = (y - S * y2) + S * (y2 - l) + (S - L) * l := by ring
  rw [e]
  have t := abs_add_le (y - S * y2 + S * (y2 - l)) ((S - L) * l)
  have t' := abs_add_le (y - S * y2) (S * (y2 - l))
  -- bound `S·(…)` by `(L + 2^-55)·(…)`
  have q1 : S * (e2 * A + 16 * H) ≤ (L + 1 / 2 ^ 55) * (e2 * A) + 7 / 10 * (16 * H) +
      1 / 2 ^ 55 * (16 * H) := by
    have := mul_le_mul_of_nonneg_right hS1 (by positivity : 0 ≤ e2 * A + 16 * H)
    nlinarith only [this, hL2, hH]
  have q2 : 1 / 2 ^ 52 * |S * y2| ≤ 1 / 2 ^ 52 * ((L + 1 / 2 ^ 55) * ((1 + e2) * A + 16 * H)) := by
    refine mul_le_mul_of_nonneg_left (hSy2.trans ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_right hS1 (by positivity)
  -- collect: the coefficient of `A`, then that of `H`
  have cA : (L + 1 / 2 ^ 55) * (e2 * A) + 1 / 2 ^ 52 * ((L + 1 / 2 ^ 55) * ((1 + e2) * A)) +
      1 / 2 ^ 55 * A ≤ (e2 + 1 / 2 ^ 52 + 1 / 2 ^ 54) * (L * A) := by
    have k1 : (1 / 2 ^ 55 : ℝ) * (e2 * A) ≤ 1 / 2 ^ 55 * (11 / 2 ^ 52 * A) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hA0) (by norm_num)
    have k2 : 1 / 2 ^ 52 * (1 / 2 ^ 55 * ((1 + e2) * A)) ≤
        1 / 2 ^ 52 * (1 / 2 ^ 55 * ((1 + 11 / 2 ^ 52) * A)) := by
      gcongr
    have k3 : 1 / 2 ^ 52 * (L * (e2 * A)) ≤ 1 / 2 ^ 52 * (7 / 10 * (11 / 2 ^ 52 * A)) := by
      gcongr
    have k4 : (69 / 100 : ℝ) * A ≤ L * A := mul_le_mul_of_nonneg_right hL1 hA0
    nlinarith only [k1, k2, k3, k4, hA0]
  have cH : 7 / 10 * (16 * H) + 1 / 2 ^ 55 * (16 * H) +
      1 / 2 ^ 52 * ((L + 1 / 2 ^ 55) * (16 * H)) + 2 * H ≤ 16 * H := by
    have : (L + 1 / 2 ^ 55) * (16 * H) ≤ 1 * (16 * H) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith only [this, hH]
  have q2' : 1 / 2 ^ 52 * ((L + 1 / 2 ^ 55) * ((1 + e2) * A + 16 * H)) =
      1 / 2 ^ 52 * ((L + 1 / 2 ^ 55) * ((1 + e2) * A)) +
        1 / 2 ^ 52 * ((L + 1 / 2 ^ 55) * (16 * H)) := by ring
  linarith only [t, t', hy, p1, p2, q1, q2, q2', cA, cH]

/-- `|log2 x| ≤ 150` and the kernel `y2` within `11·2^-52·|log2 x| + 16η`: `|y2| ≤ 151`. -/
private theorem y2_le {y2 l : ℝ} (hl : |l| ≤ 150) (h : |y2 - l| ≤ 11 / 2 ^ 52 * |l| + 16 * η) :
    |y2| ≤ 151 := by
  have := abs_sub_abs_le_abs_sub y2 l
  have h1 : 11 / 2 ^ 52 * |l| ≤ 11 / 2 ^ 52 * 150 := mul_le_mul_of_nonneg_left hl (by norm_num)
  have h2 := η_le
  linarith

/-- **The kernel of `logf` in any mode**, against `log x`. -/
theorem lcpKerEM_err (m : Mode) {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true)
    {C : CPWords} {c : CPC} (hI : CPInst C c) (hacc : CPAcc c) {x : Binary32}
    (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    Fin64 (lcpKerEM m W C x) ∧
      |val (lcpKerEM m W C x) - Real.log (F32.val x)| ≤
        (if |F32.val x - 1| < 1 / 32 then 12 / 2 ^ 52 else 37 / 10 / 2 ^ 52) *
          |Real.log (F32.val x)| + 16 * η := by
  obtain ⟨fy2, ey2⟩ := lcpKerM_err m htab hI hacc hx hpos
  have h150 := abs_logb2_le hx hpos
  set l := Real.logb 2 (F32.val x)
  set e2 : ℝ := if |F32.val x - 1| < 1 / 32 then 107 / 10 / 2 ^ 52 else 19 / 8 / 2 ^ 52 with he2d
  have he2 : e2 ≤ 11 / 2 ^ 52 := by rw [he2d]; split_ifs <;> norm_num
  have he0 : 0 ≤ e2 := by rw [he2d]; split_ifs <;> norm_num
  have hy2 : |val (lcpKerM m W C x)| ≤ 151 :=
    y2_le h150 (ey2.trans (by gcongr))
  obtain ⟨f1, v1⟩ := of_decodes ln2S_dec
  have hS1 : |val (f64w wLn2)| ≤ 1 := by
    rw [v1]; unfold ln2S; push_cast; norm_num [abs_of_pos]
  obtain ⟨fy, ey, -⟩ := rm_mul m f1 fy2 hS1 hy2 (by norm_num)
  refine ⟨fy, ?_⟩
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  rw [hu, v1] at ey
  have hln : Real.log (F32.val x) = Real.log 2 * l := by
    rw [Mathri.Real.log_eq_logb2]; ring
  obtain ⟨hL1, hL2⟩ := Mathri.Real.ln2_mem
  have hL1' : (69 / 100 : ℝ) ≤ Real.log 2 := by
    have : (69 / 100 : ℝ) ≤ Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
    linarith
  have hL2' : Real.log 2 ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have h := mul_ln2_err ln2S_err hL1' hL2' he0 he2 (by positivity) ey2 ey
  have hlcp : lcpKerEM m W C x = mul64M m (f64w wLn2) (lcpKerM m W C x) := rfl
  rw [hlcp, hln]
  refine h.trans ?_
  have hA := abs_nonneg (Real.log 2 * l)
  gcongr
  rw [he2d]; split_ifs <;> norm_num

/-- **The kernel of `logf` against `s·Q`**, `Q` the real result of the kernel of `log2f`. -/
theorem lcpKerEM_Q (m : Mode) {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true)
    {C : CPWords} {c : CPC} (hI : CPInst C c) (hacc : CPAcc c) {x : Binary32}
    (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    ∃ (k : ℤ) (j : ℕ) (z : ℝ), j < 128 ∧ (zLo j : ℝ) ≤ z ∧ z < zHi j ∧
      z * 2 ^ k = F32.val x ∧
      |val (lcpKerEM m W C x) - (lcpS lnS : ℝ) * lcpQ W c k j z| ≤
        lcpE lnS (lcpQ W c k j z) (lcpW W j z) := by
  obtain ⟨k, j, z, hj, hz1, hz2, hzx, -, hQ⟩ := lcpKerM_Q m htab hI hx hpos
  refine ⟨k, j, z, hj, hz1, hz2, hzx, ?_⟩
  obtain ⟨fy2, ey2⟩ := lcpKerM_err m htab hI hacc hx hpos
  have h150 := abs_logb2_le hx hpos
  have hy2 : |val (lcpKerM m W C x)| ≤ 151 :=
    y2_le h150 (ey2.trans (by gcongr; split_ifs <;> norm_num))
  obtain ⟨f1, v1⟩ := of_decodes ln2S_dec
  have hS1 : |val (f64w wLn2)| ≤ 1 := by
    rw [v1]; unfold ln2S; push_cast; norm_num [abs_of_pos]
  obtain ⟨-, ey, -⟩ := rm_mul m f1 fy2 hS1 hy2 (by norm_num)
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  rw [hu, v1] at ey
  have hlcp : lcpKerEM m W C x = mul64M m (f64w wLn2) (lcpKerM m W C x) := rfl
  rw [hlcp]
  set Q := lcpQ W c k j z
  set w := lcpW W j z
  set y2 := val (lcpKerM m W C x)
  set e := (|Q| + 9 / 2 * |w| + 1 / 2 ^ 43) / 2 ^ 52 with hed
  have hS : ((lcpS lnS : ℚ) : ℝ) = (ln2S : ℝ) := rfl
  have hE : lcpE lnS Q w = (ln2S : ℝ) * e + (ln2S : ℝ) * (|Q| + e) / 2 ^ 52 + 1 / 2 ^ 1000 := rfl
  rw [hS, hE]
  have hQ' : |y2 - Q| ≤ e := by
    rw [hed]; have := hQ; linarith only [this]
  have hS0 : (0 : ℝ) < ln2S := by unfold ln2S; norm_num
  have hy2Q : |y2| ≤ |Q| + e := by
    have := abs_sub_abs_le_abs_sub y2 Q; linarith
  have a1 : |(ln2S : ℝ) * y2 - ln2S * Q| ≤ ln2S * e := by
    rw [← mul_sub, abs_mul, abs_of_pos hS0]; exact mul_le_mul_of_nonneg_left hQ' hS0.le
  have a2 : 1 / 2 ^ 52 * |(ln2S : ℝ) * y2| ≤ ln2S * (|Q| + e) / 2 ^ 52 := by
    rw [abs_mul, abs_of_pos hS0]
    have := mul_le_mul_of_nonneg_left hy2Q hS0.le
    linarith
  have a3 : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
  have t := abs_sub_le (val (mul64M m (f64w wLn2) (lcpKerM m W C x))) ((ln2S : ℝ) * y2) (ln2S * Q)
  linarith

end Mathri.Log
