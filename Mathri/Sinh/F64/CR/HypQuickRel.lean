/-
The scale `S ≈ cosh x` of the errors of the first stages (`Mathri.Sinh.quickSinhV`) against
`sinh x` and `h`, for `|x| ≥ 1/16`: what the ends of `sinh_p0` and `sinh_in` need.
-/
module

public import Mathri.Sinh.F64.CR.HypQuickFn
public import Mathri.Exp2.F64.CR.QuickTable
import Mathri.Sinh.F64.CR.HypQuick

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- `cosh X ≤ 16.04·|sinh X|` from `1/16` up. -/
theorem cosh_le_sinh {X : ℝ} (h : 1 / 16 ≤ |X|) : Real.cosh X ≤ 1604 / 100 * |Real.sinh X| := by
  have h1 : |X| ≤ |Real.sinh X| := by
    rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg X)
  have h2 : Real.cosh X ^ 2 = |Real.sinh X| ^ 2 + 1 := by rw [sq_abs, Real.cosh_sq]
  have h3 : (1 / 16 : ℝ) ^ 2 ≤ |Real.sinh X| ^ 2 := pow_le_pow_left₀ (by norm_num) (h.trans h1) 2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h2, mul_pow]; norm_num at h3 ⊢; linarith only [h3]

/-- The scale from `|sinh x|` and from `|h|`. -/
theorem quickSinhV_rel {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 34 / 10)
    (hxl : 1 / 16 ≤ |val x|) :
    val (quickHS T x) ≤ 161 / 10 * |Real.sinh (val x)| ∧
      val (quickHS T x) ≤ 17 * |val (quickSh T x)| := by
  obtain ⟨-, -, -, h1, -, -, hl, hV⟩ := quickSinhV hT hs hx hxa
  obtain ⟨-, -, -, -, hl', hV'⟩ := quickCoshV hT hs hx hxa
  have hc := cosh_le_sinh hxl
  have a1 : val (quickHS T x) ≤ 161 / 10 * |Real.sinh (val x)| := by
    have e1 := (abs_le.1 hV').2
    have e2 := (abs_le.1 hl').1
    norm_num at e1 e2 ⊢; linarith only [e1, e2, hc, h1]
  refine ⟨a1, ?_⟩
  have e3 := abs_sub_abs_le_abs_sub (Real.sinh (val x)) (val (quickSh T x))
  have e4 : |Real.sinh (val x) - val (quickSh T x)| ≤
      |val (quickSh T x) + val (quickSl T x) - Real.sinh (val x)| + |val (quickSl T x)| := by
    rw [show Real.sinh (val x) - val (quickSh T x) = val (quickSl T x) -
      (val (quickSh T x) + val (quickSl T x) - Real.sinh (val x)) by ring]
    have := abs_sub (val (quickSl T x)) (val (quickSh T x) + val (quickSl T x) - Real.sinh (val x))
    linarith only [this]
  norm_num at hV hl a1 ⊢; linarith only [a1, e3, e4, hV, hl, h1]

end Mathri.Sinh
