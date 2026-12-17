/-
The outputs of the polynomial path of the binary64 `expm1` on `2^-54 ≤ |x| < 1/16`: `p0`'s
`RN(s + l)` is faithful (`emPolyF_spec`: `δ` is far below half an ulp of `e^x - 1 ≥ 15/16·|x|`),
and `cr`'s test gives `RN(e^x - 1)` or calls the accurate path (`emPolyCRF_spec`).
-/
module

public import Mathri.Expm1.F64.PolyPath
public import Mathri.Expm1.F64.Ziv
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `|e^x - 1| ≥ 15/16·|x|` on `|x| ≤ 1/16`. -/
theorem expm1_ge_abs {X : ℝ} (h : |X| ≤ 1 / 16) : |X| * (15 / 16) ≤ |Real.exp X - 1| := by
  have e := Real.abs_exp_sub_one_sub_id_le (x := X) (h.trans (by norm_num))
  have t := abs_sub_abs_le_abs_sub X (Real.exp X - 1)
  rw [abs_sub_comm X] at t
  have h2 : X ^ 2 ≤ |X| / 16 := by
    rw [← sq_abs]; nlinarith only [h, abs_nonneg X]
  linarith only [e, t, h2]

/-- **`p0`'s polynomial path is faithful.** -/
theorem emPolyF_spec {hor : Binary64 → Binary64} {lo : Binary64 → Binary64 → Binary64 → Binary64}
    (hH : HorGood hor) (hL : LoGood lo) {x : Binary64} (hx : Fin64 x) (ha0 : 1 / 2 ^ 54 ≤ |val x|)
    (ha1 : |val x| < 1 / 16) :
    Fin64 (emPolyF hor lo x) ∧
      |val (emPolyF hor lo x) - (Real.exp (val x) - 1)| ≤ ulp (Real.exp (val x) - 1) := by
  obtain ⟨fs, fl, -, hd, -, -, -, bl, bs⟩ := emPolyP_spec hH hL hx ha0 ha1
  have f := add_fin fs fl (le_2_1023'' (by
    have := abs_add_le (val (emPolyP hor lo x).1) (val (emPolyP hor lo x).2.1); linarith only [this, bl, bs]))
  refine ⟨f, ?_⟩
  unfold emPolyF
  rw [add_val f]
  apply faithful
  have hu := ulp_ge (Real.exp (val x) - 1)
  have hy := expm1_ge_abs ha1.le
  set a := |val x|
  have hpos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have h2 : a ^ 2 ≤ 1 / 256 := by nlinarith only [hpos, ha1]
  have h3 : a ^ 3 ≤ a / 256 := by
    have := mul_le_mul_of_nonneg_left h2 hpos.le
    rw [show a ^ 3 = a * a ^ 2 by ring]; linarith only [this]
  unfold emPolyD at hd
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  linarith only [hd, hu, hy, h3, hpos, ha0]

/-- **`cr`'s polynomial path**: the accurate path, or `RN(e^x - 1)`. -/
theorem emPolyCRF_spec {hor : Binary64 → Binary64} {lo : Binary64 → Binary64 → Binary64 → Binary64}
    {acc : BitVec 64 → Binary64} (hH : HorGood hor) (hL : LoGood lo) {x : Binary64} (hx : Fin64 x)
    (ha0 : 1 / 2 ^ 54 ≤ |val x|) (ha1 : |val x| < 1 / 16) :
    emPolyCRF hor lo acc x = acc (wordOf x) ∨
      (Fin64 (emPolyCRF hor lo acc x) ∧
        val (emPolyCRF hor lo acc x) = Model.roundAt fmt (Real.exp (val x) - 1)) := by
  obtain ⟨fs, fl, fw, hd, hm, hw0, hw1, bl, bs⟩ := emPolyP_spec hH hL hx ha0 ha1
  unfold emPolyCRF
  rcases emZiv_spec (fin := id) (acc := acc) (u := wordOf x) fs fl fw hd hw0 hw1
    (bl.trans (by norm_num)) (bs.trans (by norm_num)) hm with h | ⟨lb, g, v, e⟩
  · exact Or.inl h
  · right; rw [e]; exact ⟨g, v⟩

end Mathri.Expm1
