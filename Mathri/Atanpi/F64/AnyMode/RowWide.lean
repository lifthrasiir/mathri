/-
**The rows over `π` for `|t| ≤ 2^-8 + 2^-45`** (`row_wide`): `Mathri.Atan.RkRow`, whose interval ends at `2^-8`,
and the checks of `Mathri.Atanpi.F64.AnyMode.RowEdge` past both ends, run by the kernel.
-/
module

public import Mathri.Atan.F64.CR.RowInst
public import Mathri.Atanpi.F64.CR.RowData
import Mathri.Atanpi.F64.AnyMode.RowEdge
import Mathri.Atan.F64.CR.SqApprox
import Mathri.Atanpi.F64.CR.ZTab

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.F64 Mathri.Sinh Mathri.Atan Mathri.Atanpi Mathri.Atan.F64.CR.SqData FloatLib.Floats
  Mathri.Atanpi.F64.CR.RowData

set_option exponentiation.threshold 2000

set_option maxRecDepth 100000 in
private theorem tip0 : (List.range' 0 3).all (rowEdge wK wB T) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem tip1 : (List.range' 3 3).all (rowEdge wK wB T) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem tip2 : (List.range' 6 3).all (rowEdge wK wB T) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem tip3 : (List.range' 9 3).all (rowEdge wK wB T) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem tip4 : (List.range' 12 3).all (rowEdge wK wB T) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem tip5 : (List.range' 15 3).all (rowEdge wK wB T) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem tip6 : (List.range' 18 3).all (rowEdge wK wB T) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem tip7 : (List.range' 21 3).all (rowEdge wK wB T) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem tip8 : (List.range' 24 3).all (rowEdge wK wB T) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem tip9 : (List.range' 27 3).all (rowEdge wK wB T) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem tip10 : (List.range' 30 3).all (rowEdge wK wB T) = true := by decide +kernel

/-- Both ends of every row pass. -/
private theorem tips {j : ℕ} (hj : j ≤ 32) : rowEdge wK wB T j = true := by
  rcases (show (0 ≤ j ∧ j < 3) ∨
      (3 ≤ j ∧ j < 6) ∨
      (6 ≤ j ∧ j < 9) ∨
      (9 ≤ j ∧ j < 12) ∨
      (12 ≤ j ∧ j < 15) ∨
      (15 ≤ j ∧ j < 18) ∨
      (18 ≤ j ∧ j < 21) ∨
      (21 ≤ j ∧ j < 24) ∨
      (24 ≤ j ∧ j < 27) ∨
      (27 ≤ j ∧ j < 30) ∨
      (30 ≤ j ∧ j < 33) by omega) with
    h | h | h | h | h | h | h | h | h | h | h
  · exact List.all_eq_true.1 tip0 j (List.mem_range'_1.2 (by omega))
  · exact List.all_eq_true.1 tip1 j (List.mem_range'_1.2 (by omega))
  · exact List.all_eq_true.1 tip2 j (List.mem_range'_1.2 (by omega))
  · exact List.all_eq_true.1 tip3 j (List.mem_range'_1.2 (by omega))
  · exact List.all_eq_true.1 tip4 j (List.mem_range'_1.2 (by omega))
  · exact List.all_eq_true.1 tip5 j (List.mem_range'_1.2 (by omega))
  · exact List.all_eq_true.1 tip6 j (List.mem_range'_1.2 (by omega))
  · exact List.all_eq_true.1 tip7 j (List.mem_range'_1.2 (by omega))
  · exact List.all_eq_true.1 tip8 j (List.mem_range'_1.2 (by omega))
  · exact List.all_eq_true.1 tip9 j (List.mem_range'_1.2 (by omega))
  · exact List.all_eq_true.1 tip10 j (List.mem_range'_1.2 (by omega))

/-- What a row gives on the wider interval. -/
def RowWide (T : List (BitVec 64)) (j : ℕ) : Prop :=
  ∃ c0 c1 c2 c3 c4 c5 c6 c7 : ℝ,
    (∀ i, i < 8 → Fin64 (d64 (T.getD (8 * j + i) 0).toNat) ∧
      val (d64 (T.getD (8 * j + i) 0).toNat) = [c0, c1, c2, c3, c4, c5, c6, c7].getD i 0) ∧
    (∀ z t : ℝ, 0 < z → z ≤ 1 / 2 → |t| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 45 → (j : ℝ) / 128 + t = z * z →
      |1 / Real.pi * (Real.arcsin z / z) -
        (c0 + c1 + t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))))| ≤ 99 / 1000 / 2 ^ 61) ∧
    0 ≤ c0 ∧ c0 ≤ 3432 / 10000 ∧ |c1| ≤ 1 / 2 ^ 53 ∧ |c3| ≤ 687 / 10000 ∧ |c4| ≤ 687 / 10000 ∧
    |c5| ≤ 687 / 10000 ∧ |c6| ≤ 687 / 10000 ∧ |c7| ≤ 687 / 10000 ∧
    |c2| + |c3| / 2 ^ 8 + 1 / 2 ^ 15 ≤ 687 / 10000 ∧ |c2| + |c3| / 2 ^ 7 + 1 / 2 ^ 13 ≤ 691 / 10000

theorem row_wide {j : ℕ} (hj : j ≤ 32) : RowWide T j := by
  have hR := rows hj
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hf, hE, h0, h0', h1, h3, h4, h5, h6, h7, h8, h9⟩ := row_spec hj hR
  have q1 : (wQ : ℝ) ≤ 687 / 10000 := by unfold wQ; push_cast; norm_num
  have d1 : (wD : ℝ) ≤ 691 / 10000 := by unfold wD; push_cast; norm_num
  refine ⟨c0, c1, c2, c3, c4, c5, c6, c7, hf, fun z t hz0 hz1 ht hw => ?_, h0,
    h0'.trans (by unfold wQ; push_cast; norm_num), h1, h3.trans q1, h4.trans q1, h5.trans q1, h6.trans q1,
    h7.trans q1, h8.trans q1, h9.trans d1⟩
  have hw0 : 0 ≤ z * z := mul_self_nonneg z
  have hw1 : z * z ≤ 1 / 4 := by
    have := mul_le_mul hz1 hz1 hz0.le (by norm_num); linarith only [this]
  -- the values of the row's words
  have hval : ∀ i, i < 8 → (((rowVals T j).getD i 0 : ℚ) : ℝ) = [c0, c1, c2, c3, c4, c5, c6, c7].getD i 0 := by
    intro i hi
    rw [← (hf i hi).2]
    have hfin : rowFin T j = true := by
      unfold rowOK at hR; rw [Bool.and_eq_true] at hR; exact hR.1
    unfold rowFin at hfin
    have h1 := (List.all_eq_true.1 hfin) i (List.mem_range.2 hi)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h1
    refine Eq.trans ?_ (of_toRat? hr).2.symm
    unfold rowVals
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some, hr]
  have hB0 : (0 : ℤ) ≤ wB := by unfold wB; norm_num
  have hr : |(wK : ℝ) / 2 ^ 131 * (1 + ((j : ℝ) / 128 + t) * hb sqCrP ((j : ℝ) / 128 + t)) -
      (c0 + c1 + t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))))| ≤ (wB : ℝ) / 2 ^ 456 := by
    by_cases hi : |t| ≤ 1 / 2 ^ 8
    · exact hE t hi (by rw [hw]; exact hw0) (by rw [hw]; exact hw1)
    have edge : ∀ c : ℤ, c ∈ rowTips j → |2 ^ 12 * t - c| ≤ 1 / 2 ^ 30 → _ :=
      fun c h1 h2 => rowEdge_spec hB0 (tips hj) h1 h2
    simp only [hval 0 (by norm_num), hval 1 (by norm_num), hval 2 (by norm_num), hval 3 (by norm_num),
      hval 4 (by norm_num), hval 5 (by norm_num), hval 6 (by norm_num), hval 7 (by norm_num)] at edge
    rcases le_total 0 t with s | s
    · rw [abs_of_nonneg s] at hi ht
      have hj' : j < 32 := by
        have : (j : ℝ) < 32 := by linarith only [hi, hw, hw1]
        exact_mod_cast this
      exact edge 16 (by unfold rowTips; simp [hj']) (by
        push_cast; rw [abs_le]; constructor <;> linarith only [hi, ht])
    · rw [abs_of_nonpos s] at hi ht
      have hj' : 0 < j := by
        have : (0 : ℝ) < j := by linarith only [hi, hw, hw0]
        exact_mod_cast this
      exact edge (-16) (by unfold rowTips; simp [hj']) (by
        push_cast; rw [abs_le]; constructor <;> linarith only [hi, ht])
  rw [hw] at hr
  have ha := sqCr_approx (z := z) (by rw [abs_of_pos hz0]; exact hz1)
  have hP := sqCrP_le hw0 hw1
  rw [sq] at ha
  set P := hb sqCrP (z * z)
  rw [abs_of_pos hz0] at ha
  have ha' : |Real.arcsin z / z - (1 + z * z * P)| ≤ 101 / 100 / 2 ^ 68 := by
    rw [show Real.arcsin z / z - (1 + z * z * P) = (Real.arcsin z - (z + z ^ 3 * P)) / z by
      field_simp, abs_div, abs_of_pos hz0, div_le_iff₀ hz0]
    exact ha
  have b1 : |1 + z * z * P| ≤ 2 := by
    have := abs_add_le 1 (z * z * P)
    have h2 := pm (abs_of_nonneg hw0).le hP
    rw [abs_one] at this
    linarith only [this, h2, hw1]
  have hk : |(wK : ℝ) / 2 ^ 131 - 1 / Real.pi| ≤ 1 / 2 ^ 100 := by
    have h : (wK : ℝ) / 2 ^ 131 = piQ := by unfold wK piQ; push_cast; norm_num
    rw [h]; exact piQ_near.trans (by norm_num)
  have e1 : |1 / Real.pi * (Real.arcsin z / z - (1 + z * z * P))| ≤ 1 / 3 * (101 / 100 / 2 ^ 68) := by
    refine pm ?_ ha'
    rw [abs_of_pos (by positivity), div_le_div_iff₀ Real.pi_pos (by norm_num)]
    linarith only [Real.pi_gt_three]
  have e2 := pm hk b1
  rw [show 1 / Real.pi * (Real.arcsin z / z) -
      (c0 + c1 + t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7)))))) =
    1 / Real.pi * (Real.arcsin z / z - (1 + z * z * P)) -
      ((wK : ℝ) / 2 ^ 131 - 1 / Real.pi) * (1 + z * z * P) + ((wK : ℝ) / 2 ^ 131 * (1 + z * z * P) -
        (c0 + c1 + t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))))) by ring]
  have k1 := abs_add_le (1 / Real.pi * (Real.arcsin z / z - (1 + z * z * P)) -
    ((wK : ℝ) / 2 ^ 131 - 1 / Real.pi) * (1 + z * z * P)) ((wK : ℝ) / 2 ^ 131 * (1 + z * z * P) -
        (c0 + c1 + t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7)))))))
  have k2 := abs_sub (1 / Real.pi * (Real.arcsin z / z - (1 + z * z * P)))
    (((wK : ℝ) / 2 ^ 131 - 1 / Real.pi) * (1 + z * z * P))
  have hB : (wB : ℝ) / 2 ^ 456 ≤ 96 / 1000 / 2 ^ 61 := by unfold wB; push_cast; norm_num
  linarith only [k1, k2, e1, e2, hr, hB]

end Mathri.Atanpi.F64.AnyMode
