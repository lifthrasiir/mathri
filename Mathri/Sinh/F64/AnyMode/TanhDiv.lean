/-
The quotient of the binary64 `tanh` program of every mode (`Mathri.Sinh.thaDiv`), every operation
within `2^-52·|v| + 2^-199` of its exact result `v` (`Mathri.Exp2.weakM`): for `dh ∈ [1/2, 1]`,
`nh ∈ [0, 1/2]` and low parts `|nl|, |dl| ≤ 2^-50`, `q0 + ql` is within `2^-94` of
`(nh + nl)/(dh + dl)` (`thaDiv_real`, as `p0`'s `Mathri.Sinh.thDiv_real` with twice the errors):
with `R = (nh + nl) - q0·(dh + dl)`, the quotient is `q0 + R/(dh + dl)`, `s = r + (nl - q0·dl)`
is `R` to `2^-98`, and `R/dh` differs from `R/(dh + dl)` by `R·dl/(dh·(dh + dl))`, below `2^-95`.
`fixDD(q0, ql)` then ends faithful (`thaDiv_spec`).
-/
module

public import Mathri.Sinh.F64.AnyMode.TanhFn
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The quotient on reals: each hypothesis is one operation in any mode. -/
theorem thaDiv_real {nh nl dh dl q0 rr mm k s2 ql : ℝ} (hdh1 : 1 / 2 ≤ dh) (hdh2 : dh ≤ 1)
    (hnh0 : 0 ≤ nh) (hnh1 : nh ≤ 1 / 2) (hnl : |nl| ≤ 1 / 2 ^ 50) (hdl : |dl| ≤ 1 / 2 ^ 50)
    (hq0 : |q0 - nh / dh| ≤ 1 / 4503599627370496 * |nh / dh| + 1 / 2 ^ 199)
    (hrr : |rr - (-q0 * dh + nh)| ≤ 1 / 4503599627370496 * |-q0 * dh + nh| + 1 / 2 ^ 199)
    (hm : |mm - q0 * dl| ≤ 1 / 4503599627370496 * |q0 * dl| + 1 / 2 ^ 199)
    (hk : |k - (nl - mm)| ≤ 1 / 4503599627370496 * |nl - mm| + 1 / 2 ^ 199)
    (hs2 : |s2 - (rr + k)| ≤ 1 / 4503599627370496 * |rr + k| + 1 / 2 ^ 199)
    (hql : |ql - s2 / dh| ≤ 1 / 4503599627370496 * |s2 / dh| + 1 / 2 ^ 199) :
    |q0 + ql - (nh + nl) / (dh + dl)| ≤ 1 / 2 ^ 94 ∧ |ql| ≤ 1 / 2 ^ 45 := by
  have hd0 : 0 < dh := by linarith only [hdh1]
  have hdl' := abs_le.1 hdl
  have hD : 1 / 4 ≤ dh + dl := by linarith only [hdh1, hdl'.1]
  set Q := nh / dh with hQd
  have hQ0 : 0 ≤ Q := div_nonneg hnh0 hd0.le
  have hQ1 : Q ≤ 1 := by rw [hQd, div_le_one hd0]; linarith only [hnh1, hdh1]
  have hQe : nh = Q * dh := by rw [hQd]; field_simp
  rw [abs_of_nonneg hQ0] at hq0
  have q' := abs_le.1 hq0
  have aq0 : |q0| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [q'.1, q'.2, hQ0, hQ1]
  -- `X = nh - q0·dh`
  have hX : |-q0 * dh + nh| ≤ 1 / 2 ^ 51 := by
    rw [hQe, show -q0 * dh + Q * dh = (Q - q0) * dh by ring, abs_mul, abs_of_pos hd0]
    have : |Q - q0| ≤ 1 / 2 ^ 51 := by
      rw [abs_le]; constructor <;> linarith only [q'.1, q'.2, hQ1]
    calc |Q - q0| * dh ≤ 1 / 2 ^ 51 * 1 := mul_le_mul this hdh2 hd0.le (by norm_num)
      _ = 1 / 2 ^ 51 := by ring
  have rr' := abs_le.1 hrr
  have hX' := abs_le.1 hX
  have aqdl : |q0 * dl| ≤ 2 * (1 / 2 ^ 50) := pm aq0 hdl
  have aqdl' := abs_le.1 aqdl
  have m' := abs_le.1 hm
  have hnl' := abs_le.1 hnl
  have anm : |nl - mm| ≤ 1 / 2 ^ 48 := by
    rw [abs_le]; constructor <;> linarith only [m'.1, m'.2, aqdl'.1, aqdl'.2, hnl'.1, hnl'.2, aqdl]
  have anm' := abs_le.1 anm
  have k' := abs_le.1 hk
  have ark : |rr + k| ≤ 1 / 2 ^ 47 := by
    rw [abs_le]; constructor <;>
      linarith only [rr'.1, rr'.2, hX'.1, hX'.2, hX, k'.1, k'.2, anm'.1, anm'.2, anm]
  have s2' := abs_le.1 hs2
  -- `R = X + (nl - q0·dl)`
  set R := -q0 * dh + nh + (nl - q0 * dl) with hRd
  have hsR : |s2 - R| ≤ 1 / 2 ^ 98 := by
    rw [abs_le]; constructor <;>
      linarith only [s2'.1, s2'.2, ark, rr'.1, rr'.2, hX, k'.1, k'.2, anm, m'.1, m'.2, aqdl]
  have aR : |R| ≤ 1 / 2 ^ 48 := by
    rw [abs_le]; constructor <;> linarith only [hX'.1, hX'.2, hnl'.1, hnl'.2, aqdl'.1, aqdl'.2]
  have hsR' := abs_le.1 hsR
  have aR' := abs_le.1 aR
  have as2 : |s2| ≤ 1 / 2 ^ 47 := by
    rw [abs_le]; constructor <;> linarith only [hsR'.1, hsR'.2, aR'.1, aR'.2]
  set S := s2 / dh with hSd
  have aS : |S| ≤ 1 / 2 ^ 46 := by
    rw [hSd, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    calc |s2| ≤ 1 / 2 ^ 47 := as2
      _ ≤ 1 / 2 ^ 46 * dh := by linarith only [hdh1]
  have ql' := abs_le.1 hql
  have aqS : |ql - S| ≤ 1 / 2 ^ 97 := by
    rw [abs_le]; constructor <;> linarith only [ql'.1, ql'.2, aS]
  have aqS' := abs_le.1 aqS
  have aS' := abs_le.1 aS
  -- the identity
  have key : q0 + ql - (nh + nl) / (dh + dl) =
      (ql - S) + (s2 - R) / dh + R * dl / (dh * (dh + dl)) := by
    rw [hSd, hRd]; field_simp; ring
  have t2 : |(s2 - R) / dh| ≤ 2 * (1 / 2 ^ 98) := by
    rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    calc |s2 - R| ≤ 1 / 2 ^ 98 := hsR
      _ ≤ 2 * (1 / 2 ^ 98) * dh := by linarith only [hdh1]
  have hP : 1 / 8 ≤ dh * (dh + dl) := by
    have := mul_le_mul hdh1 hD (by norm_num) hd0.le
    linarith only [this]
  have t3 : |R * dl / (dh * (dh + dl))| ≤ 8 * (1 / 2 ^ 48 * (1 / 2 ^ 50)) := by
    rw [abs_div, abs_of_pos (by linarith only [hP] : (0 : ℝ) < dh * (dh + dl)),
      div_le_iff₀ (by linarith only [hP])]
    have := pm aR hdl
    have h8 : 8 * (1 / 2 ^ 48 * (1 / 2 ^ 50)) * (1 / 8) ≤
        8 * (1 / 2 ^ 48 * (1 / 2 ^ 50)) * (dh * (dh + dl)) :=
      mul_le_mul_of_nonneg_left hP (by norm_num)
    linarith only [this, h8]
  refine ⟨?_, ?_⟩
  · rw [key]
    have := abs_add_three (ql - S) ((s2 - R) / dh) (R * dl / (dh * (dh + dl)))
    linarith only [this, aqS, t2, t3]
  · rw [abs_le]; constructor <;> linarith only [aqS'.1, aqS'.2, aS'.1, aS'.2]

set_option maxHeartbeats 1000000 in
/-- **The quotient ends faithful** in round-down, round-up and round-toward-zero, for
`(nh + nl)/(dh + dl)` within `2^-59` of `T ≥ 1/9`. -/
theorem thaDiv_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {nh nl dh dl : Binary64} (fnh : Fin64 nh) (fnl : Fin64 nl) (fdh : Fin64 dh)
    (fdl : Fin64 dl) (hdh1 : 1 / 2 ≤ val dh) (hdh2 : val dh ≤ 1) (hnh0 : 0 ≤ val nh)
    (hnh1 : val nh ≤ 1 / 2) (hnl : |val nl| ≤ 1 / 2 ^ 50) (hdl : |val dl| ≤ 1 / 2 ^ 50) {T : ℝ}
    (hT : |(val nh + val nl) / (val dh + val dl) - T| ≤ 1 / 2 ^ 59) (hT9 : 1 / 9 ≤ T) :
    Fin64 (thaDiv m nh nl dh dl) ∧ |val (thaDiv m nh nl dh dl) - T| ≤ ulp T := by
  have hd0 : 0 < val dh := by linarith only [hdh1]
  have ann : |val nh| ≤ 1 / 2 := by rw [abs_of_nonneg hnh0]; exact hnh1
  have adh : |val dh| ≤ 1 := by rw [abs_of_pos hd0]; exact hdh2
  have hQ : |val nh / val dh| ≤ 1 := by
    rw [abs_div, abs_of_pos hd0, div_le_one hd0]; linarith only [ann, hdh1]
  obtain ⟨fq, eq⟩ := divM_err m fnh fdh hd0.ne' (hQ.trans (by norm_num))
  set q0 := ExecFloat.Binary.div nh dh m
  have eq' := abs_le.1 (weakM eq)
  have hQ' := abs_le.1 hQ
  have aq : |val q0| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith only [eq'.1, eq'.2, hQ'.1, hQ'.2, hQ]
  have fnq := neg_fin fq
  have aq' : |val (-q0)| ≤ 2 := by rw [val_neg fq, abs_neg]; exact aq
  obtain ⟨fr, er, ar⟩ := rm_fma m fnq fdh fnh aq' adh ann (by norm_num)
  rw [val_neg fq] at er
  obtain ⟨fmm, emm, amm⟩ := rm_mul m fq fdl aq hdl (by norm_num)
  obtain ⟨fk, ek⟩ := subM_err m fnl fmm (by
    have := abs_sub (val nl) (val (ExecFloat.Binary.mul q0 dl m))
    linarith only [this, hnl, amm, show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have ak : |val (ExecFloat.Binary.sub nl (ExecFloat.Binary.mul q0 dl m) m)| ≤ 2 := by
    have h1 := abs_le_of_sub (weakM ek)
    have h2 := abs_sub (val nl) (val (ExecFloat.Binary.mul q0 dl m))
    have h3 := abs_nonneg (val nl - val (ExecFloat.Binary.mul q0 dl m))
    linarith only [h1, h2, h3, hnl, amm]
  obtain ⟨fs, es, as⟩ := rm_add m fr fk ar ak (by norm_num)
  obtain ⟨fql, eql⟩ := divM_err m fs fdh hd0.ne' (by
    rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    have : (2 : ℝ) * (2 * (2 * 2 * 1 + 1 / 2) + 1 + 1) + 1 ≤ 2 ^ (1023 : ℤ) * (1 / 2) := by
      norm_num
    have h2 := mul_le_mul_of_nonneg_left hdh1 (by positivity : (0 : ℝ) ≤ 2 ^ (1023 : ℤ))
    linarith only [as, this, h2])
  obtain ⟨key, aql⟩ := thaDiv_real hdh1 hdh2 hnh0 hnh1 hnl hdl (weakM eq) (weakM er) (weakM emm)
    (weakM ek) (weakM es) (weakM eql)
  have hq0 : 1 / 10 ≤ val q0 := by
    have k1 := abs_le.1 key
    have k2 := abs_le.1 hT
    have k3 := abs_le.1 aql
    linarith only [k1.1, k2.1, k3.2, hT9]
  have hq2 : val q0 ≤ 2 := (abs_le.1 aq).2
  have hqa : |val q0| = val q0 := abs_of_pos (by linarith only [hq0])
  unfold thaDiv
  dsimp only
  refine fixDD_faithful hm fq fql (by rw [hqa]; exact le_trans (by norm_num) hq0)
    (by rw [hqa]; exact hq2.trans (by norm_num)) (by rw [hqa]; linarith only [aql, hq0])
    (by rw [abs_of_pos (a := T) (by linarith only [hT9])]; exact le_trans (by norm_num) hT9) ?_
  rw [abs_of_pos (a := T) (by linarith only [hT9])]
  have := abs_sub_le (val q0 + val (ExecFloat.Binary.div (ExecFloat.Binary.add
    (ExecFloat.Binary.fma (-q0) dh nh m) (ExecFloat.Binary.sub nl
      (ExecFloat.Binary.mul q0 dl m) m) m) dh m)) ((val nh + val nl) / (val dh + val dl)) T
  linarith only [this, key, hT, hT9]

end Mathri.Sinh
