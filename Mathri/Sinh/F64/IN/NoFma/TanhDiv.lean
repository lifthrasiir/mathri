/-
The quotient of the binary64 `tanh_in`'s exp path without FMA: the pair `(q0, ql)` with the
remainder of the split product (`Mathri.Sinh.nfRem`), within `2^-68` of `N/D` (`nfThDiv_ops`), so
within `2^-57·T` of `T ≥ 1/9` (`nfRemIn_good`, as `Mathri.Sinh.nfThDivCRF_good`).
-/
module

public import Mathri.Sinh.F64.IN.FastThExp
public import Mathri.Sinh.F64.NoFma.Div
import Mathri.Exp2.F64.CR.Fast

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 Mathri.Sin Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The quotient without FMA and `zStepW` with constant width `2^-63`. -/
noncomputable def nfThDivIn (nh nl dh dl : Binary64) : Binary64 :=
  let q0 := nh / dh
  zStepW (d64 wE63) q0 ((nfRem nh dh q0 + (nl - q0 * dl)) / dh)

/-- **The quotient without FMA keeps `ThDivInGood`.** -/
theorem nfThDivIn_good : ThDivInGood nfThDivIn := by
  intro nh nl dh dl T ⟨fnh, fnl, fdh, fdl, hdh1, hdh2, hnh0, hnh1, anl, adl, hR, hT9⟩ hT1
  have hT : 0 < T := by linarith only [hT9]
  have hnh : 1 / 32 ≤ val nh := by
    have hd := abs_le.1 adl
    have hn := abs_le.1 anl
    have hD0 : 0 < val dh + val dl := by linarith only [hdh1, hd.1]
    have hR' := abs_le.1 hR
    have h1 : 1 / 9 - 1 / 2 ^ 61 ≤ (val nh + val nl) / (val dh + val dl) := by
      linarith only [hR'.1, hT9]
    rw [le_div_iff₀ hD0] at h1
    linarith only [h1, hdh1, hd.1, hn.2]
  obtain ⟨fq, -, -, fql, aql, key⟩ := nfThDiv_ops fnh fnl fdh fdl hdh1 hdh2 hnh hnh1 anl adl
  obtain ⟨fW, vW⟩ := wE63_spec
  have hy : |val (nh / dh) + val ((nfRem nh dh (nh / dh) + (nl - nh / dh * dl)) / dh) - T| ≤
      33 / 2 ^ 69 := by
    have := abs_sub_le (val (nh / dh) + val ((nfRem nh dh (nh / dh) + (nl - nh / dh * dl)) / dh))
      ((val nh + val nl) / (val dh + val dl)) T
    linarith only [this, key, hR]
  exact zStepW_ok fq fql fW (s := T) (B := 33 / 2 ^ 69)
    (by rw [abs_of_pos hT]; linarith only [hT9])
    (by rw [vW]; norm_num)
    hy
    (by rw [abs_of_pos hT]; linarith only [aql, hT9])
    (by rw [abs_of_pos hT]; linarith only [hT9])
    (by rw [abs_of_pos hT]; linarith only [hT1])

end Mathri.Sinh
