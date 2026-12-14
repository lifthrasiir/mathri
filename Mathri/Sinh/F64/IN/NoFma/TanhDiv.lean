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

/-- **The quotient without FMA keeps the pair's bounds.** -/
theorem nfRemIn_good : ThDivPairGood nfRem := by
  intro nh nl dh dl T ⟨fnh, fnl, fdh, fdl, hdh1, hdh2, hnh0, hnh1, anl, adl, hR, hT9⟩ _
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
  simp only [thDivPIn]
  refine ⟨fq, fql, ?_, by linarith only [aql, hT9]⟩
  have := abs_sub_le (val (nh / dh) + val ((nfRem nh dh (nh / dh) + (nl - nh / dh * dl)) / dh))
    ((val nh + val nl) / (val dh + val dl)) T
  linarith only [this, key, hR, hT9]

end Mathri.Sinh
