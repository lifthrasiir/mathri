/-
The quotient of the binary64 `tanh`'s exp path (`Mathri.Sinh.thDivF`): for `dh ∈ [1/2, 1]`,
`nh ∈ [0, 1/2]` and low parts `|nl|, |dl| ≤ 2^-52`, `q0 + ql` is within `2^-95` of
`(nh + nl)/(dh + dl)` (`thDiv_real`): with `R = (nh + nl) - q0·(dh + dl)`, the quotient is
`q0 + R/(dh + dl)`, `s = r + (nl - q0·dl)` is `R` to `2^-100`, and `R/dh` differs from
`R/(dh + dl)` by `R·dl/(dh·(dh + dl))`, below `2^-98`. The last addition then rounds faithfully
(`thDiv_spec`).
-/
module

public import Mathri.Sinh.F64.TanhFn
public import Mathri.Sin.F64.Kernel
import Mathri.Atan.F32.Core
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 Mathri.Sin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The quotient on reals: each hypothesis is one operation. -/
theorem thDiv_real {nh nl dh dl q0 rr m k s2 ql : ℝ} (hdh1 : 1 / 2 ≤ dh) (hdh2 : dh ≤ 1)
    (hnh0 : 0 ≤ nh) (hnh1 : nh ≤ 1 / 2) (hnl : |nl| ≤ 1 / 2 ^ 52) (hdl : |dl| ≤ 1 / 2 ^ 52)
    (hq0 : |q0 - nh / dh| ≤ 1 / 9007199254740992 * |nh / dh| + 1 / 2 ^ 200)
    (hrr : |rr - (-q0 * dh + nh)| ≤ 1 / 9007199254740992 * |-q0 * dh + nh| + 1 / 2 ^ 200)
    (hm : |m - q0 * dl| ≤ 1 / 9007199254740992 * |q0 * dl| + 1 / 2 ^ 200)
    (hk : |k - (nl - m)| ≤ 1 / 9007199254740992 * |nl - m| + 1 / 2 ^ 200)
    (hs2 : |s2 - (rr + k)| ≤ 1 / 9007199254740992 * |rr + k| + 1 / 2 ^ 200)
    (hql : |ql - s2 / dh| ≤ 1 / 9007199254740992 * |s2 / dh| + 1 / 2 ^ 200) :
    |q0 + ql - (nh + nl) / (dh + dl)| ≤ 1 / 2 ^ 95 := by
  have hd0 : 0 < dh := by linarith only [hdh1]
  have hdl' := abs_le.1 hdl
  have hD : 1 / 4 ≤ dh + dl := by linarith only [hdh1, hdl'.1]
  have hD0 : 0 < dh + dl := by linarith only [hD]
  set Q := nh / dh with hQd
  have hQ0 : 0 ≤ Q := div_nonneg hnh0 hd0.le
  have hQ1 : Q ≤ 1 := by rw [hQd, div_le_one hd0]; linarith only [hnh1, hdh1]
  have hQe : nh = Q * dh := by rw [hQd]; field_simp
  rw [abs_of_nonneg hQ0] at hq0
  have q' := abs_le.1 hq0
  have aq0 : |q0| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [q'.1, q'.2, hQ0, hQ1]
  -- `X = nh - q0·dh`
  have hX : |-q0 * dh + nh| ≤ 1 / 2 ^ 52 := by
    rw [hQe, show -q0 * dh + Q * dh = (Q - q0) * dh by ring, abs_mul, abs_of_pos hd0]
    have : |Q - q0| ≤ 1 / 2 ^ 52 := by
      rw [abs_le]; constructor <;> linarith only [q'.1, q'.2, hQ1]
    calc |Q - q0| * dh ≤ 1 / 2 ^ 52 * 1 := mul_le_mul this hdh2 hd0.le (by norm_num)
      _ = 1 / 2 ^ 52 := by ring
  have rr' := abs_le.1 hrr
  have hX' := abs_le.1 hX
  have aqdl : |q0 * dl| ≤ 2 * (1 / 2 ^ 52) := pm aq0 hdl
  have aqdl' := abs_le.1 aqdl
  have m' := abs_le.1 hm
  have hnl' := abs_le.1 hnl
  have anm : |nl - m| ≤ 1 / 2 ^ 50 := by
    rw [abs_le]; constructor <;> linarith only [m'.1, m'.2, aqdl'.1, aqdl'.2, hnl'.1, hnl'.2, aqdl]
  have anm' := abs_le.1 anm
  have k' := abs_le.1 hk
  have ark : |rr + k| ≤ 1 / 2 ^ 49 := by
    rw [abs_le]; constructor <;>
      linarith only [rr'.1, rr'.2, hX'.1, hX'.2, hX, k'.1, k'.2, anm'.1, anm'.2, anm]
  have s2' := abs_le.1 hs2
  -- `R = X + (nl - q0·dl)`
  set R := -q0 * dh + nh + (nl - q0 * dl) with hRd
  have hsR : |s2 - R| ≤ 1 / 2 ^ 100 := by
    rw [abs_le]; constructor <;>
      linarith only [s2'.1, s2'.2, ark, rr'.1, rr'.2, hX, k'.1, k'.2, anm, m'.1, m'.2, aqdl]
  have aR : |R| ≤ 1 / 2 ^ 49 := by
    rw [abs_le]; constructor <;> linarith only [hX'.1, hX'.2, hnl'.1, hnl'.2, aqdl'.1, aqdl'.2]
  have hsR' := abs_le.1 hsR
  have aR' := abs_le.1 aR
  have as2 : |s2| ≤ 1 / 2 ^ 48 := by
    rw [abs_le]; constructor <;> linarith only [hsR'.1, hsR'.2, aR'.1, aR'.2]
  set S := s2 / dh with hSd
  have aS : |S| ≤ 1 / 2 ^ 47 := by
    rw [hSd, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    calc |s2| ≤ 1 / 2 ^ 48 := as2
      _ ≤ 1 / 2 ^ 47 * dh := by linarith only [hdh1]
  have ql' := abs_le.1 hql
  have aqS : |ql - S| ≤ 1 / 2 ^ 99 := by
    rw [abs_le]; constructor <;> linarith only [ql'.1, ql'.2, aS]
  -- the identity
  have key : q0 + ql - (nh + nl) / (dh + dl) =
      (ql - S) + (s2 - R) / dh + R * dl / (dh * (dh + dl)) := by
    rw [hSd, hRd]; field_simp; ring
  have t2 : |(s2 - R) / dh| ≤ 2 * (1 / 2 ^ 100) := by
    rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    calc |s2 - R| ≤ 1 / 2 ^ 100 := hsR
      _ ≤ 2 * (1 / 2 ^ 100) * dh := by linarith only [hdh1]
  have hP : 1 / 8 ≤ dh * (dh + dl) := by nlinarith only [hdh1, hD]
  have t3 : |R * dl / (dh * (dh + dl))| ≤ 8 * (1 / 2 ^ 49 * (1 / 2 ^ 52)) := by
    rw [abs_div, abs_of_pos (by linarith only [hP] : (0 : ℝ) < dh * (dh + dl)),
      div_le_iff₀ (by linarith only [hP])]
    have := pm aR hdl
    have h0 : (0 : ℝ) ≤ 1 / 2 ^ 49 * (1 / 2 ^ 52) := by norm_num
    calc |R * dl| ≤ 1 / 2 ^ 49 * (1 / 2 ^ 52) := this
      _ ≤ 8 * (1 / 2 ^ 49 * (1 / 2 ^ 52)) * (dh * (dh + dl)) := by nlinarith only [hP, h0]
  rw [key]
  have := abs_add_three (ql - S) ((s2 - R) / dh) (R * dl / (dh * (dh + dl)))
  linarith only [this, aqS, t2, t3]

/-- **The quotient rounds faithfully**: for `(nh + nl)/(dh + dl)` within `B` of `T`, with
`B + 2^-95` below half an ulp of `T`. -/
theorem thDiv_spec {nh nl dh dl : Binary64} (fnh : Fin64 nh) (fnl : Fin64 nl) (fdh : Fin64 dh)
    (fdl : Fin64 dl) (hdh1 : 1 / 2 ≤ val dh) (hdh2 : val dh ≤ 1) (hnh0 : 0 ≤ val nh)
    (hnh1 : val nh ≤ 1 / 2) (hnl : |val nl| ≤ 1 / 2 ^ 52) (hdl : |val dl| ≤ 1 / 2 ^ 52) {T B : ℝ}
    (hT : |(val nh + val nl) / (val dh + val dl) - T| ≤ B) (hB : B + 1 / 2 ^ 95 ≤ ulp T / 2) :
    Fin64 (thDivF nh nl dh dl) ∧ |val (thDivF nh nl dh dl) - T| ≤ ulp T := by
  have ann : |val nh| ≤ 1 / 2 := by rw [abs_of_nonneg hnh0]; exact hnh1
  have adh : |val dh| ≤ 1 := by rw [abs_of_pos (by linarith only [hdh1])]; exact hdh2
  obtain ⟨fq, eq, aq⟩ := Mathri.F64.rn_div fnh fdh ann hdh1 (by norm_num)
  have fnq := neg_fin fq
  have aq3 : |val (-(nh / dh))| ≤ 3 := by rw [val_neg fq, abs_neg]; linarith only [aq]
  obtain ⟨fr, er, ar⟩ := rn_fma fnq fdh fnh aq3 adh ann (by norm_num)
  obtain ⟨fm, em, am⟩ := rn_mul fq fdl aq hdl (by norm_num)
  obtain ⟨fk, ek, ak⟩ := rn_sub fnl fm hnl am (by norm_num)
  obtain ⟨fs, es, as2⟩ := rn_add fr fk ar ak (by norm_num)
  obtain ⟨fql, eql, aql⟩ := Mathri.F64.rn_div fs fdh as2 hdh1 (by norm_num)
  obtain ⟨fy, -, -⟩ := rn_add fq fql aq aql (by norm_num)
  rw [val_neg fq] at er
  have key := thDiv_real hdh1 hdh2 hnh0 hnh1 hnl hdl (weaken_η eq) (weaken_η er) (weaken_η em)
    (weaken_η ek) (weaken_η es) (weaken_η eql)
  refine ⟨fy, ?_⟩
  simp only [thDivF]
  rw [add_val fy]
  apply faithful
  have := abs_sub_le (val (nh / dh) + val ((ExecFloat.Binary.fma (-(nh / dh)) dh nh +
      (nl - nh / dh * dl)) / dh)) ((val nh + val nl) / (val dh + val dl)) T
  linarith only [this, key, hT, hB]

end Mathri.Sinh
