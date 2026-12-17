/-
The quotient of the binary64 `tanh`'s exp path without FMA (`Mathri.Sinh.nfThDivF`): `p0`'s
(`Mathri.Sinh.thDivF`) with the remainder `r = nh - q0·dh` from the split product
(`Mathri.NoFma.nf_prod2`) in place of `fma(-q0, dh, nh)`:

    q0 = nh/dh
    p  = hi(q0, 27)·hi(dh, 26)                                   exact
    pe = hi(q0, 27)·(dh - hi(dh, 26)) + (q0 - hi(q0, 27))·dh     q0·dh - p to 2^-72
    r  = (nh - p) - pe
    y  = q0 + (r + (nl - q0·dl))/dh

`nh - p` is below `2^-22`, so its rounding costs under `2^-74`; `r` is the remainder to `2^-71`
and `q0 + ql` within `2^-68` of `(nh + nl)/(dh + dl)` (`nfThDiv_real`), far inside the margin of
both the faithful path (`T ≥ 1/9`, `N/D` within `2^-61` of `T`: `nfThDivF_good`) and Ziv's test of
`cr` (`2^-57·T`: `nfThDivCRF_good`).
-/
module

public import Mathri.Sinh.F64.CR.TanhFastExp
public import Mathri.F64.Split
import Mathri.Exp2.F64.CR.Fast
import Mathri.Sinh.F64.CR.TanhZiv

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 Mathri.Sin Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The remainder `nh - q0·dh` without FMA. -/
def nfRem (nh dh q0 : Binary64) : Binary64 :=
  (nh - hi q0 27 * hi dh 26) - (hi q0 27 * (dh - hi dh 26) + (q0 - hi q0 27) * dh)

/-- The quotient `(nh + nl)/(dh + dl)` without FMA. -/
def nfThDivF (nh nl dh dl : Binary64) : Binary64 :=
  let q0 := nh / dh
  q0 + (nfRem nh dh q0 + (nl - q0 * dl)) / dh

/-- The quotient as the pair `(q0, ql)`, then Ziv's test with constant width `2^-63`; on failure,
the accurate path on `w`. -/
def nfThDivCRF (acc : BitVec 64 → Binary64) (w : BitVec 64) (nh nl dh dl : Binary64) :
    Binary64 :=
  let q0 := nh / dh
  zivEF id acc w q0 ((nfRem nh dh q0 + (nl - q0 * dl)) / dh) (d64 wE63)

/-- The quotient on reals without FMA: each hypothesis is one operation, `p + pe` the split
product. -/
theorem nfThDiv_real {nh nl dh dl q0 p pe a1 rr m k s2 ql : ℝ} (hdh1 : 1 / 2 ≤ dh)
    (hdh2 : dh ≤ 1) (hnh0 : 0 ≤ nh) (hnh1 : nh ≤ 1 / 2) (hnl : |nl| ≤ 1 / 2 ^ 52)
    (hdl : |dl| ≤ 1 / 2 ^ 52)
    (hq0 : |q0 - nh / dh| ≤ 1 / 9007199254740992 * |nh / dh| + 1 / 2 ^ 200)
    (hp : |q0 * dh - p| ≤ 1 / 2 ^ 23 * (|q0| * |dh|))
    (hpe : |pe - (q0 * dh - p)| ≤ 1 / 2 ^ 73 * (|q0| * |dh|) + 1 / 2 ^ 190)
    (ha1 : |a1 - (nh - p)| ≤ 1 / 9007199254740992 * |nh - p| + 1 / 2 ^ 200)
    (hrr : |rr - (a1 - pe)| ≤ 1 / 9007199254740992 * |a1 - pe| + 1 / 2 ^ 200)
    (hm : |m - q0 * dl| ≤ 1 / 9007199254740992 * |q0 * dl| + 1 / 2 ^ 200)
    (hk : |k - (nl - m)| ≤ 1 / 9007199254740992 * |nl - m| + 1 / 2 ^ 200)
    (hs2 : |s2 - (rr + k)| ≤ 1 / 9007199254740992 * |rr + k| + 1 / 2 ^ 200)
    (hql : |ql - s2 / dh| ≤ 1 / 9007199254740992 * |s2 / dh| + 1 / 2 ^ 200) :
    |q0 + ql - (nh + nl) / (dh + dl)| ≤ 1 / 2 ^ 68 ∧ |ql| ≤ 1 / 2 ^ 46 := by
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
  set X := nh - q0 * dh with hXd
  have hX : |X| ≤ 1 / 2 ^ 52 := by
    rw [hXd, hQe, show Q * dh - q0 * dh = (Q - q0) * dh by ring, abs_mul, abs_of_pos hd0]
    have : |Q - q0| ≤ 1 / 2 ^ 52 := by
      rw [abs_le]; constructor <;> linarith only [q'.1, q'.2, hQ1]
    calc |Q - q0| * dh ≤ 1 / 2 ^ 52 * 1 := mul_le_mul this hdh2 hd0.le (by norm_num)
      _ = 1 / 2 ^ 52 := by ring
  have hX' := abs_le.1 hX
  -- the split product
  have hqd : |q0| * |dh| ≤ 2 := by
    rw [abs_of_pos hd0]
    calc |q0| * dh ≤ 2 * 1 := mul_le_mul aq0 hdh2 hd0.le (by norm_num)
      _ = 2 := by ring
  have hqd0 : 0 ≤ |q0| * |dh| := by positivity
  have hp' := abs_le.1 hp
  have hpe' := abs_le.1 hpe
  have anp : |nh - p| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 22 := by
    rw [abs_le]; constructor <;> linarith only [hX'.1, hX'.2, hp'.1, hp'.2, hqd]
  have a1' := abs_le.1 ha1
  have hn1 : |a1 - pe - X| ≤ 1 / 2 ^ 71 - 1 / 2 ^ 100 := by
    rw [abs_le]; constructor <;>
      linarith only [a1'.1, a1'.2, anp, hpe'.1, hpe'.2, hqd, hqd0, abs_nonneg (nh - p)]
  have hn1' := abs_le.1 hn1
  have aape : |a1 - pe| ≤ 1 / 2 ^ 51 := by
    rw [abs_le]; constructor <;> linarith only [hn1'.1, hn1'.2, hX'.1, hX'.2]
  have rr' := abs_le.1 hrr
  have hrX : |rr - X| ≤ 1 / 2 ^ 71 := by
    rw [abs_le]; constructor <;> linarith only [rr'.1, rr'.2, aape, hn1'.1, hn1'.2]
  have hrX' := abs_le.1 hrX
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
      linarith only [hrX'.1, hrX'.2, hX'.1, hX'.2, k'.1, k'.2, anm'.1, anm'.2, anm]
  have s2' := abs_le.1 hs2
  -- `R = X + (nl - q0·dl)`
  set R := X + (nl - q0 * dl) with hRd
  have hsR : |s2 - R| ≤ 1 / 2 ^ 70 := by
    rw [abs_le]; constructor <;>
      linarith only [s2'.1, s2'.2, ark, hrX'.1, hrX'.2, k'.1, k'.2, anm, m'.1, m'.2, aqdl]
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
    rw [hSd, hRd, hXd]; field_simp; ring
  have t2 : |(s2 - R) / dh| ≤ 2 * (1 / 2 ^ 70) := by
    rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    calc |s2 - R| ≤ 1 / 2 ^ 70 := hsR
      _ ≤ 2 * (1 / 2 ^ 70) * dh := by linarith only [hdh1]
  have hP : 1 / 8 ≤ dh * (dh + dl) := by nlinarith only [hdh1, hD]
  have t3 : |R * dl / (dh * (dh + dl))| ≤ 8 * (1 / 2 ^ 49 * (1 / 2 ^ 52)) := by
    rw [abs_div, abs_of_pos (by linarith only [hP] : (0 : ℝ) < dh * (dh + dl)),
      div_le_iff₀ (by linarith only [hP])]
    have := pm aR hdl
    have h0 : (0 : ℝ) ≤ 1 / 2 ^ 49 * (1 / 2 ^ 52) := by norm_num
    calc |R * dl| ≤ 1 / 2 ^ 49 * (1 / 2 ^ 52) := this
      _ ≤ 8 * (1 / 2 ^ 49 * (1 / 2 ^ 52)) * (dh * (dh + dl)) := by nlinarith only [hP, h0]
  refine ⟨?_, ?_⟩
  · rw [key]
    have := abs_add_three (ql - S) ((s2 - R) / dh) (R * dl / (dh * (dh + dl)))
    linarith only [this, aqS, t2, t3]
  · have := abs_sub_abs_le_abs_sub ql S
    linarith only [this, aqS, aS]

/-- The operations of the quotient: each rounding, and the bounds of the pair. -/
theorem nfThDiv_ops {nh nl dh dl : Binary64} (fnh : Fin64 nh) (fnl : Fin64 nl) (fdh : Fin64 dh)
    (fdl : Fin64 dl) (hdh1 : 1 / 2 ≤ val dh) (hdh2 : val dh ≤ 1) (hnh0 : 1 / 32 ≤ val nh)
    (hnh1 : val nh ≤ 1 / 2) (hnl : |val nl| ≤ 1 / 2 ^ 52) (hdl : |val dl| ≤ 1 / 2 ^ 52) :
    Fin64 (nh / dh) ∧ |val (nh / dh)| ≤ 3 ∧
      |val (nh / dh) - val nh / val dh| ≤ 1 / 9007199254740992 * |val nh / val dh| + 1 / 2 ^ 200 ∧
      Fin64 ((nfRem nh dh (nh / dh) + (nl - nh / dh * dl)) / dh) ∧
      |val ((nfRem nh dh (nh / dh) + (nl - nh / dh * dl)) / dh)| ≤ 1 / 2 ^ 46 ∧
      |val (nh / dh) + val ((nfRem nh dh (nh / dh) + (nl - nh / dh * dl)) / dh) -
        (val nh + val nl) / (val dh + val dl)| ≤ 1 / 2 ^ 68 := by
  simp only [nfRem]
  have ann : |val nh| ≤ 1 / 2 := by rw [abs_of_nonneg (by linarith only [hnh0])]; exact hnh1
  have adh : |val dh| ≤ 1 := by rw [abs_of_pos (by linarith only [hdh1])]; exact hdh2
  obtain ⟨fq, eq, aq⟩ := Mathri.F64.rn_div fnh fdh ann hdh1 (by norm_num)
  have eq' := weaken_η eq
  -- `q0 ≥ 1/64`: `nh/dh ≥ 1/32`
  have hd0 : 0 < val dh := by linarith only [hdh1]
  have hQ : 1 / 32 ≤ val nh / val dh := by
    rw [le_div_iff₀ hd0]; nlinarith only [hnh0, hdh2, hd0]
  have hQ1 : val nh / val dh ≤ 1 := by rw [div_le_one hd0]; linarith only [hnh1, hdh1]
  have q' := abs_le.1 eq'
  rw [abs_of_nonneg (by linarith only [hQ])] at q'
  have hq1 : 1 / 2 ^ 64 ≤ |val (nh / dh)| := by
    have : 1 / 64 ≤ val (nh / dh) := by linarith only [q'.1, hQ, hQ1]
    rw [abs_of_pos (by linarith only [this])]; linarith only [this]
  have hq2 : |val (nh / dh)| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith only [q'.1, q'.2, hQ, hQ1]
  obtain ⟨fp, fpe, hp, hpe⟩ := nf_prod2 fq fdh hq1 hq2
    (Or.inr (by rw [abs_of_pos hd0]; linarith only [hdh1])) (by linarith only [adh])
  -- the roundings
  have hqd : |val (nh / dh)| * |val dh| ≤ 2 := by
    calc |val (nh / dh)| * |val dh| ≤ 2 * 1 := mul_le_mul hq2 adh (abs_nonneg _) (by norm_num)
      _ = 2 := by ring
  have hp' := abs_le.1 hp
  have ap : |val (hi (nh / dh) 27 * hi dh 26)| ≤ 3 := by
    have := abs_le.1 (pm hq2 adh)
    rw [abs_le]; constructor <;> linarith only [hp'.1, hp'.2, hqd, this.1, this.2]
  have hpe' := abs_le.1 hpe
  have ape : |val (hi (nh / dh) 27 * (dh - hi dh 26) + (nh / dh - hi (nh / dh) 27) * dh)| ≤ 1 := by
    have := abs_nonneg (val (nh / dh) * val dh - val (hi (nh / dh) 27 * hi dh 26))
    rw [abs_le]; constructor <;> linarith only [hp'.1, hp'.2, hpe'.1, hpe'.2, hqd, this]
  obtain ⟨fa1, ea1, aa1⟩ := rn_sub fnh fp ann ap (by norm_num)
  obtain ⟨fr, er, ar⟩ := rn_sub fa1 fpe aa1 ape (by norm_num)
  obtain ⟨fm, em, am⟩ := rn_mul fq fdl hq2 hdl (by norm_num)
  obtain ⟨fk, ek, ak⟩ := rn_sub fnl fm hnl am (by norm_num)
  obtain ⟨fs, es, as2⟩ := rn_add fr fk ar ak (by norm_num)
  obtain ⟨fql, eql, aql⟩ := Mathri.F64.rn_div fs fdh as2 hdh1 (by norm_num)
  have key := nfThDiv_real hdh1 hdh2 (by linarith only [hnh0]) hnh1 hnl hdl eq' hp hpe
    (weaken_η ea1) (weaken_η er) (weaken_η em) (weaken_η ek) (weaken_η es) (weaken_η eql)
  exact ⟨fq, by linarith only [hq2], eq', fql, key.2, key.1⟩

/-- **The quotient without FMA keeps `p0`'s promise** (`ThDivGood`). -/
theorem nfThDivF_good : ThDivGood nfThDivF := by
  intro nh nl dh dl T ⟨fnh, fnl, fdh, fdl, hdh1, hdh2, hnh0, hnh1, anl, adl, hR, hT9⟩
  have hnh : 1 / 32 ≤ val nh := by
    have hd := abs_le.1 adl
    have hn := abs_le.1 anl
    have hD0 : 0 < val dh + val dl := by linarith only [hdh1, hd.1]
    have hR' := abs_le.1 hR
    have h1 : 1 / 9 - 1 / 2 ^ 61 ≤ (val nh + val nl) / (val dh + val dl) := by
      linarith only [hR'.1, hT9]
    rw [le_div_iff₀ hD0] at h1
    linarith only [h1, hdh1, hd.1, hn.2]
  obtain ⟨fq, aq, -, fql, aql, key⟩ := nfThDiv_ops fnh fnl fdh fdl hdh1 hdh2 hnh hnh1 anl adl
  obtain ⟨fy, -, -⟩ := rn_add fq fql aq aql (by norm_num)
  refine ⟨fy, ?_⟩
  simp only [nfThDivF]
  rw [add_val fy]
  apply faithful
  have hu := ulp_ge T
  rw [abs_of_pos (by linarith only [hT9]), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have := abs_sub_le (val (nh / dh) + val ((nfRem nh dh (nh / dh) + (nl - nh / dh * dl)) / dh))
    ((val nh + val nl) / (val dh + val dl)) T
  linarith only [this, key, hR, hu, hT9]

/-- **The quotient's fast path without FMA keeps `cr`'s promise** (`ThDivCRGood`). -/
theorem nfThDivCRF_good : ThDivCRGood nfThDivCRF := by
  intro acc w nh nl dh dl T ⟨fnh, fnl, fdh, fdl, hdh1, hdh2, hnh0, hnh1, anl, adl, hR, hT9⟩ _
  have hnh : 1 / 32 ≤ val nh := by
    have hd := abs_le.1 adl
    have hn := abs_le.1 anl
    have hD0 : 0 < val dh + val dl := by linarith only [hdh1, hd.1]
    have hR' := abs_le.1 hR
    have h1 : 1 / 9 - 1 / 2 ^ 61 ≤ (val nh + val nl) / (val dh + val dl) := by
      linarith only [hR'.1, hT9]
    rw [le_div_iff₀ hD0] at h1
    linarith only [h1, hdh1, hd.1, hn.2]
  obtain ⟨fq, aq, -, fql, aql, key⟩ := nfThDiv_ops fnh fnl fdh fdl hdh1 hdh2 hnh hnh1 anl adl
  unfold nfThDivCRF zivEF
  simp only
  split_ifs with hb
  · exact Or.inl rfl
  right
  obtain ⟨fE, vE⟩ := wE63_spec
  have hy : |val (nh / dh) + val ((nfRem nh dh (nh / dh) + (nl - nh / dh * dl)) / dh) - T| ≤
      33 / 2 ^ 69 := by
    have := abs_sub_le (val (nh / dh) + val ((nfRem nh dh (nh / dh) + (nl - nh / dh * dl)) / dh))
      ((val nh + val nl) / (val dh + val dl)) T
    linarith only [this, key, hR]
  exact ziv_e fq fql fE hy (by rw [vE]; norm_num) (by rw [vE]; norm_num)
    (aql.trans (by norm_num)) (aq.trans (by norm_num))
    (by rw [vE]; linarith only [aql]) (by rw [eq_of_xor hb])

end Mathri.Sinh
