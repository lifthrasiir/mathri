/-
**The natural-logarithm body of `pow_p0` keeps `L64BodyOKS`** (`pfBody_ok`): with `κ = log 2`,
`(H + L)/log 2` within `2^-65·|w| + …` of `s0 + Ll + log2(z·R)`, so that the kernel around it
(`Mathri.Log2.l64KerB_specS`) gives `H + L` within `1.1·2^-65 + 2^-80` of `log x`, relatively.

    H + L - (log 2·(s0 + Ll) + log(z·R))
      = (Ah + Al - (s0·(LN2H + LN2L) + Ll·LN2H))       `pf_al`
      + s0·(LN2H + LN2L - log 2) + Ll·(LN2H - log 2)   the constants
      + (hi + e2 - (t2 - wh²/2))                       `pf_hi`
      + (lo - (wh³·pfPex wh + Al + e1 + zl·(1 - wh + wh²)))      `pf_lo`
      - (log(1 + wh + zl) - (wh - wh²/2 + wh³·pfPex wh + zl·(1 - wh + wh²)))   `pf_logz`
      + (L - (L1 + e2))                                the last rounding

with `t2 = Ah + wh - e1` (Fast2Sum) and `H + L1 = hi + lo` (Fast2Sum).
-/
module

public import Mathri.Pow.F64.P0.LnFn
public import Mathri.Log2.F64.Spec
import Mathri.Pow.F64.P0.LnOps
import Mathri.Pow.F64.P0.LnLo
import Mathri.Pow.F64.P0.LnSum
import Mathri.Log2.F64.Core
import Mathri.Real.Log2
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Pow.F64.Ln

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64BodyOKS l64CoreW l64_fmaTP)

set_option exponentiation.threshold 2000

set_option maxHeartbeats 2000000 in
/-- `pfBody_ok` on named intermediate results. -/
private theorem pf_core {z r s0 ll zl wh Ah Al t2 e1 hw hi e2 lo H L1 L : Binary64}
    (fz : Fin64 z) (fr : Fin64 r) (fs : Fin64 s0) (fl : Fin64 ll) (hz7 : 7 / 10 ≤ val z)
    (hz15 : val z ≤ 3 / 2) (hr0 : 0 < val r) (hnr : ∃ n : ℤ, val r = n / 2 ^ 28)
    (hwb : |val z * val r - 1| ≤ 1 / 256) (hsg : ∃ n : ℤ, val s0 = n * 2 ^ (-42 : ℤ))
    (hsb : |val s0| ≤ 1100) (hll : |val ll| ≤ 1 / 2 ^ 43)
    (hO : val s0 = 0 ∧ val r = 1 ∧ val ll = 0 ∨ 2 * |val z * val r - 1| + 1 / 2 ^ 40 ≤ |val s0|)
    (dzl : ExecFloat.Binary.fma z r (-(z * r)) = zl) (dwh : z * r - d64 wOne64 = wh)
    (dAh : s0 * d64 wLN2H = Ah)
    (dAl : ExecFloat.Binary.fma s0 (d64 wLN2H) (-Ah) + (s0 * d64 wLN2L + ll * d64 wLN2H) = Al)
    (dt2 : Ah + wh = t2) (de1 : (Ah - t2) + wh = e1) (dhw : d64 wMHalf * wh = hw)
    (dhi : ExecFloat.Binary.fma hw wh t2 = hi) (de2 : ExecFloat.Binary.fma hw wh (t2 - hi) = e2)
    (dlo : ExecFloat.Binary.fma (wh * (wh * wh)) (pfP wh (wh * wh))
      ((Al + e1) + ExecFloat.Binary.fma zl (wh * wh - wh) zl) = lo)
    (dH : hi + lo = H) (dL1 : (hi - H) + lo = L1) (dL : L1 + e2 = L) :
    Fin64 H ∧ Fin64 L ∧
      ∃ zl th : ℝ, |zl| ≤ 1 / 2 ^ 52 ∧ (val r = 1 → zl = 0) ∧
        |th| ≤ 29 / 20 * (|val z * val r - 1| + |zl|) + 1 / 2 ^ 200 ∧
        |(val H + val L) / Real.log 2 - (val s0 + val ll + Real.logb 2 (val z * val r))| ≤
          1 / 2 ^ 65 * |val z * val r - 1| + |zl| / 2 ^ 48 + |val s0 + th| / 2 ^ 96 +
            |val ll| / 2 ^ 48 + 1 / 2 ^ 188 ∧
        |val L / Real.log 2| ≤ 1 / 2 * |val s0 + th| / 2 ^ 50 + 1 / 2 ^ 50 * |val z * val r - 1| +
          1 / 2 ^ 49 * |zl| + 1 / 2 ^ 49 * |val ll| + 1 / 2 ^ 180 ∧
        (val z = 1 → val r = 1 → val s0 = 0 → val ll = 0 → val H = 0 ∧ val L = 0) := by
  have hκ : 6931 / 10000 ≤ Real.log 2 := Mathri.Real.log2_gt.le
  have hκ0 : 0 < Real.log 2 := by linarith only [hκ]
  have r0 := roundAt_of_onGrid onGrid_zero
  have hS := abs_nonneg (val s0)
  have hΛ := abs_nonneg (val ll)
  -- `s0` on its grid
  have hs0 : val s0 = 0 ∨ 1 / 2 ^ 42 ≤ |val s0| := by
    obtain ⟨n, hn⟩ := hsg
    rcases eq_or_ne n 0 with h | h
    · left; rw [hn, h]; simp
    · right
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      rw [hn, abs_mul, abs_of_pos (two_zpow_pos _), show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num]
      linarith only [mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 42)]
  -- `zr`, `zl`, `wh`
  obtain ⟨fzr, fzl, fwh, vzl, vzr, vwh, hzl, hwz, hwhb, hwh0, -⟩ :=
    l64CoreW (P := fun a b p => ExecFloat.Binary.fma a b (-p)) (zr := z * r)
      (zl := zl) (wh := wh)
      l64_fmaTP fz fr hz7 hz15 hr0 hnr hwb rfl dzl dwh
  have hzl1 : val r = 1 → val zl = 0 := by
    intro h1; rw [vzl, vzr, h1, mul_one, roundAt_of_onGrid (onGrid_val fz), sub_self]
  have hW := abs_nonneg (val wh)
  have hZ := abs_nonneg (val zl)
  -- `Ah`, `Al`
  obtain ⟨fAh, fAl, vAh, eAl, bAl, zAl⟩ := pf_al fs fl hsb hs0 hll dAh dAl
  have hq : (qLN2H : ℝ) = 6243314768165359 / 9007199254740992 := by unfold qLN2H; push_cast; ring
  have eAh := weaken_η (roundAt_err (val s0 * qLN2H))
  rw [← vAh, hq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6243314768165359 / 9007199254740992)]
    at eAh
  have hSq : |val s0 * (6243314768165359 / 9007199254740992)| =
      |val s0| * (6243314768165359 / 9007199254740992) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6243314768165359 / 9007199254740992)]
  have bAh : |val Ah| ≤ |val s0| * (6933 / 10000) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eAh; linarith only [this, hS, hSq]
  have lAh : |val s0| * (6931 / 10000) - 1 / 2 ^ 200 ≤ |val Ah| := by
    have := abs_sub_abs_le_abs_sub (val s0 * (6243314768165359 / 9007199254740992)) (val Ah)
    rw [abs_sub_comm (val s0 * (6243314768165359 / 9007199254740992)) (val Ah), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 6243314768165359 / 9007199254740992)] at this
    linarith only [this, eAh, hS]
  have hwW : |val wh| ≤ |val z * val r - 1| + |val zl| := by
    rw [show val wh = (val z * val r - 1) - val zl by linarith only [hwz]]; exact abs_sub _ _
  have hord' : val Ah = 0 ∨ 13 / 10 * |val wh| + 1 / 2 ^ 42 ≤ |val Ah| := by
    rcases hO with ⟨h0, -, hl0⟩ | h
    · left; exact (zAl h0 hl0).1
    · right; linarith only [lAh, h, hwW, hzl, abs_nonneg (val z * val r - 1)]
  -- `t2`, `e1`, `hi`, `e2`
  obtain ⟨ft2, fe1, fhw, fhi, fe2, ve1, et2, vhw, ehi, ehe, be2, hA0, hz0⟩ :=
    pf_hi fAh fwh (by linarith only [bAh, hsb]) hwhb hwh0 hord' dt2 de1 dhw dhi de2
  have hsq : val wh ^ 2 ≤ |val wh| / 255 := by
    rw [← sq_abs, sq]; have := mul_le_mul_of_nonneg_left hwhb hW; linarith only [this]
  have hAw : |val Ah + val wh| ≤ |val s0| * (6933 / 10000) + |val wh| + 1 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [bAh])
  have he1b : |val e1| ≤ |val Ah + val wh| / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [ve1, show val Ah + val wh - val t2 = -(val t2 - (val Ah + val wh)) by ring, abs_neg]
    exact et2
  -- `lo`
  obtain ⟨flo, elo, blo, zlo⟩ := pf_lo fwh fzl fAl fe1 hwhb hzl
    (by linarith only [bAl, hsb, hll]) (by linarith only [he1b, hAw, hsb, hwhb]) dlo
  -- `H` and `L1` by Fast2Sum
  have hQl : |val t2 - val wh ^ 2 / 2| ≥ |val t2| - |val wh| / 510 := by
    have := abs_sub_abs_le_abs_sub (val t2) (val wh ^ 2 / 2)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ val wh ^ 2 / 2)] at this
    linarith only [this, hsq]
  have hhil : |val hi| ≥ |val t2 - val wh ^ 2 / 2| * (1 - 1 / 2 ^ 53) - 1 / 2 ^ 200 := by
    have := abs_sub_abs_le_abs_sub (val t2 - val wh ^ 2 / 2) (val hi)
    rw [abs_sub_comm (val t2 - val wh ^ 2 / 2) (val hi)] at this; linarith only [this, ehi]
  have ht2l : |val t2| ≥ |val Ah + val wh| * (1 - 1 / 2 ^ 53) - 1 / 2 ^ 200 := by
    have := abs_sub_abs_le_abs_sub (val Ah + val wh) (val t2)
    rw [abs_sub_comm (val Ah + val wh) (val t2)] at this; linarith only [this, et2]
  have hQu : |val t2 - val wh ^ 2 / 2| ≤ |val s0| * (6934 / 10000) + |val wh| * (102 / 100) +
      1 / 2 ^ 190 := by
    have := abs_sub (val t2) (val wh ^ 2 / 2)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ val wh ^ 2 / 2)] at this
    have := abs_le_of_sub et2
    linarith only [this, ‹|val t2 - val wh ^ 2 / 2| ≤ _›, hsq, hAw, hS, hW]
  have hhiu : |val hi| ≤ |val s0| * (6935 / 10000) + |val wh| * (103 / 100) + 1 / 2 ^ 189 := by
    have := abs_le_of_sub ehi; linarith only [this, hQu, hS, hW]
  have hts : val hi = 0 ∨ (|val lo| ≤ |val hi| ∧ 1 / 2 ^ 1000 ≤ |val hi|) := by
    rcases hO with ⟨h0, hr1, hl0⟩ | h
    · obtain ⟨zA, zAl'⟩ := zAl h0 hl0
      have zz := hzl1 hr1
      obtain ⟨vt2', ve1'⟩ := hA0 zA
      rcases hwh0 with hw0 | hw0
      · left; exact (hz0 zA hw0).1
      · right
        rw [zz, zAl', ve1', abs_zero, add_zero, mul_zero, add_zero] at blo
        rw [vt2'] at hQl hhil
        constructor <;> linarith only [blo, hhil, hQl, hsq, hw0, hW]
    · right
      have h1 := abs_sub_abs_le_abs_sub (val Ah) (-val wh)
      rw [sub_neg_eq_add, abs_neg] at h1
      constructor <;> linarith only [blo, bAl, he1b, hAw, hhil, hQl, ht2l, h1, lAh, h, hwW, hzl, hll,
        hsb, hS, hW, hZ, abs_nonneg (val Al), abs_nonneg (val e1)]
  obtain ⟨fH, vH, fL1, vL1⟩ := pf_f2s fhi flo (by linarith only [hhiu, hsb, hwhb])
    (by linarith only [blo, bAl, he1b, hAw, hsb, hwhb, hzl, hll]) hts
  rw [dH] at fH vH fL1 vL1
  rw [dL1] at fL1 vL1
  -- `L`
  have eH := weaken_η (roundAt_err (val hi + val lo))
  rw [← vH] at eH
  have bL1 : |val L1| ≤ 1 := by
    rw [vL1, show val hi + val lo - val H = -(val H - (val hi + val lo)) by ring, abs_neg]
    have := abs_add_le (val hi) (val lo)
    linarith only [eH, this, hhiu, blo, bAl, he1b, hAw, hsb, hwhb, hzl, hll]
  obtain ⟨fLe, eL, -⟩ := rn_add fL1 fe2 (A := 1) (B := 1) bL1
    (by linarith only [be2, hQu, hsb, hwhb]) (by norm_num)
  have eL' := weaken_η eL
  have fL : Fin64 L := dL ▸ fLe
  rw [dL] at eL'
  -- the constants
  have hq1 : |val s0 * ((qLN2H : ℝ) + qLN2L - Real.log 2)| ≤ |val s0| / 2 ^ 110 := by
    have := abs_mul_le_right (x := val s0) ln2_hl; linarith only [this]
  have hqh : |val ll * ((qLN2H : ℝ) - Real.log 2)| ≤ |val ll| / 2 ^ 55 := by
    have h2 : |(qLN2H : ℝ) - Real.log 2| ≤ 1 / 2 ^ 55 := by
      have := ln2_hl
      have hL : (0 : ℝ) < qLN2L ∧ (qLN2L : ℝ) ≤ 1 / 2 ^ 55 - 1 / 2 ^ 110 := by
        unfold qLN2L; norm_num
      rw [abs_le] at this ⊢; constructor <;> linarith only [this.1, this.2, hL.1, hL.2]
    have := abs_mul_le_right (x := val ll) h2; linarith only [this]
  have PS := pf_sum (S := val s0) (Λ := val ll) (w := val wh) (ζ := val zl)
    (X := val z * val r - 1) (κ := Real.log 2) (H := val H) (L := val L) (L1 := val L1)
    (lg := val wh ^ 3 * pfPex (val wh) + val zl * (1 - val wh + val wh ^ 2))
    (q2 := (qLN2H : ℝ) + qLN2L) (q2h := qLN2H)
    hκ hwz hq1 hqh eAl bAl bAh ve1 et2 hsq ehi ehe be2
    (by
      rw [show val wh ^ 3 * pfPex (val wh) + val zl * (1 - val wh + val wh ^ 2) + val Al + val e1 =
        val wh ^ 3 * pfPex (val wh) + val Al + val e1 + val zl * (1 - val wh + val wh ^ 2) by ring]
      exact elo)
    blo (by linarith only [eH, abs_nonneg (val hi + val lo)]) vL1
    (by linarith only [eL', abs_nonneg (val L1 + val e2)])
    (by
      have := pf_logz hwhb hzl
      rw [show val wh - val wh ^ 2 / 2 + (val wh ^ 3 * pfPex (val wh) +
          val zl * (1 - val wh + val wh ^ 2)) = val wh - val wh ^ 2 / 2 +
          val wh ^ 3 * pfPex (val wh) + val zl * (1 - val wh + val wh ^ 2) by ring]
      exact this)
  rw [show 1 + (val z * val r - 1) = val z * val r by ring] at PS
  obtain ⟨PS1, PS2⟩ := PS
  refine ⟨fH, fL, val zl, 0, hzl, hzl1, by rw [abs_zero]; positivity, ?_, ?_, ?_⟩
  · rw [add_zero, ← Real.log_div_log,
      show (val H + val L) / Real.log 2 - (val s0 + val ll + Real.log (val z * val r) / Real.log 2) =
        (val H + val L - (Real.log 2 * (val s0 + val ll) + Real.log (val z * val r))) / Real.log 2 by
        field_simp,
      abs_div, abs_of_pos hκ0, div_le_iff₀ hκ0]
    linarith only [PS1]
  · rw [add_zero, abs_div, abs_of_pos hκ0, div_le_iff₀ hκ0]
    linarith only [PS2]
  · intro hz1 hr1 hs00 hll0
    obtain ⟨zA, zAl'⟩ := zAl hs00 hll0
    have zz := hzl1 hr1
    have zw : val wh = 0 := by rw [vwh, vzr, hz1, hr1, mul_one, roundAt_of_onGrid onGrid_one]; ring
    obtain ⟨-, ze1⟩ := hA0 zA
    obtain ⟨zhi, ze2⟩ := hz0 zA zw
    have zl0 := zlo zw zz zAl' ze1
    have zH : val H = 0 := by rw [vH, zhi, zl0, add_zero, r0]
    have zL1 : val L1 = 0 := by rw [vL1, zhi, zl0, zH]; ring
    exact ⟨zH, by rw [← dL, add_val fLe, zL1, ze2, add_zero, r0]⟩

set_option maxHeartbeats 1000000 in
/-- **The body keeps `L64BodyOKS`** with `κ = log 2`, `c = 2^-65`, `L = 2^-50`, and factors
`1/2`, `2^-49`, `2^-49` on `s0`, `zl` and `Ll`. -/
theorem pfBody_ok :
    L64BodyOKS true pfBody (Real.log 2) (1 / 2 ^ 65) (1 / 2 ^ 50) (1 / 2) (1 / 2 ^ 49)
      (1 / 2 ^ 49) := by
  intro z r s0 ll fz fr fs fl hz7 hz15 hr0 hnr hwb hsg hsb hll hord
  exact pf_core fz fr fs fl hz7 hz15 hr0 hnr hwb hsg hsb hll (hord rfl) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl

end Mathri.Pow.F64.Ln
