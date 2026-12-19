/-
The low part `lo` of the natural-logarithm body of `pow_p0` (`Mathri.Pow.F64.Ln.pfBody`):

    rr = RN(wh²),  r3 = RN(wh·rr),  p = pfP(wh, rr)
    lo = fma(r3, p, (Al + e1) + fma(zl, rr - wh, zl))

within `2^-67·|wh| + 2^-50·|zl| + 2^-51·(|Al| + |e1|)` of
`wh³·pfPex(wh) + Al + e1 + zl·(1 - wh + wh²)` (`pf_lo`).
-/
module

public import Mathri.Pow.F64.P0.LnPoly
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow.F64.Ln

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem abs_add6 (a b c d e f : ℝ) : |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  have h1 := abs_add_le (a + b + c + d + e) f
  have h2 := abs_add_le (a + b + c + d) e
  have h3 := abs_add4 a b c d
  linarith

/-- `|x·y| ≤ |x|·B` on `|y| ≤ B`. -/
theorem abs_mul_le_right {x y B : ℝ} (h : |y| ≤ B) : |x * y| ≤ |x| * B := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg x)

set_option maxHeartbeats 400000 in
/-- **The low part.** -/
private theorem pf_lo_raw {wh zl Al e1 : Binary64} (fw : Fin64 wh) (fz : Fin64 zl) (fA : Fin64 Al)
    (fe : Fin64 e1) (hwb : |val wh| ≤ 1 / 255) (hzb : |val zl| ≤ 1 / 2 ^ 52)
    (hAb : |val Al| ≤ 1 / 2 ^ 30) (heb : |val e1| ≤ 1 / 2 ^ 40) :
    Fin64 (ExecFloat.Binary.fma (wh * (wh * wh)) (pfP wh (wh * wh))
        ((Al + e1) + ExecFloat.Binary.fma zl (wh * wh - wh) zl)) ∧
      |val (ExecFloat.Binary.fma (wh * (wh * wh)) (pfP wh (wh * wh))
          ((Al + e1) + ExecFloat.Binary.fma zl (wh * wh - wh) zl)) -
        (val wh ^ 3 * pfPex (val wh) + val Al + val e1 + val zl * (1 - val wh + val wh ^ 2))| ≤
        |val wh| / 2 ^ 67 + |val zl| / 2 ^ 50 + (|val Al| + |val e1|) / 2 ^ 51 + 1 / 2 ^ 190 ∧
      |val (ExecFloat.Binary.fma (wh * (wh * wh)) (pfP wh (wh * wh))
          ((Al + e1) + ExecFloat.Binary.fma zl (wh * wh - wh) zl))| ≤
        |val wh| / 2 ^ 15 + 2 * |val zl| + 2 * (|val Al| + |val e1|) + 1 / 2 ^ 190 ∧
      (val wh = 0 → val zl = 0 → val Al = 0 → val e1 = 0 →
        val (ExecFloat.Binary.fma (wh * (wh * wh)) (pfP wh (wh * wh))
          ((Al + e1) + ExecFloat.Binary.fma zl (wh * wh - wh) zl)) = 0) := by
  have hW := abs_nonneg (val wh)
  have hZ := abs_nonneg (val zl)
  have hA := abs_nonneg (val Al)
  have hE := abs_nonneg (val e1)
  -- `rr`, `p`
  obtain ⟨frr, fp, ep, bp⟩ := pf_poly fw hwb
  obtain ⟨-, err, -⟩ := rn_mul fw fw hwb hwb (by norm_num)
  have err' := weaken_η err
  have hww : |val wh * val wh| ≤ |val wh| * (1 / 255) := abs_mul_le_right hwb
  have hrr : |val (wh * wh) - val wh * val wh| ≤ 1 / 2 ^ 68 := by linarith only [err', hww, hwb]
  have brr : |val (wh * wh)| ≤ 1 / 65000 := by
    have := abs_le_of_sub err'; linarith only [this, hww, hwb]
  -- `r3`
  obtain ⟨fr3, er3, -⟩ := rn_mul fw frr hwb brr (by norm_num)
  have er3' := weaken_η er3
  have hwr : |val wh * val (wh * wh)| ≤ |val wh| * (1 / 65000) := abs_mul_le_right brr
  have hr3x : |val (wh * (wh * wh)) - val wh * (val wh * val wh)| ≤ |val wh| * (1 / 2 ^ 67) + 1 / 2 ^ 200 := by
    have h1 : |val wh * val (wh * wh) - val wh * (val wh * val wh)| ≤ |val wh| * (1 / 2 ^ 68) := by
      rw [← mul_sub]; exact abs_mul_le_right hrr
    have := abs_sub_le (val (wh * (wh * wh))) (val wh * val (wh * wh)) (val wh * (val wh * val wh))
    linarith only [this, er3', hwr, h1, hW]
  have br3 : |val (wh * (wh * wh))| ≤ |val wh| * (1 / 64000) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub er3'; linarith only [this, hwr, hW]
  have hw3 : |val wh * (val wh * val wh)| ≤ |val wh| * (1 / 65025) :=
    abs_mul_le_right (by linarith only [hww, hwb])
  have hpx := err_mul hr3x ep hw3 bp
  have br3p : |val (wh * (wh * wh)) * val (pfP wh (wh * wh))| ≤
      (|val wh| * (1 / 64000) + 1 / 2 ^ 200) * (34 / 100) :=
    (abs_mul_le_right bp).trans (mul_le_mul_of_nonneg_right br3 (by norm_num))
  -- `m1`, `zt`
  obtain ⟨fm1, em1, -⟩ := rn_sub frr fw brr hwb (by norm_num)
  have em1' := weaken_η em1
  have hrw : |val (wh * wh) - val wh| ≤ 1 / 65000 + |val wh| := (abs_sub _ _).trans (by linarith only [brr])
  have bm1 : |val (wh * wh - wh)| ≤ 1 / 200 := by
    have := abs_le_of_sub em1'; linarith only [this, hrw, hwb]
  obtain ⟨fzt, ezt, -⟩ := rn_fma fz fm1 fz hzb bm1 hzb (by norm_num)
  have ezt' := weaken_η ezt
  have hzm : |val zl * val (wh * wh - wh)| ≤ |val zl| * (1 / 200) := abs_mul_le_right bm1
  have hzs : |val zl * val (wh * wh - wh) + val zl| ≤ |val zl| * (201 / 200) := by
    have := abs_add_le (val zl * val (wh * wh - wh)) (val zl); linarith only [this, hzm]
  have hzx : |val zl * val (wh * wh - wh) + val zl - val zl * (1 - val wh + val wh * val wh)| ≤ |val zl| * (1 / 2 ^ 59) := by
    have e : val zl * val (wh * wh - wh) + val zl - val zl * (1 - val wh + val wh * val wh) =
        val zl * ((val (wh * wh - wh) - (val (wh * wh) - val wh)) + (val (wh * wh) - val wh * val wh)) := by ring
    rw [e]; refine abs_mul_le_right ?_
    have := abs_add_le (val (wh * wh - wh) - (val (wh * wh) - val wh)) (val (wh * wh) - val wh * val wh)
    linarith only [this, em1', hrw, hrr, hwb]
  have bzt : |val (ExecFloat.Binary.fma zl (wh * wh - wh) zl)| ≤ |val zl| * (202 / 200) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub ezt'; linarith only [this, hzs, hZ]
  -- `ae`, `X`
  obtain ⟨fae, eae, -⟩ := rn_add fA fe hAb heb (by norm_num)
  have eae' := weaken_η eae
  have hae := abs_add_le (val Al) (val e1)
  have bae : |val (Al + e1)| ≤ (|val Al| + |val e1|) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eae'; linarith only [this, hae]
  obtain ⟨fX, eX, -⟩ := rn_add fae fzt (A := 1 / 2 ^ 28) (B := 1 / 2 ^ 50)
    (by linarith only [bae, hAb, heb]) (by linarith only [bzt, hzb]) (by norm_num)
  have eX' := weaken_η eX
  have hXs := abs_add_le (val (Al + e1)) (val (ExecFloat.Binary.fma zl (wh * wh - wh) zl))
  have bX : |val ((Al + e1) + ExecFloat.Binary.fma zl (wh * wh - wh) zl)| ≤
      ((|val Al| + |val e1|) * (1 + 1 / 2 ^ 53) + |val zl| * (202 / 200) + 2 / 2 ^ 200) *
        (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eX'; linarith only [this, hXs, bae, bzt]
  -- `lo`
  obtain ⟨flo, elo, -⟩ := rn_fma fr3 fp fX (A := 1 / 2 ^ 20) (B := 34 / 100) (C := 1 / 2 ^ 27)
    (by linarith only [br3, hwb]) bp (by linarith only [bX, hAb, heb, hzb, hA, hE, hZ]) (by norm_num)
  have elo' := weaken_η elo
  have hls := abs_add_le (val (wh * (wh * wh)) * val (pfP wh (wh * wh)))
    (val ((Al + e1) + ExecFloat.Binary.fma zl (wh * wh - wh) zl))
  refine ⟨flo, ?_, ?_, fun h0 hz0 hA0 he0 => ?_⟩
  · have e : val (ExecFloat.Binary.fma (wh * (wh * wh)) (pfP wh (wh * wh))
          ((Al + e1) + ExecFloat.Binary.fma zl (wh * wh - wh) zl)) -
        (val wh ^ 3 * pfPex (val wh) + val Al + val e1 + val zl * (1 - val wh + val wh ^ 2)) =
        (val (ExecFloat.Binary.fma (wh * (wh * wh)) (pfP wh (wh * wh))
            ((Al + e1) + ExecFloat.Binary.fma zl (wh * wh - wh) zl)) -
          (val (wh * (wh * wh)) * val (pfP wh (wh * wh)) +
            val ((Al + e1) + ExecFloat.Binary.fma zl (wh * wh - wh) zl))) +
        (val (wh * (wh * wh)) * val (pfP wh (wh * wh)) - val wh * (val wh * val wh) * pfPex (val wh)) +
        (val ((Al + e1) + ExecFloat.Binary.fma zl (wh * wh - wh) zl) -
          (val (Al + e1) + val (ExecFloat.Binary.fma zl (wh * wh - wh) zl))) +
        (val (Al + e1) - (val Al + val e1)) +
        (val (ExecFloat.Binary.fma zl (wh * wh - wh) zl) - (val zl * val (wh * wh - wh) + val zl)) +
        (val zl * val (wh * wh - wh) + val zl - val zl * (1 - val wh + val wh * val wh)) := by ring
    rw [e]
    refine (abs_add6 _ _ _ _ _ _).trans ?_
    linarith only [elo', hls, br3p, bX, hpx, eX', hXs, bae, bzt, eae', hae, ezt', hzs, hzx, hW, hZ,
      hA, hE]
  · have := abs_le_of_sub elo'
    linarith only [this, hls, br3p, bX, hW, hZ, hA, hE]
  · have r0 := roundAt_of_onGrid onGrid_zero
    have zr3 : val (wh * (wh * wh)) = 0 := by rw [mul_val fr3, h0, zero_mul, r0]
    have zzt : val (ExecFloat.Binary.fma zl (wh * wh - wh) zl) = 0 := by
      rw [fma_val fzt, hz0, zero_mul, add_zero, r0]
    have zae : val (Al + e1) = 0 := by rw [add_val fae, hA0, he0, add_zero, r0]
    have zX : val ((Al + e1) + ExecFloat.Binary.fma zl (wh * wh - wh) zl) = 0 := by
      rw [add_val fX, zae, zzt, add_zero, r0]
    rw [fma_val flo, zr3, zero_mul, zX, add_zero, r0]

/-- **The low part** on a named result. -/
theorem pf_lo {wh zl Al e1 lo : Binary64} (fw : Fin64 wh) (fz : Fin64 zl) (fA : Fin64 Al)
    (fe : Fin64 e1) (hwb : |val wh| ≤ 1 / 255) (hzb : |val zl| ≤ 1 / 2 ^ 52)
    (hAb : |val Al| ≤ 1 / 2 ^ 30) (heb : |val e1| ≤ 1 / 2 ^ 40)
    (dlo : ExecFloat.Binary.fma (wh * (wh * wh)) (pfP wh (wh * wh))
      ((Al + e1) + ExecFloat.Binary.fma zl (wh * wh - wh) zl) = lo) :
    Fin64 lo ∧
      |val lo - (val wh ^ 3 * pfPex (val wh) + val Al + val e1 + val zl * (1 - val wh + val wh ^ 2))| ≤
        |val wh| / 2 ^ 67 + |val zl| / 2 ^ 50 + (|val Al| + |val e1|) / 2 ^ 51 + 1 / 2 ^ 190 ∧
      |val lo| ≤ |val wh| / 2 ^ 15 + 2 * |val zl| + 2 * (|val Al| + |val e1|) + 1 / 2 ^ 190 ∧
      (val wh = 0 → val zl = 0 → val Al = 0 → val e1 = 0 → val lo = 0) := by
  subst dlo; exact pf_lo_raw fw fz fA fe hwb hzb hAb heb

end Mathri.Pow.F64.Ln
