/-
**Ziv's test of `pow_cr`'s fast path** (`Mathri.Pow.F64.LnCR.pzE`): on `|th| < 1012`, with `th + tl`
within `1.11·2^-65·|X| + 2^-150` of `X` and `|tl| ≤ 1.04·2^-47·|X| + 2^-150` (`pzT_spec`), when the
two roundings `lo` and `hi` agree, `lo = RN(2^X)`, at least `2^-1014` (`pzE_spec`).

The two `q`s straddle `2^X/t - 1` (`pz_q`), so `t·(1 + q)` straddles `2^X`, and rounding is
monotone.
-/
module

public import Mathri.Pow.F64.CR.LnFn
public import Mathri.Exp2.F64.P0.Kernel
import Mathri.Pow.F64.CR.LnQ
import Mathri.Pow.F64.CR.LnTay
import Mathri.Pow.F64.P0.LnExp
import Mathri.Exp2.F64.P1.Red
import Mathri.Real.Exp2
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Abs
import Mathri.F64.Scale
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow.F64.LnCR

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Ln
open Mathri.Exp2 (E64Words P0FastInst p0T_spec p1_red tabW wSH44)

set_option exponentiation.threshold 2000

private theorem big100 : (2 : ℝ) ^ 100 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem r_fma {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h : |val a * val b + val c| ≤ 2 ^ 100) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
        1 / 9007199254740992 * |val a * val b + val c| + 1 / 2 ^ 200 := by
  have f := fma_fin ha hb hc (h.trans big100)
  exact ⟨f, by rw [fma_val f]; exact weaken_η (roundAt_err _)⟩

private theorem cZ : (Fin64 (d64 wZC1) ∧ val (d64 wZC1) = 9 / 8 / 2 ^ 65) ∧
    (Fin64 (d64 wZC0) ∧ val (d64 wZC0) = 13 / 8 / 2 ^ 62) := by
  have h1 := of_decodes (w := wZC1) (q := 9 / 8 / 2 ^ 65) (by decide +kernel)
  have h2 := of_decodes (w := wZC0) (q := 13 / 8 / 2 ^ 62) (by decide +kernel)
  exact ⟨⟨h1.1, by rw [h1.2]; norm_num⟩, ⟨h2.1, by rw [h2.2]; norm_num⟩⟩

set_option maxRecDepth 100000 in
/-- **Ziv's test**: when `lo = hi`, `lo = RN(2^X)`, at least `2^-1014`, and `|X| ≤ 1013`. -/
theorem pzE_spec {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : P0FastInst W T c1 c2 c3 c4) {th tl : Binary64} (fth : Fin64 th) (hth : |val th| < 1012)
    (ftl : Fin64 tl) {X : ℝ}
    (hX : |val th + val tl - X| ≤ 111 / 100 / 2 ^ 65 * |X| + 1 / 2 ^ 150)
    (htl : |val tl| ≤ 104 / 100 / 2 ^ 47 * |X| + 1 / 2 ^ 150)
    (heq : val (pzE T th tl).1 = val (pzE T th tl).2) :
    Fin64 (pzE T th tl).1 ∧ val (pzE T th tl).1 = Model.roundAt fmt ((2 : ℝ) ^ X) ∧
      (2 : ℝ) ^ (-1014 : ℤ) ≤ val (pzE T th tl).1 ∧ |X| ≤ 1013 := by
  -- `|X|`
  have hXa := abs_nonneg X
  have hXb : |X| ≤ |val th| + |val tl| + |val th + val tl - X| := by
    have := abs_sub (val th + val tl) (val th + val tl - X)
    rw [show val th + val tl - (val th + val tl - X) = X by ring] at this
    have := abs_add_le (val th) (val tl)
    linarith only [this, ‹|X| ≤ |val th + val tl| + |val th + val tl - X|›]
  have hX1 : |X| ≤ 1013 := by linarith only [hXb, hth, hX, htl, hXa]
  have hthX : |X| * (1 - 1 / 2 ^ 46) - 1 / 2 ^ 148 ≤ |val th| := by
    linarith only [hXb, hX, htl, hXa]
  have htl' : |val tl| ≤ 1 / 2 ^ 36 := by
    have := mul_le_mul_of_nonneg_left hX1 (by norm_num : (0 : ℝ) ≤ 104 / 100 / 2 ^ 47)
    linarith only [htl, this]
  -- the reduction and the table
  obtain ⟨n, hn1, hn2, hrf, hrv, hnX, hmod⟩ := p1_red fth hth
  obtain ⟨k, j, hj, hn, hk1, hk2, ft, ftr, vt, vtr, h1, h2, htr, hTj⟩ :=
    p0T_spec hI.tab _ (toNatBits_lt64 (th + d64 wSH44)) n hn1 hn2 hmod
  set r := th - (th + d64 wSH44 - d64 wSH44) with hrd
  have hr : |val r| ≤ 1 / 512 := by rw [hrv]; exact hnX
  set sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th + d64 wSH44)) with hsbd
  set t := Mathri.Exp2.p0TF T sb with htd
  set tr := Mathri.Exp2.p0TrF T sb with htrd
  set h := val (tabW T (2 * j)) with hhd
  rw [← vtr] at htr hTj
  -- constants
  obtain ⟨⟨fC1, vC1⟩, ⟨fC0, vC0⟩⟩ := cZ
  -- `E`
  have fa := abs_fin fth
  have va := val_abs fth
  obtain ⟨fE, eE⟩ := r_fma fa fC1 fC0 (by
    rw [va, vC1, vC0, abs_of_nonneg (by positivity)]
    have : |val th| * (9 / 8 / 2 ^ 65) ≤ 1012 * (9 / 8 / 2 ^ 65) :=
      mul_le_mul_of_nonneg_right hth.le (by norm_num)
    linarith only [this])
  set E := ExecFloat.Binary.fma (ExecFloat.Binary.abs th) (d64 wZC1) (d64 wZC0) with hEd
  rw [va, vC1, vC0] at eE
  have hthn := abs_nonneg (val th)
  have hEx : 0 ≤ |val th| * (9 / 8 / 2 ^ 65) + 13 / 8 / 2 ^ 62 := by positivity
  rw [abs_of_nonneg hEx] at eE
  have hElo : 1624 / 1000 / 2 ^ 62 + 1124 / 1000 / 2 ^ 65 * |X| ≤ val E := by
    have := abs_le.1 eE
    have h3 : |val th| * (9 / 8 / 2 ^ 65) ≤ 1012 * (9 / 8 / 2 ^ 65) :=
      mul_le_mul_of_nonneg_right hth.le (by norm_num)
    linarith only [this.1, hthX, h3, hXa]
  have hEhi : val E ≤ 1 / 2 ^ 50 := by
    have := abs_le.1 eE
    have h3 : |val th| * (9 / 8 / 2 ^ 65) ≤ 1012 * (9 / 8 / 2 ^ 65) :=
      mul_le_mul_of_nonneg_right hth.le (by norm_num)
    linarith only [this.2, h3]
  -- the center
  have hg : |2 ^ ((j : ℝ) / 256) / h - (1 + val tr)| ≤ (1 + val tr) / 2 ^ 64 := by
    have hh : 0 < h := by linarith only [h1]
    have e : 2 ^ ((j : ℝ) / 256) / h - (1 + val tr) =
        -((h * (1 + val tr) - 2 ^ ((j : ℝ) / 256)) / h) := by field_simp; ring
    rw [e, abs_neg, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    calc |h * (1 + val tr) - 2 ^ ((j : ℝ) / 256)| ≤ h * (1 + val tr) / 2 ^ 64 := hTj
      _ = (1 + val tr) / 2 ^ 64 * h := by ring
  obtain ⟨fql, fqh, hql1, hqh1, zl, zh⟩ := pz_q hrf ftr ftl fE hr htr htl htl' hX hXa
    (by linarith only [hX1]) hg hElo hEhi
  set ql := (pzQ r tr tl E).1 with hqld
  set qh := (pzQ r tr tl E).2 with hqhd
  -- `2^X = t·(1 + Λ)`
  have hh : 0 < h := by linarith only [h1]
  have hV : (2 : ℝ) ^ X = val t * (2 ^ ((j : ℝ) / 256) / h * (2 : ℝ) ^ (val r + val tl) *
      (2 : ℝ) ^ (-(val th + val tl - X))) := by
    rw [vt]
    have hnr : (n : ℝ) = 256 * k + j := by rw [hn]; push_cast; ring
    have e1 : X = (k : ℝ) + ((j : ℝ) / 256 + ((val r + val tl) + -(val th + val tl - X))) := by
      rw [hrv, hnr]; ring
    rw [e1, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add,
      Mathri.Real.two_rpow_int]
    rw [← e1]
    field_simp
  have htp : 0 < val t := by rw [vt]; exact mul_pos hh (two_zpow_pos k)
  have hlo : val t * val ql + val t ≤ (2 : ℝ) ^ X := by
    rw [hV]; nlinarith only [htp, zl]
  have hhi : (2 : ℝ) ^ X ≤ val t * val qh + val t := by
    rw [hV]; nlinarith only [htp, zh]
  -- the last FMAs
  have hT2 : val t ≤ 2 ^ (1013 : ℤ) := by
    rw [vt]
    have : (2 : ℝ) ^ k ≤ 2 ^ (1012 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
    have h3 : (2 : ℝ) ^ (1013 : ℤ) = 2 * 2 ^ (1012 : ℤ) := by
      rw [show (1013 : ℤ) = 1 + 1012 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    rw [h3]; nlinarith only [this, h2, two_zpow_pos k, two_zpow_pos (1012 : ℤ)]
  have hbig : (2 : ℝ) ^ (1013 : ℤ) * 2 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_add_one₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hlo2 : |val t * val ql + val t| ≤ 2 ^ (1023 : ℤ) := by
    have := abs_add_le (val t * val ql) (val t)
    have := pm (le_of_eq (abs_of_pos htp)) hql1
    rw [abs_of_pos htp] at *
    linarith only [‹|val t * val ql + val t| ≤ _›, this, hT2, hbig]
  have hhi2 : |val t * val qh + val t| ≤ 2 ^ (1023 : ℤ) := by
    have := abs_add_le (val t * val qh) (val t)
    have := pm (le_of_eq (abs_of_pos htp)) hqh1
    rw [abs_of_pos htp] at *
    linarith only [‹|val t * val qh + val t| ≤ _›, this, hT2, hbig]
  have flo := fma_fin ft fql ft hlo2
  have fhi := fma_fin ft fqh ft hhi2
  have vlo := fma_val flo
  have vhi := fma_val fhi
  have hpz : pzE T th tl = (ExecFloat.Binary.fma t ql t, ExecFloat.Binary.fma t qh t) := rfl
  rw [hpz] at heq ⊢
  simp only at heq ⊢
  have m1 := Model.roundAt_mono fmt hlo
  have m2 := Model.roundAt_mono fmt hhi
  rw [← vlo] at m1
  rw [← vhi, ← heq] at m2
  have hR : val (ExecFloat.Binary.fma t ql t) = Model.roundAt fmt ((2 : ℝ) ^ X) := le_antisymm m1 m2
  refine ⟨flo, hR, ?_⟩
  rw [hR]
  have hX2 : (2 : ℝ) ^ (-1014 : ℤ) * (1 - 1 / 2 ^ 54) < (2 : ℝ) ^ X := by
    have hp : (0 : ℝ) < 2 ^ (-1014 : ℤ) := two_zpow_pos _
    have : (2 : ℝ) ^ (-1014 : ℤ) ≤ 2 ^ X := by
      rw [← Mathri.Real.two_rpow_int]
      exact Mathri.Real.two_rpow_le (by push_cast; linarith only [(abs_le.1 hX1).1])
    exact lt_of_lt_of_le (mul_lt_of_lt_one_right hp (by norm_num)) this
  exact ⟨roundAt_ge_pow' (by norm_num) hX2, hX1⟩

end Mathri.Pow.F64.LnCR
