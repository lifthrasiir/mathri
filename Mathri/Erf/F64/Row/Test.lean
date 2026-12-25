/-
What the checks of a row of `erf` or `erfc` (docs/erf.md) say of the kernel's value `s + l`
(`Mathri.Erf.RowVal`), and two uses of it:

* the rounding test of `erf_cr` and `erfc_cr` accepts only `f` rounded (`RowVal.round`):
  `Mathri.Atan.zt_spec` for an error `E` of a function `f` that is at least `lo` in magnitude, with FMA or
  without (`rowT`);
* `s + l` is faithful without a test (`RowVal.faithful`), for `erf_p0` and `erfc_p0`.

The third, the neighbour test of `erf_in` and `erfc_in`, is `Mathri.Erf.F64.Row.Nbr`.
-/
module

public import Mathri.Atan.F64.CR.ZTest
public import Mathri.Erf.EstrinF
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **An accepted `s + L` is `f` rounded.** -/
theorem row_test {s L c : Binary64} {f E lo : ℝ} (fs : Fin64 s) (fL : Fin64 L) (fc : Fin64 c)
    (hE : |val s + val L - f| ≤ E) (h0 : 1 / 2 ^ 180 ≤ lo) (hlo : lo ≤ |f|) (hf : |f| ≤ 4)
    (hL : |val L| ≤ lo / 8) (hE2 : E ≤ lo / 2 ^ 40) (hc : 1 ≤ val c) (hc2 : val c ≤ 2)
    (he : 2 ^ 54 * (1001 / 1000 * E) * val c < (val c - 1) * lo)
    (hacc : bits64 (ztT s L c) = bits64 (ztY s L)) :
    Fin64 (ztY s L) ∧ val (ztY s L) = Model.roundAt fmt f ∧ lo / 2 ≤ |val (ztY s L)| ∧
      |val (ztY s L)| ≤ 8 := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE
  have l0 : 0 < lo := lt_of_lt_of_le (by positivity) h0
  have e40 : lo / 2 ^ 40 ≤ lo / 10000 := div_le_div_of_nonneg_left l0.le (by norm_num) (by norm_num)
  have hs := abs_sub_abs_le_abs_sub f (f - val s)
  have hs' := abs_sub_abs_le_abs_sub (val s) (val s - f)
  rw [show f - (f - val s) = val s by ring] at hs
  rw [show val s - (val s - f) = f by ring] at hs'
  have hsf : |val s - f| ≤ lo / 7 := by
    rw [show val s - f = (val s + val L - f) - val L by ring]
    have := abs_sub (val s + val L - f) (val L)
    linarith only [this, hE, hE2, e40, hL, l0]
  rw [abs_sub_comm f] at hs
  have hLs : |val L| ≤ |val s| / 4 := by linarith only [hL, hs, hsf, hlo, l0]
  obtain ⟨hy, hy8⟩ : lo ≤ 1001 / 1000 * |val (ztY s L)| ∧ |val (ztY s L)| ≤ 8 := by
    unfold ztY
    obtain ⟨-, vy⟩ := add_ok fs fL (by
      have := abs_add_le (val s) (val L)
      linarith only [this, hL, hs', hsf, hf, hlo, show (8 : ℝ) ≤ 2 ^ 64 by norm_num])
    have hr := rn_err (val s + val L)
    rw [← vy, abs_sub_comm] at hr
    have k1 := abs_sub_abs_le_abs_sub (val s + val L) (val (s + L))
    have k2 := abs_sub_abs_le_abs_sub f (val s + val L)
    rw [abs_sub_comm f] at k2
    have k3 := abs_le_of_sub hE
    have k4 := abs_sub_abs_le_abs_sub (val (s + L)) (val s + val L)
    rw [abs_sub_comm] at k4
    have h1 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 20 * (1 / 2 ^ 180) := by norm_num
    have h2 := mul_le_mul_of_nonneg_left h0 (show (0 : ℝ) ≤ 1 / 2 ^ 20 by norm_num)
    constructor
    · linarith only [k1, k2, k3, hr, hE, hE2, e40, h1, h2, hlo, l0]
    · linarith only [k3, k4, hr, hE, hE2, e40, h1, h2, hlo, l0, hf]
  obtain ⟨fy, h2⟩ := zt_spec (c := c) (f := f) (eps := 1001 / 1000 * E / lo) fs fL fc
    (by linarith only [hs, hsf, h0, hlo, l0]) (by linarith only [hs', hsf, hf, hlo]) hLs hc hc2
    (by
      rw [show 2 ^ 54 * (1001 / 1000 * E / lo) * val c = 2 ^ 54 * (1001 / 1000 * E) * val c / lo by
        ring, div_lt_iff₀ l0]
      exact he)
    (hE.trans (by
      rw [div_mul_eq_mul_div, le_div_iff₀ l0]
      have := mul_le_mul_of_nonneg_left hy hE0; linarith only [this]))
  refine ⟨fy, h2 ?_, by linarith only [hy, l0], hy8⟩
  have hb := congrArg BitVec.toNat hacc
  rw [sp64_bits, sp64_bits] at hb
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (ztT s L c), hb,
    ExecFloat.Binary.ofNatBits_toNatBits]

/-- The rounding test's `r·c + y`, `r = (s + l) - y`, with FMA or without: equal to `y` when it accepts. -/
def rowT (f : Bool) (s L c : Binary64) : Binary64 :=
  fmaF f (L - (s + L - s)) c (s + L)

private theorem testN_he {k c : ℝ} (hc : 1 + 1 / 2 ^ 30 ≤ c) (hc2 : c ≤ 2) (he : k * (1001 / 1000) * c < c - 1) :
    (k * (10001 / 10000) + 1 / 2 ^ 46) * c < c - 1 := by
  have h1 : (1 / 2 ^ 46 : ℝ) * c ≤ 1 / 2 ^ 45 := by linarith only [hc2]
  have h2 : 1 / 2 ^ 45 ≤ 8 / 10000 * (c - 1) := by
    have : (1 / 2 ^ 45 : ℝ) ≤ 8 / 10000 * (1 / 2 ^ 30) := by norm_num
    linarith only [this, hc]
  have h3 : (0 : ℝ) < 1 / 2 ^ 45 := by positivity
  linarith only [h1, h2, h3, he]

/-- The test without FMA: its product is `r'·c` for an `r'` within `2^-105·|y|` of `r`. -/
private theorem row_testN {s L c : Binary64} {f E lo : ℝ} (fs : Fin64 s) (fL : Fin64 L) (fc : Fin64 c)
    (hE : |val s + val L - f| ≤ E) (h0 : 1 / 2 ^ 180 ≤ lo) (hlo : lo ≤ |f|) (hf : |f| ≤ 4)
    (hL : |val L| ≤ lo / 8) (hE2 : E ≤ lo / 2 ^ 40) (hc : 1 + 1 / 2 ^ 30 ≤ val c) (hc2 : val c ≤ 2)
    (he : 2 ^ 54 * (1001 / 1000 * E) * val c < (val c - 1) * lo)
    (hacc : bits64 (rowT false s L c) = bits64 (ztY s L)) :
    Fin64 (ztY s L) ∧ val (ztY s L) = Model.roundAt fmt f ∧ lo / 2 ≤ |val (ztY s L)| ∧
      |val (ztY s L)| ≤ 8 := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE
  have l0 : 0 < lo := lt_of_lt_of_le (by positivity) h0
  have e40 : lo / 2 ^ 40 ≤ lo / 10 ^ 9 := div_le_div_of_nonneg_left l0.le (by norm_num) (by norm_num)
  have lo4 : lo ≤ 4 := hlo.trans hf
  have hs := abs_sub_abs_le_abs_sub f (f - val s)
  have hs' := abs_sub_abs_le_abs_sub (val s) (val s - f)
  rw [show f - (f - val s) = val s by ring] at hs
  rw [show val s - (val s - f) = f by ring] at hs'
  have hsf : |val s - f| ≤ lo / 7 := by
    rw [show val s - f = (val s + val L - f) - val L by ring]
    have := abs_sub (val s + val L - f) (val L)
    linarith only [this, hE, hE2, e40, hL, l0]
  rw [abs_sub_comm f] at hs
  unfold ztY rowT at *
  change bits64 ((L - (s + L - s)) * c + (s + L)) = _ at hacc
  -- `y`
  obtain ⟨fy, vy⟩ := add_ok fs fL (by
    have := abs_add_le (val s) (val L)
    linarith only [this, hL, hs', hsf, hf, hlo, show (8 : ℝ) ≤ 2 ^ 64 by norm_num])
  have hr := rn_err (val s + val L)
  have hr' := round_err (val s + val L)
  rw [← vy] at hr hr'
  have h200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 20 * (1 / 2 ^ 180) := by norm_num
  have hd := mul_le_mul_of_nonneg_left h0 (show (0 : ℝ) ≤ 1 / 2 ^ 20 by norm_num)
  have k1 := abs_sub_abs_le_abs_sub (val s + val L) (val (s + L))
  rw [abs_sub_comm] at k1
  have k2 := abs_sub_abs_le_abs_sub f (val s + val L)
  rw [abs_sub_comm f] at k2
  have k3 := abs_sub_abs_le_abs_sub (val s + val L) f
  have k4 := abs_sub_abs_le_abs_sub (val (s + L)) (val s + val L)
  have hS : |val s + val L| ≤ 5 := by linarith only [k3, hE, hE2, e40, hf, lo4]
  have hy : lo ≤ 10001 / 10000 * |val (s + L)| := by
    linarith only [k1, k2, hr, hE, hE2, e40, h200, hd, hlo, l0]
  have hy8 : |val (s + L)| ≤ 8 := by linarith only [k4, hr, hS]
  have hy0 : 0 < |val (s + L)| := by linarith only [hy, l0]
  have hη : η ≤ 1 / 2 ^ 110 * (1 / 2 ^ 181) := by
    refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num) :
      (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-291 : ℤ)).trans (le_of_eq ?_)
    rw [show (-291 : ℤ) = -110 + -181 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have h181 : (1 : ℝ) / 2 ^ 181 ≤ |val (s + L)| := by
    linarith only [hy, h0, l0, show (1 : ℝ) / 2 ^ 181 = 1 / 2 ^ 180 / 2 by norm_num]
  have hη' : η ≤ 1 / 2 ^ 110 * |val (s + L)| := hη.trans (mul_le_mul_of_nonneg_left h181 (by positivity))
  refine ⟨fy, ?_, by linarith only [hy, l0], hy8⟩
  -- `r`
  have hsd : |val (s + L) - val s| ≤ |val s| / 2 := by
    have := abs_add_le (val (s + L) - (val s + val L)) (val L)
    rw [show val (s + L) - (val s + val L) + val L = val (s + L) - val s by ring] at this
    linarith only [this, hr, hS, hL, hs, hsf, hlo, h200, hd, l0, k3, hE, hE2, e40, hs', k2,
      abs_add_le (val s) (val L)]
  obtain ⟨fd, vd⟩ := sub_ex fy fs (zt_sterb (onGrid_val fs) (onGrid_val fy) hsd)
    (by linarith only [hsd, hs', hsf, lo4, hf, show (100 : ℝ) ≤ 2 ^ 64 by norm_num])
  have eR : val L - val (s + L - s) = val s + val L - val (s + L) := by rw [vd]; ring
  obtain ⟨fr, vr⟩ := sub_ex fL fd (by rw [eR, vy]; exact add_err_onGrid (onGrid_val fs) (onGrid_val fL))
    (by rw [eR, abs_sub_comm]; linarith only [hr, hS, show (8 : ℝ) ≤ 2 ^ 64 by norm_num])
  rw [eR] at vr
  set r := val s + val L - val (s + L) with hrd
  have hrs : |r| ≤ 1 / 2 ^ 52 * |val (s + L)| := by
    rw [hrd, abs_sub_comm]
    rw [u_val] at hr'
    linarith only [hr', hr, k1, h200, hd, hη', hy, l0, hy0]
  -- the product
  obtain ⟨fm, em, am⟩ := rn_mul (A := 1) (B := 2) fr fc (by rw [vr]; linarith only [hrs, hy8])
    (by rw [abs_of_pos (by linarith only [hc])]; exact hc2) (by norm_num)
  rw [vr] at em
  set m := val ((L - (s + L - s)) * c)
  obtain ⟨ft, vt⟩ := add_ok fm fy (by
    have := abs_add_le m (val (s + L)); linarith only [this, am, hy8, show (100 : ℝ) ≤ 2 ^ 64 by norm_num])
  have hv : val ((L - (s + L - s)) * c + (s + L)) = val (s + L) := by
    have hb := congrArg BitVec.toNat hacc
    rw [sp64_bits, sp64_bits] at hb
    rw [← ExecFloat.Binary.ofNatBits_toNatBits ((L - (s + L - s)) * c + (s + L)), hb,
      ExecFloat.Binary.ofNatBits_toNatBits]
  rw [vt] at hv
  have hc0 : 0 < val c := by linarith only [hc]
  have hmc : m / val c * val c = m := div_mul_cancel₀ _ hc0.ne'
  have hrm : |m / val c - r| ≤ 1 / 2 ^ 101 * |val (s + L)| := by
    have h1 : |m / val c - r| * val c = |m - r * val c| := by
      rw [← abs_of_pos hc0, ← abs_mul, abs_of_pos hc0, sub_mul, hmc]
    have h2 : |m / val c - r| ≤ |m / val c - r| * val c :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hc])
    have h3 : |r * val c| ≤ 2 * |r| := by
      rw [abs_mul, abs_of_pos hc0, mul_comm]; exact mul_le_mul_of_nonneg_right hc2 (abs_nonneg _)
    rw [u_val] at em
    linarith only [h1, h2, h3, hη', hrs, em, hy0]
  refine zt_real (r := m / val c) (c := val c) (eps := 10001 / 10000 * E / lo + 1 / 2 ^ 100) (onGrid_val fy) ?_
    (by linarith only [hc, show (0 : ℝ) < 1 / 2 ^ 30 by positivity]) ?_ (by rw [hmc]; exact hv) ?_
  · refine le_trans ?_ (show (1 : ℝ) / 2 ^ 181 ≤ _ by
      linarith only [hy, h0, l0, show (1 : ℝ) / 2 ^ 181 = 1 / 2 ^ 180 / 2 by norm_num])
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  · have h1 := testN_he (k := 2 ^ 54 * E / lo) hc hc2 (by
      rw [show 2 ^ 54 * E / lo * (1001 / 1000) * val c = 2 ^ 54 * (1001 / 1000 * E) * val c / lo by ring,
        div_lt_iff₀ l0]
      exact he)
    calc 2 ^ 54 * (10001 / 10000 * E / lo + 1 / 2 ^ 100) * val c =
        (2 ^ 54 * E / lo * (10001 / 10000) + 1 / 2 ^ 46) * val c := by ring
      _ < _ := h1
  · have h1 := abs_add_le (val s + val L - f) (m / val c - r)
    rw [show val s + val L - f + (m / val c - r) = val (s + L) + m / val c - f by rw [hrd]; ring] at h1
    have h2 : E ≤ 10001 / 10000 * E / lo * |val (s + L)| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ l0]
      have := mul_le_mul_of_nonneg_left hy hE0; linarith only [this]
    rw [add_mul]
    linarith only [h1, h2, hE, hrm, hy0]

/-- **A kernel value** `k = (s, l)` of `f`, with the word `wc` of the constant of the rounding test:
`s + l` is within `E` of `f`, `lo` and `L` bound `|f|` below and `|l|` above, and the constant is large
enough for the rounding test and, by half more, for the neighbour test. -/
def RowVal (k : Binary64 × Binary64) (wc : ℕ) (f : ℝ) : Prop :=
  ∃ E L lo : ℝ, Fin64 k.1 ∧ Fin64 k.2 ∧ Fin64 (f64w wc) ∧ |val k.1 + val k.2 - f| ≤ E ∧
    1 / 2 ^ 180 ≤ lo ∧ lo ≤ |f| ∧ |f| ≤ 4 ∧ |val k.2| ≤ L ∧ L ≤ lo / 8 ∧ E ≤ lo / 2 ^ 40 ∧
    1 + 1 / 2 ^ 30 ≤ val (f64w wc) ∧ val (f64w wc) ≤ 7 / 6 ∧
    2 ^ 54 * (1001 / 1000 * E) * val (f64w wc) < (val (f64w wc) - 1) * lo ∧
    E + L / 2 ^ 53 ≤ (3 / 2 * (val (f64w wc) - 1) / 2 ^ 54 - 1 / 2 ^ 100) * (lo - L - E)

/-- **An accepted value** is `f` rounded. -/
theorem RowVal.round (f₀ : Bool) {k : Binary64 × Binary64} {wc : ℕ} {f : ℝ} (h : RowVal k wc f)
    (hacc : bits64 (rowT f₀ k.1 k.2 (f64w wc)) = bits64 (ztY k.1 k.2)) :
    Fin64 (ztY k.1 k.2) ∧ val (ztY k.1 k.2) = Model.roundAt fmt f ∧ val (ztY k.1 k.2) ≠ 0 ∧
      |val (ztY k.1 k.2)| ≤ 8 := by
  obtain ⟨E, L, lo, fs, fl, fc, hE, h0, hlo, hf, hL, hL8, hE2, hc1, hc2, he, -⟩ := h
  obtain ⟨r1, r2, r3, r4⟩ : Fin64 (ztY k.1 k.2) ∧ val (ztY k.1 k.2) = Model.roundAt fmt f ∧
      lo / 2 ≤ |val (ztY k.1 k.2)| ∧ |val (ztY k.1 k.2)| ≤ 8 := by
    cases f₀
    · exact row_testN fs fl fc hE h0 hlo hf (hL.trans hL8) hE2 hc1 (hc2.trans (by norm_num)) he hacc
    · exact row_test fs fl fc hE h0 hlo hf (hL.trans hL8) hE2
        (le_trans (by norm_num) hc1) (hc2.trans (by norm_num)) he hacc
  refine ⟨r1, r2, fun e => ?_, r4⟩
  rw [e, abs_zero] at r3
  have : (0 : ℝ) < 1 / 2 ^ 180 := by positivity
  linarith only [r3, h0, this]

/-- **The value rounded once** is faithful. -/
theorem RowVal.faithful {k : Binary64 × Binary64} {wc : ℕ} {f : ℝ} (h : RowVal k wc f) :
    Fin64 (ztY k.1 k.2) ∧ |val (ztY k.1 k.2) - f| ≤ ulp f := by
  obtain ⟨E, L, lo, fs, fl, fc, hE, h0, hlo, hf, hL, hL8, hE2, hc1, hc2, he, -⟩ := h
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE
  have l0 : 0 < lo := lt_of_lt_of_le (by positivity) h0
  have h1 := mul_nonneg hE0 (sub_nonneg.2 (show 1 ≤ val (f64w wc) by linarith only [hc1, show (0 : ℝ) < 1 / 2 ^ 30 by positivity]))
  have h2 := mul_le_mul_of_nonneg_right hc2 l0.le
  have hE3 : E ≤ lo / 2 ^ 54 := by
    rw [le_div_iff₀ (by positivity)]; linarith only [h1, h2, he, hE0, l0]
  have hs : |val k.1 + val k.2| ≤ 8 := by
    have := abs_sub_abs_le_abs_sub (val k.1 + val k.2) f
    have h3 : lo / 2 ^ 54 ≤ lo := div_le_self l0.le (by norm_num)
    linarith only [this, hE, hE3, h3, hlo, hf]
  unfold ztY
  obtain ⟨fy, vy⟩ := add_ok fs fl (hs.trans (by norm_num))
  refine ⟨fy, ?_⟩
  rw [vy]
  refine Mathri.F64.faithful (hE.trans ?_)
  have h3 := ulp_ge f
  rw [zpow_neg] at h3
  have h4 : lo / 2 ^ 54 = (2 ^ (53 : ℤ))⁻¹ * lo / 2 := by norm_num; ring
  have h5 := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ (2 ^ (53 : ℤ))⁻¹ by positivity)
  linarith only [hE3, h3, h4, h5]

end Mathri.Erf
