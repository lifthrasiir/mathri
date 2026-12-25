/-
What the checks of a row of `erf` or `erfc` with FMA (docs/erf.md) say of the kernel's value `s + l`
(`Mathri.Erf.RowVal`), and two uses of it:

* the rounding test of `erf_cr` and `erfc_cr` accepts only `f` rounded (`RowVal.round`):
  `Mathri.Atan.zt_spec` for an error `E` of a function `f` that is at least `lo` in magnitude;
* `s + l` is faithful without a test (`RowVal.faithful`), for `erf_p0` and `erfc_p0`.

The third, the neighbour test of `erf_in` and `erfc_in`, is `Mathri.Erf.F64.Row.Nbr`.
-/
module

public import Mathri.Atan.F64.CR.ZTest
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

/-- **A kernel value** `k = (s, l)` of `f`, with the word `wc` of the constant of the rounding test:
`s + l` is within `E` of `f`, `lo` and `L` bound `|f|` below and `|l|` above, and the constant is large
enough for the rounding test and, by half more, for the neighbour test. -/
def RowVal (k : Binary64 × Binary64) (wc : ℕ) (f : ℝ) : Prop :=
  ∃ E L lo : ℝ, Fin64 k.1 ∧ Fin64 k.2 ∧ Fin64 (f64w wc) ∧ |val k.1 + val k.2 - f| ≤ E ∧
    1 / 2 ^ 180 ≤ lo ∧ lo ≤ |f| ∧ |f| ≤ 4 ∧ |val k.2| ≤ L ∧ L ≤ lo / 8 ∧ E ≤ lo / 2 ^ 40 ∧
    1 ≤ val (f64w wc) ∧ val (f64w wc) ≤ 7 / 6 ∧
    2 ^ 54 * (1001 / 1000 * E) * val (f64w wc) < (val (f64w wc) - 1) * lo ∧
    E + L / 2 ^ 53 ≤ (3 / 2 * (val (f64w wc) - 1) / 2 ^ 54 - 1 / 2 ^ 100) * (lo - L - E)

/-- **An accepted value** is `f` rounded. -/
theorem RowVal.round {k : Binary64 × Binary64} {wc : ℕ} {f : ℝ} (h : RowVal k wc f)
    (hacc : bits64 (ztT k.1 k.2 (f64w wc)) = bits64 (ztY k.1 k.2)) :
    Fin64 (ztY k.1 k.2) ∧ val (ztY k.1 k.2) = Model.roundAt fmt f ∧ val (ztY k.1 k.2) ≠ 0 ∧
      |val (ztY k.1 k.2)| ≤ 8 := by
  obtain ⟨E, L, lo, fs, fl, fc, hE, h0, hlo, hf, hL, hL8, hE2, hc1, hc2, he, -⟩ := h
  obtain ⟨r1, r2, r3, r4⟩ := row_test fs fl fc hE h0 hlo hf (hL.trans hL8) hE2 hc1
    (hc2.trans (by norm_num)) he hacc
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
  have h1 := mul_nonneg hE0 (sub_nonneg.2 hc1)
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
