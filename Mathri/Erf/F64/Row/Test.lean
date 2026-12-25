/-
The rounding test of the first stage of `erf_cr` and `erfc_cr` with FMA (docs/erf.md): `Mathri.Atan.zt_spec`
for an error `E` of a function `f` that is at least `lo` in magnitude.
-/
module

public import Mathri.Atan.F64.CR.ZTest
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

end Mathri.Erf
