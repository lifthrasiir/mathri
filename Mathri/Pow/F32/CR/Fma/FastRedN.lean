/-
The reduction of `Mathri.Pow.F32.CR.Fma.FastRed` without FMA: `z·R` is exact, so that a product and a sum give what
the FMA does.
-/
module

public import Mathri.Pow.F32.CR.Fma.FastRed
public import Mathri.Pow.F32.CR.Fma.FastFn
public import Mathri.Log2.F64.Table
import Mathri.F32.Bits
public import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.Log2
import Mathri.Log2.Table

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf wordAbs32)
open Mathri.Log2 (wAdd wOff l2_bits l2_red_word f64_word l2_decomp l64TabOK l2TabP_spec l2EntryG_spec
  zLo zHi iOne wordAbs_eq)

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- **`w` without FMA**: `z·R` is exact, 24 bits by 29 next to `1`. -/
theorem fkInN_val {R Lh Ll : List (BitVec 64)} (hT : l64TabOK R Lh Ll = true) {x : Binary32}
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x) (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) :
    Fin64 (fkInN (fkTab R Lh Ll) x) ∧ val (fkInN (fkTab R Lh Ll) x) = val (fkIn (fkTab R Lh Ll) x).1 := by
  obtain ⟨-, -, -, hrow⟩ := l2TabP_spec hT
  obtain ⟨q, j, zw, q1, q2, hj, z1, z2, z3, -, hi, hzw, -⟩ := red_word h1 h2
  obtain ⟨r, _, _, fR, vR, -, -, -, -, H⟩ := hrow j hj
  obtain ⟨-, -, -, -, ⟨nr, gr⟩, -, -, -, w1, -, -, -⟩ := l2EntryG_spec H
  have hoff : wOff = 4604484950273206955 := rfl
  obtain ⟨fz, vz⟩ := f64_word (a := zw) (by omega) (by omega)
  obtain ⟨nz, gz⟩ := z_grid (zw := zw) (by omega) z3
  obtain ⟨hlen, tR, -⟩ := fkTab_get (R := R) (Lh := Lh) (Ll := Ll) hj
  have i1 : (BitVec.ofNat 32 j <<< 1).toNat = 2 * j := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  unfold fkIn fkInN wordOf
  simp only [ext_word h1 h2, hzw, hi]
  rw [tab32_get hlen i1 (by omega), show wd (fkTab R Lh Ll) (2 * j) = wd R j by unfold wd; rw [tR]]
  set z : Binary64 := ExecFloat.Binary.ofNatBits zw with hzd
  have fR' : Fin64 (wd R j) := fR
  have vR' : val (wd R j) = r := vR
  -- `z` in its cell
  have d1 : (zLo j : ℝ) ≤ val z := by
    rw [vz, zLo, ← wordAbs_eq]
    rcases Nat.lt_or_eq_of_le z1 with g | g
    · exact (wordAbs_lt (by omega) g).le
    · rw [g]
  have d2 : val z ≤ (zHi j : ℝ) := by
    rw [vz, zHi, ← wordAbs_eq]; exact (wordAbs_lt (by omega) z2).le
  have hw := w1 _ d1 d2
  have fM : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have er : val z * val (wd R j) + val (d64 wM1) = val z * r - 1 := by rw [fM.2, vR']; ring
  have fw := fma_fin fz fR' fM.1 (by rw [er]; exact hw.trans (by norm_num))
  have gw : val z * val (wd R j) = ((nz * nr : ℤ) : ℝ) / 2 ^ 52 := by
    rw [vR', vz, gz, gr]; push_cast; ring
  have hp : |val z * val (wd R j)| ≤ 257 / 256 := by
    have := abs_add_le (val z * r - 1) 1
    rw [sub_add_cancel, abs_one] at this
    rw [vR']; linarith only [this, hw]
  have og : OnGrid (val z * val (wd R j)) := by
    have hb : |nz * nr| < 2 ^ 53 := by
      rw [gw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52), div_le_iff₀ (by positivity)] at hp
      have : |((nz * nr : ℤ) : ℝ)| < 2 ^ 53 := hp.trans_lt (by norm_num)
      rw [← Int.cast_abs] at this; exact_mod_cast this
    have := onGrid_of_int _ (-52) hb (by norm_num)
    rwa [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num, ← mul_div_assoc, mul_one, ← gw] at this
  have fp : Fin64 (z * wd R j) := mul_fin fz fR' (hp.trans (by norm_num))
  have vp : val (z * wd R j) = val z * val (wd R j) := by rw [mul_val fp, roundAt_of_onGrid og]
  have fs : Fin64 (z * wd R j + d64 wM1) := add_fin fp fM.1 (by rw [vp, er]; exact hw.trans (by norm_num))
  exact ⟨fs, by rw [add_val fs, fma_val fw, vp]⟩

end Mathri.Pow.F32.Fast
