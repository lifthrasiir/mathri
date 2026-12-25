/-
The error of the first stage of `asin` and `acos` on cells of `x²` (`Mathri.Atan.F64.CR.GeoFn`), on real
numbers, and its rounding test.

* `geo_real`: with `t`, `m = RN(x·t)` and `q` each within a few units of what they stand for, relatively,
  `L = RN(m·q + G)` is within `6.11·2^-53·|L| + 5.11·2^-53·|G|` of `x·T·Q + G`: the error shrinks with `L`,
  towards the middle of a cell;
* `geo_test`: `RN(s + RN(L - e)) = RN(s + RN(L + e))` is `RN(f)`, when `e` is above the error of `s + L`
  and the roundings of `L ± e`. So `e` is a multiple of `|L|` and a small constant term.
-/
module

public import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Interval
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **The error of `L`**, relative to `L`. -/
theorem geo_real {x T t m q Q G L : ℝ} (hx : |x| ≤ 2 ^ 8) (hQ : |Q| ≤ 2 ^ 20)
    (et : |t - T| ≤ 1 / 9007199254740992 * |T| + 1 / 2 ^ 300)
    (em : |m - x * t| ≤ 1 / 9007199254740992 * |x * t| + 1 / 2 ^ 300)
    (eq : |q - Q| ≤ 31 / 10 / 9007199254740992 * |Q|)
    (eL : |L - (m * q + G)| ≤ 1 / 9007199254740992 * |m * q + G| + 1 / 2 ^ 300) :
    |L - (x * (T * Q) + G)| ≤
      611 / 100 / 9007199254740992 * |L| + 511 / 100 / 9007199254740992 * |G| + 1 / 2 ^ 260 := by
  -- `m` against `x·T`
  have a0 := abs_nonneg (x * T)
  have hxt : |x * (t - T)| ≤ 1 / 9007199254740992 * |x * T| + 1 / 2 ^ 292 := by
    rw [abs_mul, abs_mul]
    have k1 := mul_le_mul_of_nonneg_left et (abs_nonneg x)
    have k2 := mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 300)
    linarith only [k1, k2]
  have hxt2 : |x * t| ≤ |x * T| + |x * (t - T)| := by
    have := abs_add_le (x * T) (x * (t - T)); rwa [show x * T + x * (t - T) = x * t by ring] at this
  have hm : |m - x * T| ≤ 2000001 / 1000000 / 9007199254740992 * |x * T| + 3 / 2 ^ 292 := by
    have := abs_add_le (m - x * t) (x * (t - T))
    rw [show m - x * t + x * (t - T) = m - x * T by ring] at this
    linarith only [this, em, hxt, hxt2, a0]
  -- the product
  have hQ0 := abs_nonneg Q
  have hq : |q| ≤ 1000001 / 1000000 * |Q| := by
    have := abs_le_of_sub eq; linarith only [this, hQ0]
  have hP0 : 0 ≤ |x * T| * |Q| := mul_nonneg a0 hQ0
  have hM : |m * q - x * (T * Q)| ≤ 51001 / 10000 / 9007199254740992 * (|x * T| * |Q|) + 1 / 2 ^ 270 := by
    have e : m * q - x * (T * Q) = (m - x * T) * q + x * T * (q - Q) := by ring
    have k := abs_add_le ((m - x * T) * q) (x * T * (q - Q))
    have k1 : |(m - x * T) * q| ≤
        (2000001 / 1000000 / 9007199254740992 * |x * T| + 3 / 2 ^ 292) * (1000001 / 1000000 * |Q|) :=
      pm hm hq
    have k2 : |x * T * (q - Q)| ≤ |x * T| * (31 / 10 / 9007199254740992 * |Q|) := pm le_rfl eq
    rw [e]
    linarith only [k, k1, k2, hP0, hQ]
  have hPe : |x * (T * Q)| = |x * T| * |Q| := by rw [← mul_assoc, abs_mul]
  rw [← hPe] at hM
  have hP := abs_nonneg (x * (T * Q))
  have hPM : |x * (T * Q)| ≤ 1000001 / 1000000 * |m * q| + 1 / 2 ^ 269 := by
    have := abs_sub_abs_le_abs_sub (x * (T * Q)) (m * q)
    rw [abs_sub_comm] at this
    linarith only [this, hM, hP]
  -- `m·q` against `L`
  have hL0 := abs_nonneg L
  have hMG : |m * q + G| ≤ 1000001 / 1000000 * |L| + 1 / 2 ^ 299 := by
    have := abs_sub_abs_le_abs_sub (m * q + G) L
    rw [abs_sub_comm] at this
    linarith only [this, eL, hL0]
  have hMa : |m * q| ≤ |m * q + G| + |G| := by
    have := abs_sub (m * q + G) G; rwa [add_sub_cancel_right] at this
  have k := abs_add_le (L - (m * q + G)) (m * q - x * (T * Q))
  rw [show L - (m * q + G) + (m * q - x * (T * Q)) = L - (x * (T * Q) + G) by ring] at k
  linarith only [k, eL, hM, hPM, hMG, hMa, hL0, abs_nonneg G]

/-- **The rounding test.** -/
theorem geo_test {s L e : Binary64} {f : ℝ} (fs : Fin64 s) (fL : Fin64 L) (fe : Fin64 e)
    (hs : |val s| ≤ 8) (hL : |val L| ≤ 1) (he1 : |val e| ≤ 1)
    (hE : |val s + val L - f| + 1 / 9007199254740992 * (|val L| + |val e|) + 1 / 2 ^ 200 ≤ val e)
    (h : ExecFloat.Binary.toNatBits (s + (L - e)) = ExecFloat.Binary.toNatBits (s + (L + e))) :
    Fin64 (s + L) ∧ val (s + L) = Model.roundAt fmt f := by
  obtain ⟨f1, e1, b1⟩ := rn_sub fL fe hL he1 (by norm_num)
  obtain ⟨f2, e2, b2⟩ := rn_add fL fe hL he1 (by norm_num)
  replace e1 := weaken_η e1
  replace e2 := weaken_η e2
  obtain ⟨g1, -, -⟩ := rn_add fs f1 hs b1 (by norm_num)
  obtain ⟨g2, -, -⟩ := rn_add fs f2 hs b2 (by norm_num)
  obtain ⟨g, -, -⟩ := rn_add fs fL hs hL (by norm_num)
  have h' : s + (L - e) = s + (L + e) := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (s + (L - e)), h, ExecFloat.Binary.ofNatBits_toNatBits]
  have hv := congrArg val h'
  rw [add_val g1, add_val g2] at hv
  have a1 := abs_sub (val L) (val e)
  have a2 := abs_add_le (val L) (val e)
  obtain ⟨p1, p2⟩ := abs_le.1 e1
  obtain ⟨q1, q2⟩ := abs_le.1 e2
  have n0 := abs_nonneg (val s + val L - f)
  obtain ⟨n1, n2⟩ := abs_le.1 (le_refl |val s + val L - f|)
  have lo1 : val s + val (L - e) ≤ f := by linarith only [p2, a1, n2, hE]
  have hi1 : f ≤ val s + val (L + e) := by linarith only [q1, a2, n1, hE]
  have lo2 : val s + val (L - e) ≤ val s + val L := by linarith only [p2, a1, n0, hE]
  have hi2 : val s + val L ≤ val s + val (L + e) := by linarith only [q1, a2, n0, hE]
  refine ⟨g, ?_⟩
  rw [add_val g]
  have m : ∀ {a b : ℝ}, a ≤ b → Model.roundAt fmt a ≤ Model.roundAt fmt b := fun h => Model.roundAt_mono fmt h
  exact le_antisymm ((m hi2).trans (hv.symm.le.trans (m lo1))) ((m hi1).trans (hv.symm.le.trans (m lo2)))

end Mathri.Atan.Geo
