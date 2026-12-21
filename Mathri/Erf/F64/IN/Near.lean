/-
The test of the fast path of `erf_in`: from the kernel's pair `(h, l)` within `T` of the exact
value `v` (`|l| ≤ |h|/4`), `y = RN(h + l)` and `d = RN((h - y) + l)`, and a bound `e` past `T` (the
bound `e` of `erf_cr`'s Ziv test, `Mathri.Erf.ecrE`): when the magnitude word of `d` exceeds that
of `e`, `y` is a nearest binary64 to `h + l`, `v` is nearer to `h + l` than `y` is, and `d` has the
sign of `h + l - y` (`erf_near`). No rounding test of `erf_cr` is involved: the test does not
depend on the mode of `erf x`, and it needs no table-maker's dilemma. The step is that of
`Mathri.Sin.zStep` with an absolute bound.
-/
module

public import Mathri.F64.EndsZ
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.MagExact

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **The fast path's test**: with `h + l` within `T` of `v`, `|l| ≤ |h|/4`,
`2^-1000 ≤ |h| ≤ 2^1000`, `T + 2^-1074 ≤ e·(1 - 2^-52)` and the magnitude word of
`d = RN(RN(h - RN(h + l)) + l)` above that of `e`: `y = RN(h + l)` is a nonzero nearest binary64
to `h + l`, `v` is nearer to `h + l` than `y` is, and `d` has the sign of `h + l - y`. -/
theorem erf_near {h l e : Binary64} {v T : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fe : Fin64 e)
    (hv : |val h + val l - v| ≤ T) (hl : |val l| ≤ |val h| / 4)
    (hlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val h|) (hhi : |val h| ≤ 2 ^ (1000 : ℤ))
    (he0 : 0 ≤ val e) (he : T + 1 / 2 ^ 1074 ≤ val e * (1 - 1 / 2 ^ 52))
    (ht : ExecFloat.Binary.toNatBits e % 2 ^ 63 <
      ExecFloat.Binary.toNatBits (h - (h + l) + l) % 2 ^ 63) :
    Fin64 (h + l) ∧ val (h + l) ≠ 0 ∧ Nearest (h + l) (val h + val l) ∧
      |v - (val h + val l)| < |val h + val l - val (h + l)| ∧
      SignW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h - (h + l) + l)))
        (val h + val l - val (h + l)) := by
  have hu := u_val
  have hη : η = 1 / 2 ^ 1075 := by norm_num
  have hlo' : (1 : ℝ) / 2 ^ 1000 ≤ |val h| := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]; exact hlo
  have hhi' : |val h| ≤ 2 ^ 1000 := by exact_mod_cast hhi
  set H := val h with hHd
  set L := val l with hLd
  set A := |H| with hA
  have hA0 : 0 ≤ A := abs_nonneg H
  have hηA : η ≤ A / 2 ^ 70 := by
    have h1 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1000 / 2 ^ 70 := by norm_num
    have h2 : 1 / 2 ^ 1000 / 2 ^ 70 ≤ A / 2 ^ 70 := div_le_div_of_nonneg_right hlo' (by norm_num)
    rw [hη]; linarith only [h1, h2]
  -- `y = RN(H + L)`
  have hab := abs_add_le H L
  have hsa := abs_sub_abs_le_abs_sub H (-L)
  rw [sub_neg_eq_add, abs_neg] at hsa
  have hHL1 : |H + L| ≤ 5 / 4 * A := by linarith only [hab, hl]
  have hHL2 : 3 / 4 * A ≤ |H + L| := by linarith only [hsa, hl]
  have fy : Fin64 (h + l) := add_fin fh fl (by
    show |H + L| ≤ _
    have : (2 : ℝ) ^ (1000 : ℤ) * 2 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hHL1, hhi', this, hA0])
  have vy : val (h + l) = Model.roundAt fmt (H + L) := add_val fy
  set Y := val (h + l) with hYd
  have ey := roundAt_err (H + L)
  rw [← vy, hu] at ey
  have ey' : |Y - (H + L)| ≤ 1 / 2 ^ 53 * (5 / 4 * A) + η := by
    have := mul_le_mul_of_nonneg_left hHL1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [ey, this]
  have hY1 := abs_sub_abs_le_abs_sub Y (H + L)
  have hY2 := abs_sub_abs_le_abs_sub (H + L) Y
  rw [abs_sub_comm] at hY2
  have hYu : |Y| ≤ 2 * A := by linarith only [hY1, ey', hHL1, hηA, hA0]
  have hYl : A / 2 ≤ |Y| := by linarith only [hY2, ey', hHL2, hηA, hA0]
  -- `H` and `Y` share a sign
  have hHY : 0 < H * Y := by
    refine pos_mul_of_near ?_
    have h1 : H - Y = (H + L - Y) - L := by ring
    have h2 := abs_sub (H + L - Y) L
    rw [← h1] at h2
    rw [abs_sub_comm] at ey'
    linarith only [h2, ey', hl, hYl, hηA, hA0]
  -- `h - y` is exact
  have fd1 : Fin64 (h - (h + l)) := sub_fin fh fy (by
    show |H - Y| ≤ _
    have := abs_sub H Y
    have h3 : (2 : ℝ) ^ (1000 : ℤ) * 3 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [this, hhi', hYu, h3, hA0])
  have vd1 : val (h - (h + l)) = H - Y := by
    rw [sub_val fd1]
    exact sterbenz_of_mul_pos (onGrid_val fh) (onGrid_val fy) hHY (by linarith only [hYl])
      (by linarith only [hYu])
  -- `d = RN(D)`, `D = H + L - Y`
  set D := H + L - Y with hDd
  have hDb : |D| ≤ 1 / 2 ^ 53 * (5 / 4 * A) + η := by rw [hDd, abs_sub_comm]; exact ey'
  have fd : Fin64 (h - (h + l) + l) := add_fin fd1 fl (by
    rw [vd1]
    show |H - Y + L| ≤ _
    rw [show H - Y + L = D by rw [hDd]; ring]
    have h3 : (2 : ℝ) ^ (1000 : ℤ) * 3 ≤ 2 ^ (1023 : ℤ) := by norm_num
    have h4 : (1 : ℝ) / 2 ^ 53 * (5 / 4 * A) ≤ 5 / 4 * A := by linarith only [hA0]
    linarith only [hDb, hhi', h3, hA0, hηA, h4])
  have vd : val (h - (h + l) + l) = Model.roundAt fmt D := by
    rw [add_val fd, vd1]; congr 1; rw [hDd]; ring
  set dd := h - (h + l) + l with hdd
  -- the test: `e < |RN D|`
  have hlt := abs_lt_of_mag fe fd ht
  rw [vd, abs_of_nonneg he0] at hlt
  have ed := roundAt_err D
  rw [hu] at ed
  have hRD : |Model.roundAt fmt D| ≤ (1 + 1 / 2 ^ 53) * |D| + η := by
    have := abs_sub_abs_le_abs_sub (Model.roundAt fmt D) D
    linarith only [this, ed]
  -- `|D| > T`
  have hT0 : 0 ≤ T := (abs_nonneg _).trans hv
  have hD : T < |D| := by
    by_contra hc
    rw [not_lt] at hc
    have h6 : (1 + 1 / 2 ^ 53) * |D| ≤ (1 + 1 / 2 ^ 53) * T :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    have heT : T ≤ val e := by
      have : 0 ≤ 1 / 2 ^ 52 * val e := by positivity
      linarith only [he, this, hη]
    have h7 : 0 ≤ 1 / 2 ^ 53 * (val e - T) := mul_nonneg (by norm_num) (by linarith only [heT])
    linarith only [hlt, hRD, h6, he, h7, hη, hT0]
  have hd0 : val dd ≠ 0 := by
    intro h0
    rw [vd] at h0
    rw [h0, abs_zero] at hlt
    linarith only [hlt, he0]
  have sgn_p : 0 < val dd → 0 < D := by
    intro hp
    by_contra hc
    rw [not_lt] at hc
    have := Model.roundAt_mono fmt hc
    rw [roundAt_of_onGrid onGrid_zero, ← vd] at this
    linarith only [this, hp]
  have sgn_n : val dd < 0 → D < 0 := by
    intro hn
    by_contra hc
    rw [not_lt] at hc
    have := Model.roundAt_mono fmt hc
    rw [roundAt_of_onGrid onGrid_zero, ← vd] at this
    linarith only [this, hn]
  have hY0 : Y ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hYl
    have : 0 < A := lt_of_lt_of_le (by positivity) hlo'
    linarith only [hYl, this]
  refine ⟨fy, hY0, nearest_of_rn vy, ?_, signW_bits fd (fun h => absurd h hd0) sgn_p sgn_n⟩
  rw [abs_sub_comm]
  exact lt_of_le_of_lt hv hD

end Mathri.Erf
