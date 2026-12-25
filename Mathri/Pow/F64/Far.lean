/-
Results of the binary64 powers off the range of binary64: `2^X` for `X ≥ 1024` gives `+∞`, with the largest finite
value below, and for `X ≤ -1076` gives `+0`, with `2^-1074` above (`high_*`, `low_*`). For `|X| < 2^-56` it rounds to
`1`, and its ends are `1` and its neighbour on the side of `X` (`one_*`). `th_far`: the first term
`th = y·sh` of the kernels of `Mathri.Pow.F64.Fs` is within `|th|/127` of `X`, so it tells.
-/
module

public import Mathri.Pow.Spec
public import Mathri.Pow.F64.CR.FastLog
public import Mathri.F64.Interval
import Mathri.Pow.F64.CR.FastMul
import Mathri.Pow.F64.CR.DdMul
import Mathri.F64.EndsW
import Mathri.F64.EndsX
import Mathri.Exp2.F64.CR.Spec
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

abbrev w64 (w : ℕ) : Binary64 := ExecFloat.Binary.ofNatBits w

private theorem two_ge {X : ℝ} (h : 1024 ≤ X) : (2 : ℝ) ^ 1024 ≤ (2 : ℝ) ^ X := by
  have := Mathri.Real.two_rpow_le h
  rwa [show (1024 : ℝ) = ((1024 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int,
    show (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 by norm_cast] at this

private theorem two_le {X : ℝ} (h : X ≤ -1076) : (2 : ℝ) ^ X ≤ 2 ^ (-1076 : ℤ) := by
  have := Mathri.Real.two_rpow_le h
  rwa [show (-1076 : ℝ) = ((-1076 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int] at this

private theorem inf_pos (X : ℝ) : infOf64 ((2 : ℝ) ^ X) = w64 0x7ff0000000000000 := by
  unfold infOf64; rw [ite_eq_right (not_lt.2 (Mathri.Real.two_rpow_pos X).le)]

private theorem ulp0 (v : ℝ) : (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp v := by
  obtain ⟨c, hc, hu, -, -⟩ := ulp_spec v
  rw [hu]
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc

private theorem ovf_big : (2 : ℝ) ^ (-1076 : ℤ) < ovf64 := by
  rw [ovf64_def]
  have a : (2 : ℝ) ^ (-1076 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have b : (1 : ℝ) + 2 ^ 970 < 2 ^ 1024 := by norm_num
  linarith only [a, b]

theorem high_rn {X : ℝ} (h : 1024 ≤ X) : RN64 (w64 0x7ff0000000000000) ((2 : ℝ) ^ X) := by
  have V2 : ovf64 ≤ |(2 : ℝ) ^ X| := by
    rw [abs_of_pos (Mathri.Real.two_rpow_pos X), ovf64_def]
    have p : (0 : ℝ) ≤ 2 ^ 970 := by positivity
    linarith only [two_ge h, p]
  exact ⟨fun g => absurd g (not_lt.2 V2), fun _ => (inf_pos X).symm⟩

theorem high_close {X : ℝ} (p : ℤ) (h : 1024 ≤ X) : Close64 (w64 0x7ff0000000000000) ((2 : ℝ) ^ X) p := by
  refine .inr ⟨(inf_pos X).symm, ?_⟩
  rw [abs_of_pos (Mathri.Real.two_rpow_pos X), max64_def]
  have u := mul_nonneg (two_zpow_pos p).le ((two_zpow_pos _).le.trans (ulp0 ((2 : ℝ) ^ X)))
  have p : (0 : ℝ) < 2 ^ 971 := by positivity
  linarith only [two_ge h, p, u]

theorem high_in {X : ℝ} (h : 1024 ≤ X) :
    EnclX (w64 0x7fefffffffffffff) (w64 0x7ff0000000000000) ((2 : ℝ) ^ X) := by
  have o := of_decodes (w := 0x7fefffffffffffff) (q := 2 ^ 1024 - 2 ^ 971) (by decide +kernel)
  refine enclX_step64 (L := 0x7fefffffffffffff) (by norm_num) ?_ (.inl (by norm_num))
  rw [o.2]
  have p : (0 : ℝ) < 2 ^ 971 := by positivity
  push_cast
  linarith only [two_ge h, p]

private theorem zero64 : Fin64 (w64 0) ∧ val (w64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem half_min : (2 : ℝ) ^ (-1076 : ℤ) = 2 ^ (-1074 : ℤ) / 4 := by
  rw [show (-1076 : ℤ) = -1074 + -2 by norm_num, zpow_add₀ (by norm_num)]; norm_num

theorem low_rn {X : ℝ} (h : X ≤ -1076) : RN64 (w64 0) ((2 : ℝ) ^ X) := by
  have V0 := Mathri.Real.two_rpow_pos X
  have V1 := two_le h
  refine ⟨fun _ => ⟨zero64.1, ?_⟩, fun g => absurd g (not_le.2 ?_)⟩
  · obtain ⟨m, e, hm, -, he⟩ := onGrid_roundAt ((2 : ℝ) ^ X)
    rw [zero64.2, hm]
    have r := round_nearest onGrid_zero ((2 : ℝ) ^ X)
    rw [zero_sub, abs_neg] at r
    have a := abs_sub_abs_le_abs_sub (Model.roundAt fmt ((2 : ℝ) ^ X)) ((2 : ℝ) ^ X)
    have q := two_zpow_pos (-1074)
    have b : |Model.roundAt fmt ((2 : ℝ) ^ X)| < 2 ^ (-1074 : ℤ) := by
      rw [half_min] at V1
      rw [abs_of_pos V0] at r a
      generalize (2 : ℝ) ^ (-1074 : ℤ) = A at *
      linarith only [a, r, V1, q]
    rw [hm, abs_mul, abs_of_pos (two_zpow_pos e)] at b
    by_cases h0 : m = 0
    · rw [h0, Int.cast_zero, zero_mul]
    · have m1 : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      have := (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he).trans
        (le_mul_of_one_le_left (two_zpow_pos e).le m1)
      exact absurd b (not_lt.2 this)
  · rw [abs_of_pos V0]; exact V1.trans_lt ovf_big

theorem low_close {X : ℝ} {p : ℤ} (hp : 0 ≤ p) (h : X ≤ -1076) : Close64 (w64 0) ((2 : ℝ) ^ X) p := by
  have V0 := Mathri.Real.two_rpow_pos X
  refine .inl ⟨zero64.1, ?_⟩
  rw [zero64.2, zero_sub, abs_neg, abs_of_pos V0]
  have u := ulp0 ((2 : ℝ) ^ X)
  have q := two_zpow_pos (-1074)
  refine le_trans ?_ (le_mul_of_one_le_left (q.le.trans u) (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) hp))
  have := two_le h
  rw [half_min] at this
  generalize (2 : ℝ) ^ (-1074 : ℤ) = A at *
  linarith only [this, u, q]

theorem low_in {X : ℝ} (h : X ≤ -1076) : EnclX (w64 0) (w64 1) ((2 : ℝ) ^ X) := by
  have o := of_decodes (w := 1) (q := 1 / 2 ^ 1074) (by decide +kernel)
  have q := two_zpow_pos (-1074)
  refine enclX_step64 (L := 0) (by norm_num) (by rw [zero64.2]; exact Mathri.Real.two_rpow_pos X) (.inr ?_)
  rw [o.2, show ((1 / 2 ^ 1074 : ℚ) : ℝ) = 2 ^ (-1074 : ℤ) by rw [zpow_neg]; push_cast; rw [one_div]; norm_cast]
  have := two_le h
  rw [half_min] at this
  generalize (2 : ℝ) ^ (-1074 : ℤ) = A at *
  linarith only [this, q]

/-! ## Next to `1` -/

/-- `2^X` for a tiny `X`. -/
theorem one_rn {X : ℝ} (h : |X| < 1 / 2 ^ 56) : Model.roundAt fmt ((2 : ℝ) ^ X) = 1 :=
  Mathri.Exp2.roundAt_two_rpow_tiny64 h

theorem one_val : Fin64 (w64 0x3ff0000000000000) ∧ val (w64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- The neighbours of `1`. -/
theorem one_in {X : ℝ} (h : |X| < 1 / 2 ^ 56) :
    (0 < X → EnclX (w64 0x3ff0000000000000) (w64 0x3ff0000000000001) ((2 : ℝ) ^ X)) ∧
      (X < 0 → EnclX (w64 0x3fefffffffffffff) (w64 0x3ff0000000000000) ((2 : ℝ) ^ X)) := by
  have r := one_rn h
  have o1 := of_decodes (w := 0x3ff0000000000001) (q := 1 + 1 / 2 ^ 52) (by decide +kernel)
  have o0 := of_decodes (w := 0x3fefffffffffffff) (q := 1 - 1 / 2 ^ 53) (by decide +kernel)
  constructor
  · intro g
    refine enclX_step64 (L := 0x3ff0000000000000) (by norm_num) ?_ (.inr ?_)
    · change val (w64 0x3ff0000000000000) < _; rw [one_val.2]; exact Real.one_lt_rpow (by norm_num) g
    · by_contra hc
      have := Model.roundAt_mono fmt (not_lt.1 hc)
      rw [r, roundAt_of_onGrid (onGrid_val o1.1)] at this
      change val (w64 0x3ff0000000000001) ≤ 1 at this
      rw [o1.2] at this; norm_num at this
  · intro g
    refine enclX_step64 (L := 0x3fefffffffffffff) (by norm_num) ?_ (.inr ?_)
    · by_contra hc
      have := Model.roundAt_mono fmt (not_lt.1 hc)
      rw [r, roundAt_of_onGrid (onGrid_val o0.1)] at this
      change 1 ≤ val (w64 0x3fefffffffffffff) at this
      rw [o0.2] at this; norm_num at this
    · change _ < val (w64 0x3ff0000000000000); rw [one_val.2]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) g

theorem one_close {X : ℝ} {p : ℤ} (hp : 0 ≤ p) (h : |X| < 1 / 2 ^ 56) :
    Close64 (w64 0x3ff0000000000000) ((2 : ℝ) ^ X) p := by
  refine .inl ⟨one_val.1, ?_⟩
  have a : |Model.roundAt fmt ((2 : ℝ) ^ X) - (2 : ℝ) ^ X| ≤ ulp ((2 : ℝ) ^ X) / 2 := Model.abs_roundAt_sub_le fmt _
  rw [one_rn h] at a
  rw [one_val.2]
  have u := (two_zpow_pos _).le.trans (ulp0 ((2 : ℝ) ^ X))
  have := le_mul_of_one_le_left u (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) hp)
  linarith only [a, u, this]

/-! ## The first term of the kernels -/

open Mathri.Pow.F64.Fs in
/-- `th` tells `X`. -/
theorem th_far {y r s0 ll : Binary64} {L X : ℝ} (H : InL L r s0 ll) (fy : Fin64 y)
    (y1 : 1 / 2 ^ 70 ≤ |val y|) (y2 : |val y| ≤ 2 ^ 64) (hX : |X - val y * L| ≤ 1 / 2 ^ 90) :
    Fin64 (y * fsSh r s0) ∧ |X - val (y * fsSh r s0)| ≤ 1 / 127 * |val (y * fsSh r s0)| + 1 / 2 ^ 90 := by
  obtain ⟨g1, -, -, s1, s2, l1, l2, l3, -⟩ := fsLog_spec false H
  generalize fsSh r s0 = sh at *
  rw [cL, ite_eq_right (by decide)] at l2
  generalize fsLo false r s0 ll = lo at *
  have hy0 := abs_nonneg (val y)
  have hs0 := abs_nonneg (val sh)
  have m1 : |val y * val sh| = |val y| * |val sh| := abs_mul _ _
  have p1 : |val y * val sh| ≤ 2 ^ 64 * 1101 := by rw [m1]; exact mul_le_mul y2 s2 hs0 (by norm_num)
  have p2 : 1 / 2 ^ 70 * (1 / 2 ^ 62) ≤ |val y * val sh| := by
    rw [m1]; exact mul_le_mul y1 s1 (by positivity) hy0
  have fP : Fin64 (y * sh) := mul_fin fy g1 (Dd.big90 (p1.trans (by norm_num)))
  have eP := Dd.err_rel (roundAt_err (val y * val sh)) (le_trans (by norm_num) p2)
  rw [← mul_val fP] at eP
  refine ⟨fP, ?_⟩
  have a : |L - val sh| ≤ |val sh| * (1 / 2 ^ 7 + 1 / 2 ^ 20) := by
    have t := abs_sub (val lo) (val sh + val lo - L)
    rw [show val lo - (val sh + val lo - L) = L - val sh by ring] at t
    linarith only [t, l1, l2, l3, hs0]
  have b := mul_le_mul_of_nonneg_left a hy0
  rw [← abs_mul, mul_sub, ← mul_assoc, ← m1] at b
  have c := abs_sub_abs_le_abs_sub (val y * val sh) (val (y * sh))
  rw [abs_sub_comm] at c
  have d := abs_sub_le X (val y * L) (val (y * sh))
  have e := abs_sub_le (val y * L) (val y * val sh) (val (y * sh))
  rw [abs_sub_comm (val y * val sh)] at e
  linarith only [b, c, d, e, eP, hX, abs_nonneg (val y * val sh)]

/-- The bounds of `th` for a result off the range. -/
theorem x_high {X t : ℝ} (h : |X - t| ≤ 1 / 127 * |t| + 1 / 2 ^ 90) (ht : 1033 ≤ t) : 1024 ≤ X := by
  rw [abs_of_nonneg (by linarith only [ht] : 0 ≤ t)] at h
  linarith only [(abs_le.1 h).1, ht]

theorem x_low {X t : ℝ} (h : |X - t| ≤ 1 / 127 * |t| + 1 / 2 ^ 90) (ht : t ≤ -1085) : X ≤ -1076 := by
  rw [abs_of_nonpos (by linarith only [ht] : t ≤ 0)] at h
  linarith only [(abs_le.1 h).2, ht]

/-- The same for a closer `t`. -/
theorem x_high' {X t : ℝ} (h : |X - t| ≤ 1 / 2000 * |t| + 1 / 1000) (ht : 1025 ≤ t) : 1024 ≤ X := by
  rw [abs_of_nonneg (by linarith only [ht] : 0 ≤ t)] at h
  linarith only [(abs_le.1 h).1, ht]

theorem x_low' {X t : ℝ} (h : |X - t| ≤ 1 / 2000 * |t| + 1 / 1000) (ht : t ≤ -1077) : X ≤ -1076 := by
  rw [abs_of_nonpos (by linarith only [ht] : t ≤ 0)] at h
  linarith only [(abs_le.1 h).2, ht]

end Mathri.Pow.F64
