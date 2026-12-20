/-
The selection of the binary64 `_in` programs (`Mathri.Atan.arc64InSel`) on a pair meeting
`ZivIn62` around a target down to `2^-61` (`ap_in_sel61`), for the tail of `atan2pi_in`, whose
target `a2G xpos inv (arctan Q)/π` reaches down to `2^-57.7`. The fast enclosure
(`fast_encl61`) is `Mathri.Log2.l64InFast_encl` with the floor `2^-61` in place of `2^-55`: the
proof is unchanged (the floor only keeps the subnormal step `η` far below the target).
-/
module

public import Mathri.Atanpi.F64.MulZ
public import Mathri.Atan.F64.IN.Fn
import Mathri.Log2.F64.IN.Fast
import Mathri.F64.Err
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (arc64InSel)

private theorem sterbenzS {u v : ℝ} (hu : OnGrid u) (hv : OnGrid v)
    (h : (0 < v ∧ u ≤ 2 * v ∧ v ≤ 2 * u) ∨ (v < 0 ∧ 2 * v ≤ u ∧ 2 * u ≤ v)) :
    Model.roundAt fmt (u - v) = u - v := by
  rcases h with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · exact sterbenz hu hv h1 h2
  · have := sterbenz (onGrid_neg hv) (onGrid_neg hu) (by linarith only [h2]) (by linarith only [h1])
    rwa [show -v - -u = u - v by ring] at this

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- `Mathri.Log2.l64InFast_encl` from the floor `2^-61`. -/
private theorem fast_encl61 {h l : Binary64} {Y K : ℝ} (fh : Fin64 h) (fl : Fin64 l) (hK : K ≤ 120 / 2 ^ 69)
    (hk : |val h + val l - Y| ≤ K * |Y|) (hl : |val l| ≤ 1 / 2 ^ 11 * |Y|)
    (hY : 1 / 2 ^ 61 ≤ |Y|) (hY1 : |Y| ≤ 1100)
    (ht : Mathri.Exp2.absF (h + l) * d64 Mathri.Exp2.wE62 < Mathri.Exp2.absF (h - (h + l) + l)) :
    Encl (endsSF (h + l) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h - (h + l) + l)))).1
      (endsSF (h + l) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h - (h + l) + l)))).2 Y := by
  set H := val h with hH
  set L := val l with hL
  set A := |Y| with hA
  have hA0 : 0 ≤ A := abs_nonneg Y
  have hu := Mathri.F64.u_val
  have hη := Mathri.F64.η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hKA : K * A ≤ 120 / 2 ^ 69 * A := mul_le_mul_of_nonneg_right hK hA0
  obtain ⟨k1, k2⟩ := abs_le.1 hk
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  -- `y = RN(H + L)`
  have fy : Fin64 (h + l) := add_fin fh fl (Mathri.Log2.big64 (by
    rw [abs_le]; constructor <;> linarith only [k1, k2, hKA, hY1, hA0, abs_le.1 (le_refl |Y|)]))
  have vy : val (h + l) = Model.roundAt fmt (H + L) := add_val fy
  set y := val (h + l) with hyd
  have ey := roundAt_err (H + L)
  rw [← vy, hu] at ey
  have hHL : |H + L| ≤ 2 * A := by
    have := abs_sub_abs_le_abs_sub (H + L) Y
    linarith only [this, hk, hKA, hA0]
  obtain ⟨ey1, ey2⟩ := abs_le.1 ey
  have eyb : 1 / 2 ^ 53 * |H + L| + η ≤ A / 2 ^ 51 := by
    have : η ≤ A / 2 ^ 139 := by linarith only [hη, hY]
    linarith only [hHL, this, hA0]
  -- `h - y` is exact
  have hYs : (0 < Y ∧ A = Y) ∨ (Y < 0 ∧ A = -Y) := by
    rcases lt_or_gt_of_ne (show Y ≠ 0 by intro h0; rw [hA, h0, abs_zero] at hY; norm_num at hY)
      with h0 | h0
    · exact .inr ⟨h0, abs_of_neg h0⟩
    · exact .inl ⟨h0, abs_of_pos h0⟩
  have hHy : (0 < y ∧ H ≤ 2 * y ∧ y ≤ 2 * H) ∨ (y < 0 ∧ 2 * y ≤ H ∧ 2 * H ≤ y) := by
    rcases hYs with ⟨h0, hAY⟩ | ⟨h0, hAY⟩
    · left; refine ⟨?_, ?_, ?_⟩ <;> linarith only [ey1, ey2, eyb, k1, k2, l1, l2, hKA, hAY, hY]
    · right; refine ⟨?_, ?_, ?_⟩ <;> linarith only [ey1, ey2, eyb, k1, k2, l1, l2, hKA, hAY, hY]
  have fd1 : Fin64 (h - (h + l)) := sub_fin fh fy (Mathri.Log2.big64 (by
    rw [abs_le]; constructor <;> linarith only [ey1, ey2, eyb, k1, k2, l1, l2, hKA, hY1, hA0]))
  have vd1 : val (h - (h + l)) = H - y := by
    rw [sub_val fd1]; exact sterbenzS (onGrid_val fh) (onGrid_val fy) hHy
  -- `d = RN(D)`
  set D := H + L - y with hDd
  have fd : Fin64 (h - (h + l) + l) := add_fin fd1 fl (Mathri.Log2.big64 (by
    rw [vd1, abs_le]; constructor <;> linarith only [ey1, ey2, eyb, l1, l2, hY1, hA0]))
  have vd : val (h - (h + l) + l) = Model.roundAt fmt D := by
    rw [add_val fd, vd1]; congr 1; rw [hDd]; ring
  set dd := h - (h + l) + l with hdd
  -- the test
  obtain ⟨fE, vE⟩ := Mathri.Exp2.wE62_spec
  obtain ⟨fay, vay⟩ := Mathri.Exp2.absF_spec fy
  obtain ⟨fad, vad⟩ := Mathri.Exp2.absF_spec fd
  have hy1 : A - A / 2 ^ 50 ≤ |y| := by
    rcases hYs with ⟨h0, hAY⟩ | ⟨h0, hAY⟩
    · have : 0 < y := by linarith only [ey1, eyb, k1, l1, hKA, hAY, hY]
      rw [abs_of_pos this]; linarith only [ey1, eyb, k1, hKA, hAY, hA0]
    · have : y < 0 := by linarith only [ey2, eyb, k2, l2, hKA, hAY, hY]
      rw [abs_of_neg this]; linarith only [ey2, eyb, k2, hKA, hAY, hA0]
  have hy2 : |y| ≤ 2 * A + 1 := by
    have := abs_sub_abs_le_abs_sub y (H + L)
    linarith only [ey, hHL, eyb, this, hA0, hY1]
  have fyE : Fin64 (Mathri.Exp2.absF (h + l) * d64 Mathri.Exp2.wE62) := mul_fin fay fE (Mathri.Log2.big64 (by
    rw [vay, vE, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 62)]
    linarith only [hy2, hY1, abs_nonneg y]))
  have eyE := roundAt_err (|y| * (1 / 2 ^ 62))
  rw [← vay, ← vE, ← mul_val fyE, hu, vay, vE, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |y| * (1 / 2 ^ 62))]
    at eyE
  rw [← hyd] at eyE
  obtain ⟨eyE1, -⟩ := abs_le.1 eyE
  rw [lt_iff fyE fad, vad, vd] at ht
  -- `|D| > 48·2^-69·|Y|`
  have ed := roundAt_err D
  rw [hu] at ed
  obtain ⟨ed1, ed2⟩ := abs_le.1 ed
  have hRD : |Model.roundAt fmt D| ≤ (1 + 1 / 2 ^ 53) * |D| + η := by
    have := abs_sub_abs_le_abs_sub (Model.roundAt fmt D) D
    linarith only [this, ed]
  have hbig : A * (127 / 2 ^ 69) < |Model.roundAt fmt D| := by
    have : η ≤ A / 2 ^ 139 := by linarith only [hη, hY]
    linarith only [ht, eyE1, hy1, this, hY, hA0]
  have hD : 126 / 2 ^ 69 * A < |D| := by
    have : η ≤ A / 2 ^ 139 := by linarith only [hη, hY]
    by_contra hc
    rw [not_lt] at hc
    have h6 : (1 + 1 / 2 ^ 53) * |D| ≤ (1 + 1 / 2 ^ 53) * (126 / 2 ^ 69 * A) :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    linarith only [hbig, hRD, h6, this, hY, hA0]
  -- the sign of `d` is that of `D` and of `Y - y`
  have hηA : η ≤ A / 2 ^ 139 := by linarith only [hη, hY]
  have hd0 : val dd ≠ 0 := by
    rw [vd]; intro h0; rw [h0, abs_zero] at hbig
    linarith only [hbig, hA0, hY]
  have hYy : Y - y = D - (H + L - Y) := by rw [hDd]; ring
  have sp : 0 < val dd → 0 < Y - y := by
    intro hp
    rw [vd] at hp
    have hDp : 0 < D := by
      by_contra hc; rw [not_lt] at hc
      rw [abs_of_nonpos hc] at ed2 hD
      rw [abs_of_pos hp] at hbig
      linarith only [ed2, hbig, hc, hηA, hA0, hY]
    rw [abs_of_pos hDp] at hD
    rw [hYy]; linarith only [hD, k1, k2, hKA]
  have sn : val dd < 0 → Y - y < 0 := by
    intro hn
    rw [vd] at hn
    have hDn : D < 0 := by
      by_contra hc; rw [not_lt] at hc
      rw [abs_of_nonneg hc] at ed1 hD
      rw [abs_of_neg hn] at hbig
      linarith only [ed1, hbig, hc, hηA, hA0, hY]
    rw [abs_of_neg hDn] at hD
    rw [hYy]; linarith only [hD, k1, k2, hKA]
  have se := signW_of_val fd hd0 sp sn
  -- no binary64 between `y` and `Y`
  have gap : Gap (h + l) Y := gap_of_near (nearest_of_rn vy) (by
    rw [abs_sub_comm, show H + L - val (h + l) = D from rfl]
    linarith only [hk, hKA, hD, hY, hA0])
  have hy0 : val (h + l) ≠ 0 := by
    intro h0
    have : |y| = 0 := by rw [hyd, h0, abs_zero]
    linarith only [hy1, hY, this]
  exact ends_encl_gapS fy hy0 se gap

/-- **The selection encloses `Y`** from `ZivIn62 k Y`, `2^-61 ≤ |Y| ≤ 1100`, and an accurate
path's result `ca` whose ends enclose `Y`. -/
theorem ap_in_sel61 {k : Binary64 × Binary64} {Y : ℝ} (hz : ZivIn62 k Y) (hY : 1 / 2 ^ 61 ≤ |Y|)
    (hY1 : |Y| ≤ 1100) {ca : Binary64}
    (hca : Encl (endsSF ca (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ca))).1
      (endsSF ca (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ca))).2 Y) :
    Encl (endsSF (arc64InSel k ca).1 (arc64InSel k ca).2).1
      (endsSF (arc64InSel k ca).1 (arc64InSel k ca).2).2 Y := by
  obtain ⟨fh, fl, hk, hl, -, -⟩ := hz
  by_cases ht : Mathri.Exp2.absF (k.1 + k.2) * d64 Mathri.Exp2.wE62 <
      Mathri.Exp2.absF (k.1 - (k.1 + k.2) + k.2)
  · rw [show arc64InSel k ca = (k.1 + k.2,
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (k.1 - (k.1 + k.2) + k.2))) from ite_eq_left ht]
    exact fast_encl61 fh fl (K := 37 / 2 ^ 68) (by norm_num) hk
      (le_trans hl (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) hY hY1 ht
  · rw [show arc64InSel k ca = Mathri.Log2.withBits ca from ite_eq_right ht]
    exact hca

end Mathri.Atanpi
