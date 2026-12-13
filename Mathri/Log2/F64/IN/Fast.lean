/-
The fast path of the binary64 `log2_in` (and `log_in`): from `h + l` within `K·|Y|` of `Y`
(`K ≤ 120·2^-69`: `37·2^-69` for `log2`, `60·2^-69` for `log`), `|l| ≤ 2^-11·|Y|`, when the test
`|d| > |y|·2^-62` passes, `y = RN(h + l)` and the word of `d = (h - y) + l` give an enclosure of
`Y` of either sign (`l64InFast_encl`), with no table-maker's dilemma.

`h - y` is exact (Sterbenz, on `-h` and `-y` for a negative `Y`), so `d = RN(D)` with
`D = h + l - y`. Past the test `|D| > 126·2^-69·|Y| > K·|Y|`: `D`, `d` and `Y - y` have one sign,
and `Y` is nearer to `h + l` than `y` is, so no binary64 lies between `y` and `Y`
(`Mathri.F64.gap_of_near`).
-/
module

public import Mathri.Log2.F64.IN.Fn
public import Mathri.Exp2.F64.IN.Fast
import Mathri.F64.Err
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A value of a kernel or its parts. -/
theorem big64 {v : ℝ} (h : |v| ≤ 2048) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (le_of_eq_of_le (by norm_num : (2048 : ℝ) = 2 ^ (11 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

/-- `u - v` is exact for `u`, `v` of one sign within a factor 2. -/
private theorem sterbenzS {u v : ℝ} (hu : OnGrid u) (hv : OnGrid v)
    (h : (0 < v ∧ u ≤ 2 * v ∧ v ≤ 2 * u) ∨ (v < 0 ∧ 2 * v ≤ u ∧ 2 * u ≤ v)) :
    Model.roundAt fmt (u - v) = u - v := by
  rcases h with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · exact sterbenz hu hv h1 h2
  · have := sterbenz (onGrid_neg hv) (onGrid_neg hu) (by linarith only [h2]) (by linarith only [h1])
    rwa [show -v - -u = u - v by ring] at this

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **The fast path encloses `Y` when its test passes.** -/
theorem l64InFast_encl {h l : Binary64} {Y K : ℝ} (fh : Fin64 h) (fl : Fin64 l) (hK : K ≤ 120 / 2 ^ 69)
    (hk : |val h + val l - Y| ≤ K * |Y|) (hl : |val l| ≤ 1 / 2 ^ 11 * |Y|)
    (hY : 1 / 2 ^ 55 ≤ |Y|) (hY1 : |Y| ≤ 1100)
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
  have fy : Fin64 (h + l) := add_fin fh fl (big64 (by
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
    have : η ≤ A / 2 ^ 145 := by linarith only [hη, hY]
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
  have fd1 : Fin64 (h - (h + l)) := sub_fin fh fy (big64 (by
    rw [abs_le]; constructor <;> linarith only [ey1, ey2, eyb, k1, k2, l1, l2, hKA, hY1, hA0]))
  have vd1 : val (h - (h + l)) = H - y := by
    rw [sub_val fd1]; exact sterbenzS (onGrid_val fh) (onGrid_val fy) hHy
  -- `d = RN(D)`
  set D := H + L - y with hDd
  have fd : Fin64 (h - (h + l) + l) := add_fin fd1 fl (big64 (by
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
  have fyE : Fin64 (Mathri.Exp2.absF (h + l) * d64 Mathri.Exp2.wE62) := mul_fin fay fE (big64 (by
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
    have : η ≤ A / 2 ^ 145 := by linarith only [hη, hY]
    linarith only [ht, eyE1, hy1, this, hY, hA0]
  have hD : 126 / 2 ^ 69 * A < |D| := by
    have : η ≤ A / 2 ^ 145 := by linarith only [hη, hY]
    by_contra hc
    rw [not_lt] at hc
    have h6 : (1 + 1 / 2 ^ 53) * |D| ≤ (1 + 1 / 2 ^ 53) * (126 / 2 ^ 69 * A) :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    linarith only [hbig, hRD, h6, this, hY, hA0]
  -- the sign of `d` is that of `D` and of `Y - y`
  have hηA : η ≤ A / 2 ^ 145 := by linarith only [hη, hY]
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

end Mathri.Log2
