/-
The branch `|x| < 2^-26` of `mathri_exp2f_cr_cp`: `rnd(1 + x)`, with the sum in binary64 in the
mode `m`, is the rounding of `2^x` in `m`.

`2^x` lies within `2^-25` of 1, in the cell `(1, 1 + 2^-24)` of the 25-bit grid for `x > 0` and
`(1 - 2^-25, 1)` for `x < 0`; the binary64 sum lies in `[1, 1 + 2^-26]` or `[1 - 2^-26, 1]`. Where
the mode rounds toward 1, both ends of that interval round to 1, and so does the sum (it is
monotone); otherwise the sum is past `1 + x`, strictly inside the cell of `2^x`.
-/
module

public import Mathri.Exp2.F32.CR.CellPoly.Fn
public import Mathri.F64.ModeRound
import Mathri.F32.Cell
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq
open Mathri.IR (Mode)

private theorem two_rpow_near_one {X : ℝ} (h : |X| < 1 / 2 ^ 26) :
    |(2 : ℝ) ^ X - 1| < 1 / 2 ^ 25 := by
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hy : |X * Real.log 2| < 1 / 2 ^ 26 := by
    rw [abs_mul, abs_of_pos hl0]
    calc |X| * Real.log 2 ≤ |X| * 1 := mul_le_mul_of_nonneg_left hl1.le (abs_nonneg X)
      _ < 1 / 2 ^ 26 := by rw [mul_one]; exact h
  rw [Mathri.Real.two_rpow_eq]
  calc |Real.exp (X * Real.log 2) - 1| ≤ 2 * |X * Real.log 2| :=
        Real.abs_exp_sub_one_le (by linarith only [hy])
    _ < 1 / 2 ^ 25 := by linarith only [hy]

private theorem roundAt32_grid (m : Mode) {g : ℝ} (h : F32.OnGrid g) :
    Model.roundAt F32.fmt g m = g :=
  Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff g).2 h) m

private theorem grid32_one : F32.OnGrid 1 := ⟨1, 0, by norm_num, by norm_num, by norm_num⟩

private theorem grid64 (k : ℤ) (hk : |k| < 2 ^ 53) : OnGrid ((k : ℝ) * 2 ^ (-26 : ℤ)) :=
  ⟨k, -26, rfl, hk, by norm_num⟩

private theorem le_up (z : ℝ) : z ≤ Model.roundAt fmt z .up := by
  rw [Model.roundAt_eq_round]; exact (round_ceil_point z).2.1

private theorem le_away {z : ℝ} (hz : 0 ≤ z) : z ≤ Model.roundAt fmt z .away := by
  rw [Model.roundAt_away, round_congr (rnd' := ceilRound)
    (awayRound_eq_ceil (scaledMantissa_nonneg hz))]
  exact (round_ceil_point z).2.1

private theorem down_le (z : ℝ) : Model.roundAt fmt z .down ≤ z := by
  rw [Model.roundAt_eq_round]; exact (round_floor_point z).2.1

private theorem tz_le {z : ℝ} (hz : 0 ≤ z) : Model.roundAt fmt z .towardZero ≤ z := by
  rw [Model.roundAt_towardZero, round_congr (rnd' := floorRound)
    (truncRound_eq_floor (scaledMantissa_nonneg hz))]
  exact (round_floor_point z).2.1

private abbrev n0 : ℕ := 127 * 2 ^ 24

private theorem g_n0 : F32.g25 n0 = 1 := by unfold F32.g25; norm_num
private theorem g_n0p1 : F32.g25 (n0 + 1) = 1 + 1 / 2 ^ 24 := by unfold F32.g25; norm_num
private theorem g_n0p2 : F32.g25 (n0 + 2) = 1 + 1 / 2 ^ 23 := by unfold F32.g25; norm_num
private theorem g_n0m1 : F32.g25 (n0 - 1) = 1 - 1 / 2 ^ 25 := by unfold F32.g25; norm_num
private theorem g_n0m2 : F32.g25 (n0 - 2) = 1 - 1 / 2 ^ 24 := by unfold F32.g25; norm_num

/-- For `0 < X < 2^-26`, `v` with `1 ≤ v ≤ 1 + 2^-26` (and `1 + X ≤ v` where the mode rounds up)
rounds like `2^X`. -/
private theorem tiny_pos (m : Mode) {X v : ℝ} (hX0 : 0 < X) (hX : X < 1 / 2 ^ 26)
    (hv1 : 1 ≤ v) (hv2 : v ≤ 1 + 1 / 2 ^ 26) (hup : m = .up ∨ m = .away → 1 + X ≤ v) :
    Model.roundAt F32.fmt v m = Model.roundAt F32.fmt ((2 : ℝ) ^ X) m := by
  have ht := abs_lt.1 (two_rpow_near_one (abs_lt.2 ⟨by linarith only [hX0], hX⟩))
  have h1 : 1 < (2 : ℝ) ^ X := by
    have := Mathri.Real.two_rpow_lt hX0; rwa [Real.rpow_zero] at this
  have c1 : F32.g25 n0 < (2 : ℝ) ^ X := by rw [g_n0]; exact h1
  have c2 : (2 : ℝ) ^ X < F32.g25 (n0 + 1) := by rw [g_n0p1]; linarith only [ht.2]
  rw [F32.roundAt_cell m n0 c1 c2]
  have e1 : Model.roundAt F32.fmt 1 m = 1 := roundAt32_grid m grid32_one
  -- the top end of the sum's interval, strictly inside the cell
  have d1 : F32.g25 n0 < 1 + 1 / 2 ^ 26 := by rw [g_n0]; norm_num
  have d2 : (1 : ℝ) + 1 / 2 ^ 26 < F32.g25 (n0 + 1) := by rw [g_n0p1]; norm_num
  have sandwich : F32.g25 (F32.cellSel m n0) = 1 →
      Model.roundAt F32.fmt v m = F32.g25 (F32.cellSel m n0) := by
    intro hs
    have a := Model.roundAt_mono F32.fmt hv1 m
    have b := Model.roundAt_mono F32.fmt hv2 m
    rw [e1] at a
    rw [F32.roundAt_cell m n0 d1 d2, hs] at b
    rw [hs]; exact le_antisymm b a
  have inside : 1 < v → Model.roundAt F32.fmt v m = F32.g25 (F32.cellSel m n0) :=
    fun h => F32.roundAt_cell m n0 (by rw [g_n0]; exact h) (by rw [g_n0p1]; linarith only [hv2])
  have hd : n0 - n0 % 2 = n0 := by norm_num
  have hn : n0 + n0 % 2 = n0 := by norm_num
  cases m with
  | down => exact sandwich (by simp only [F32.cellSel]; rw [hd, g_n0])
  | towardZero => exact sandwich (by simp only [F32.cellSel]; rw [hd, g_n0])
  | nearest => exact sandwich (by simp only [F32.cellSel]; rw [hn, g_n0])
  | nearestAway => exact sandwich (by simp only [F32.cellSel]; rw [hn, g_n0])
  | up => exact inside (by linarith only [hup (Or.inl rfl), hX0])
  | away => exact inside (by linarith only [hup (Or.inr rfl), hX0])

/-- For `-2^-26 < X < 0`, `v` with `1 - 2^-26 ≤ v ≤ 1` (and `v ≤ 1 + X` where the mode rounds
down) rounds like `2^X`. -/
private theorem tiny_neg (m : Mode) {X v : ℝ} (hX0 : X < 0) (hX : -(1 / 2 ^ 26) < X)
    (hv1 : 1 - 1 / 2 ^ 26 ≤ v) (hv2 : v ≤ 1) (hdn : m = .down ∨ m = .towardZero → v ≤ 1 + X) :
    Model.roundAt F32.fmt v m = Model.roundAt F32.fmt ((2 : ℝ) ^ X) m := by
  have ht := abs_lt.1 (two_rpow_near_one (abs_lt.2 ⟨hX, by linarith only [hX0]⟩))
  have h1 : (2 : ℝ) ^ X < 1 := by
    have := Mathri.Real.two_rpow_lt hX0; rwa [Real.rpow_zero] at this
  have c1 : F32.g25 (n0 - 1) < (2 : ℝ) ^ X := by rw [g_n0m1]; linarith only [ht.1]
  have c2 : (2 : ℝ) ^ X < F32.g25 (n0 - 1 + 1) := by
    rw [show n0 - 1 + 1 = n0 by norm_num, g_n0]; exact h1
  rw [F32.roundAt_cell m (n0 - 1) c1 c2]
  have e1 : Model.roundAt F32.fmt 1 m = 1 := roundAt32_grid m grid32_one
  have d1 : F32.g25 (n0 - 1) < 1 - 1 / 2 ^ 26 := by rw [g_n0m1]; norm_num
  have d2 : (1 : ℝ) - 1 / 2 ^ 26 < F32.g25 (n0 - 1 + 1) := by
    rw [show n0 - 1 + 1 = n0 by norm_num, g_n0]; norm_num
  have sandwich : F32.g25 (F32.cellSel m (n0 - 1)) = 1 →
      Model.roundAt F32.fmt v m = F32.g25 (F32.cellSel m (n0 - 1)) := by
    intro hs
    have a := Model.roundAt_mono F32.fmt hv1 m
    have b := Model.roundAt_mono F32.fmt hv2 m
    rw [e1] at b
    rw [F32.roundAt_cell m (n0 - 1) d1 d2, hs] at a
    rw [hs]; exact le_antisymm b a
  have inside : v < 1 → Model.roundAt F32.fmt v m = F32.g25 (F32.cellSel m (n0 - 1)) :=
    fun h => F32.roundAt_cell m (n0 - 1) (by rw [g_n0m1]; linarith only [hv1])
      (by rw [show n0 - 1 + 1 = n0 by norm_num, g_n0]; exact h)
  have hsel : (n0 - 1) - (n0 - 1) % 2 + 2 = n0 := by norm_num
  have hseln : (n0 - 1) + (n0 - 1) % 2 = n0 := by norm_num
  cases m with
  | up => exact sandwich (by simp only [F32.cellSel]; rw [hsel, g_n0])
  | away => exact sandwich (by simp only [F32.cellSel]; rw [hsel, g_n0])
  | nearest => exact sandwich (by simp only [F32.cellSel]; rw [hseln, g_n0])
  | nearestAway => exact sandwich (by simp only [F32.cellSel]; rw [hseln, g_n0])
  | down => exact inside (by linarith only [hdn (Or.inl rfl), hX0])
  | towardZero => exact inside (by linarith only [hdn (Or.inr rfl), hX0])

/-- **The branch `|x| < 2^-26`**: `rnd(1 + x)` is the rounding of `2^x` in the mode `m`. -/
theorem e2CP_tiny (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hs : |F32.val x| < 1 / 2 ^ 26) :
    F32.IsRound m ((2 : ℝ) ^ F32.val x) (rndM m (add64M m (f64w wOne64) (extM m x))) := by
  obtain ⟨h1f, h1v⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  obtain ⟨hxf, hxv⟩ := extM_spec m hx
  set X := F32.val x
  have hX := abs_lt.1 hs
  obtain ⟨hsf, hsv⟩ := addM_spec m h1f hxf (by
    rw [h1v, hxv]; push_cast
    have h3 : (1 : ℝ) / 2 ^ 26 ≤ 1 := by norm_num
    calc |1 + X| ≤ |(1 : ℝ)| + |X| := abs_add_le _ _
      _ ≤ 2 := by rw [abs_one]; linarith only [hs, h3]
      _ = 2 ^ (1 : ℤ) := by norm_num
      _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  rw [h1v, hxv] at hsv
  push_cast at hsv
  set v := val (add64M m (f64w wOne64) (extM m x)) with hvdef
  -- the sum's interval, from the binary64 grid points around `1 + X`
  have hg1 : OnGrid (1 : ℝ) := ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
  have hgp : OnGrid ((1 : ℝ) + 1 / 2 ^ 26) := by
    have := grid64 (2 ^ 26 + 1) (by norm_num); push_cast at this
    rw [show (1 : ℝ) + 1 / 2 ^ 26 = 67108865 * 2 ^ (-26 : ℤ) by norm_num]; norm_num at this ⊢
    exact this
  have hgm : OnGrid ((1 : ℝ) - 1 / 2 ^ 26) := by
    have := grid64 (2 ^ 26 - 1) (by norm_num); push_cast at this
    rw [show (1 : ℝ) - 1 / 2 ^ 26 = 67108863 * 2 ^ (-26 : ℤ) by norm_num]; norm_num at this ⊢
    exact this
  have mono : ∀ a b : ℝ, a ≤ 1 + X → 1 + X ≤ b → OnGrid a → OnGrid b → a ≤ v ∧ v ≤ b := by
    intro a b ha hb ga gb
    rw [hsv]
    exact ⟨(roundAtM_of_onGrid m ga).symm.le.trans (Model.roundAt_mono fmt ha m),
      (Model.roundAt_mono fmt hb m).trans (roundAtM_of_onGrid m gb).le⟩
  have heq : Model.roundAt F32.fmt v m = Model.roundAt F32.fmt ((2 : ℝ) ^ X) m := by
    rcases lt_trichotomy X 0 with hn | h0 | hp
    · obtain ⟨a, b⟩ := mono _ _ (by linarith only [hX.1]) (by linarith only [hn]) hgm hg1
      refine tiny_neg m hn hX.1 a b ?_
      rintro (rfl | rfl)
      · rw [hsv]; exact down_le _
      · rw [hsv]; exact tz_le (by linarith only [hX.1])
    · have hv : v = 1 := by rw [hsv, h0, add_zero]; exact roundAtM_of_onGrid m hg1
      rw [hv, h0, Real.rpow_zero]
    · obtain ⟨a, b⟩ := mono _ _ (by linarith only [hp]) (by linarith only [hX.2]) hg1 hgp
      refine tiny_pos m hp hX.2 a b ?_
      rintro (rfl | rfl)
      · rw [hsv]; exact le_up _
      · rw [hsv]; exact le_away (by linarith only [hp])
  have hvpos : 0 < v := by
    rcases le_or_gt 0 X with h | h
    · obtain ⟨a, -⟩ := mono 1 (1 + 1 / 2 ^ 26) (by linarith only [h]) (by linarith only [hX.2]) hg1 hgp
      linarith only [a]
    · obtain ⟨a, -⟩ := mono _ 1 (by linarith only [hX.1]) (by linarith only [h]) hgm hg1
      have : (0 : ℝ) < 1 - 1 / 2 ^ 26 := by norm_num
      linarith only [a, this]
  have hvmax : v ≤ F32.maxR := by
    obtain ⟨-, b⟩ := mono _ (1 + 1 / 2 ^ 26) (by linarith only [hX.1]) (by linarith only [hX.2])
      hgm hgp
    refine b.trans ?_
    rw [F32.maxR, F32.posMax_eq]; norm_num
  exact rndM_isRound m hsf hvpos hvmax (Mathri.Real.two_rpow_pos X) heq

end Mathri.Exp2
