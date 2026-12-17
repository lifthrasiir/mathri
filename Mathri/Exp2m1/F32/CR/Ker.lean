/-
The kernel of `mathri_exp2m1f_cr` rounds `2^x - 1` correctly in every mode (`ker_isRound`), for a
finite `x ≠ 0` with `-25 ≤ x < 128` that the axiom does not list:

* at an integer up to `53` the kernel is exactly `2^x - 1` (`mainM_int`);
* elsewhere it lies within the axiom's `b(x)` of `2^x - 1` (`tinyM_spec`: `2^-51·|2^x - 1|` for
  `|x| < 2^-7`; `mainM_spec`: `2^-47·|2^x - 1|`), so its magnitude lies in the cell of
  `|2^x - 1|`, with its sign (`Mathri.F32.isRound_of_cell_signed`).
-/
module

public import Mathri.Exp2m1.F32.MainInt
public import Mathri.Exp2m1.F32.CR.TMD
public import Mathri.F32.Directed
import Mathri.F32.CellNeg
import Mathri.F64.ModeRound
import Mathri.Exp2.F32.Spec
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.F32.Cmp
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 FloatLib.Floats Mathri.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The sign of `2^x - 1` is that of `x`. -/
theorem sub_one_neg_iff (X : ℝ) : (2 : ℝ) ^ X - 1 < 0 ↔ X < 0 := by
  constructor
  · intro h; by_contra hc; push Not at hc
    have : (2 : ℝ) ^ (0 : ℝ) ≤ 2 ^ X := two_rpow_le hc
    rw [Real.rpow_zero] at this; linarith
  · intro h
    have : (2 : ℝ) ^ X < 2 ^ (0 : ℝ) := two_rpow_lt h
    rw [Real.rpow_zero] at this; linarith

theorem sub_one_ne_zero {X : ℝ} (h : X ≠ 0) : (2 : ℝ) ^ X - 1 ≠ 0 := by
  rcases h.lt_or_gt with h | h
  · exact ((sub_one_neg_iff X).2 h).ne
  · intro h0
    have : (2 : ℝ) ^ (0 : ℝ) < 2 ^ X := two_rpow_lt h
    rw [Real.rpow_zero] at this; linarith

/-- Within `2^-47·|2^x - 1|` of `2^x - 1`, for `x < 128` a binary32: in binary32's range. -/
theorem range47 {X y : ℝ} (hX : X ≤ 128 - 1 / 2 ^ 17)
    (hy : |y - ((2 : ℝ) ^ X - 1)| ≤ 1 / 2 ^ 47 * |(2 : ℝ) ^ X - 1|) : |y| ≤ F32.maxR := by
  have hE := two_rpow_pos X
  rcases le_or_gt 0 ((2 : ℝ) ^ X - 1) with h0 | h0
  · rw [abs_of_nonneg h0] at hy
    have h1 : |(y + 1) - (2 : ℝ) ^ X| ≤ 1 / 2 ^ 45 * (2 : ℝ) ^ X := by
      have e : (y + 1) - (2 : ℝ) ^ X = y - ((2 : ℝ) ^ X - 1) := by ring
      rw [e]; refine hy.trans ?_; nlinarith
    have h2 := Mathri.Exp2.e2_range45 hX h1
    have hy0 : 0 ≤ y := by
      have := (abs_le.1 hy).1; nlinarith
    rw [abs_of_nonneg hy0]
    rw [abs_of_nonneg (by linarith)] at h2
    exact (by linarith : y ≤ y + 1).trans h2
  · rw [abs_of_neg h0] at hy
    have : |y| ≤ 2 := by
      have := abs_le.1 hy; rw [abs_le]; constructor <;> nlinarith
    exact this.trans (by rw [F32.maxR, F32.posMax_eq]; norm_num)

/-- **A result within `b` of `F`**, with `F ± b` in one cell: `rnd` of it rounds like `F`. -/
theorem isRound_of_b (m : Mode) {y : Binary64} (fy : Fin64 y) {F b : ℝ} {n : ℕ}
    (hb : |val y - F| ≤ b) (hbF : b ≤ |F| / 2) (hmax : |val y| ≤ F32.maxR)
    (h1 : F32.g25 n < |F| - b) (h2 : |F| + b < F32.g25 (n + 1)) :
    F32.IsRound m F (rndM m y) := by
  have hg := Mathri.CellPoly.g25_nonneg n
  have hF0 : 0 < |F| := by have := abs_nonneg (val y - F); linarith
  have hyF := abs_le.1 hb
  have hs : val y < 0 ↔ F < 0 := by
    rcases lt_or_gt_of_ne (abs_pos.1 hF0) with h | h
    · rw [abs_of_neg h] at hbF; exact ⟨fun _ => h, fun _ => by linarith⟩
    · rw [abs_of_pos h] at hbF; exact ⟨fun h' => by linarith, fun h' => by linarith⟩
  have hy1 : |F| - b ≤ |val y| := by
    have := abs_sub_abs_le_abs_sub F (val y); rw [abs_sub_comm] at hb; linarith
  have hy2 : |val y| ≤ |F| + b := by
    have := abs_sub_abs_le_abs_sub (val y) F; linarith
  have hy0 : val y ≠ 0 := by
    intro h; rw [h, abs_zero] at hy1; linarith
  exact F32.isRound_of_cell_signed m n fy hy0 hs hmax (by linarith) (by linarith)
    (by linarith) (by linarith)

/-- **An exact result** `F ≠ 0` in binary32's range: `rnd` of it rounds like `F`. -/
theorem isRound_exact (m : Mode) {y : Binary64} (fy : Fin64 y) {F : ℝ} (hy : val y = F)
    (hF0 : F ≠ 0) (hmax : |F| ≤ F32.maxR) : F32.IsRound m F (rndM m y) := by
  rcases lt_or_gt_of_ne hF0 with h | h
  · exact rndM_isRound_neg m fy (by rw [hy]; exact h)
      (by rw [hy]; linarith [(abs_le.1 hmax).1]) h (by rw [hy])
  · exact rndM_isRound m fy (by rw [hy]; exact h) (by rw [hy]; linarith [(abs_le.1 hmax).2]) h
      (by rw [hy])

set_option maxHeartbeats 1000000 in
/-- **The kernel's cases**: for a finite `x ≠ 0` with `-25 ≤ x < 128` that the axiom does not
list, `rnd` of the kernel rounds `2^x - 1` like `2^x - 1` in the mode `m`. -/
theorem ker_isRound {near : List (ℕ × ℕ)} (hax : Mathri.TMD.Exp2m1fCell near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0) (hlo : -25 ≤ F32.val x)
    (hhi : F32.val x < 128) (hl : near.lookup (ExecFloat.Binary.toNatBits x) = none) :
    F32.IsRound m ((2 : ℝ) ^ F32.val x - 1) (rndM m (kerM m x)) := by
  have hX128 := Mathri.Exp2.f32_lt_128 hx hhi
  have hw := F32.bits32_lt x
  have hc := F32.word_cmp32 hx (c := 0x3c000000) (by norm_num)
  have hcv : F32.wordAbs32 0x3c000000 = 1 / 128 := by unfold F32.wordAbs32; norm_num
  rw [hcv] at hc
  have hF0 := sub_one_ne_zero hx0
  -- an integer up to 53: exact
  by_cases hint : ∃ N : ℤ, N ≤ 53 ∧ F32.val x = N
  · obtain ⟨N, hN53, hN⟩ := hint
    have hN0 : N ≠ 0 := by rintro rfl; exact hx0 (by rw [hN]; simp)
    have hN1 : -25 ≤ N := by
      have : (-25 : ℝ) ≤ N := by rw [← hN]; exact hlo
      exact_mod_cast this
    have hk : kerM m x = mainM m (extM m x) := by
      unfold kerM
      rw [F32.word_abs_toNat _ hw, show (BitVec.ofNat 32 wTiny32).toNat = 0x3c000000 from rfl,
        ite_eq_right]
      intro hs
      have h1 := hc.1 hs
      have : (1 : ℝ) ≤ |(N : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN0
      rw [hN] at h1; linarith
    obtain ⟨fy, vy⟩ := mainM_int m hx hN hN0 hN1 hN53
    rw [hk]
    have hF : (2 : ℝ) ^ F32.val x - 1 = (2 : ℝ) ^ N - 1 := by rw [hN, two_rpow_int]
    rw [hF]
    exact isRound_exact m fy vy (by rw [← hF]; exact hF0)
      (by rw [← hF]; exact range47 hX128 (by rw [sub_self, abs_zero]; positivity))
  push Not at hint
  have hni : ∀ k : ℤ, k ≤ 53 → F32.val x ≠ k := hint
  have hlo' : -25 < F32.val x := lt_of_le_of_ne hlo (fun e => hni (-25) (by norm_num) (by rw [← e]; norm_num))
  have hax' := hax x hx hlo' hhi hx0 hni
  rw [hl] at hax'
  obtain ⟨n, h1, h2⟩ := hax'
  unfold Mathri.TMD.exp2m1fCellB at h1 h2
  have hA := abs_nonneg ((2 : ℝ) ^ F32.val x - 1)
  unfold kerM
  rw [F32.word_abs_toNat _ hw, show (BitVec.ofNat 32 wTiny32).toNat = 0x3c000000 from rfl]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c000000
  · rw [ite_eq_left hs]
    have ht := hc.1 hs
    obtain ⟨fy, ey⟩ := tinyM_spec m hx hx0 ht.le
    rw [ite_eq_left ht] at h1 h2
    exact isRound_of_b m fy ey (by nlinarith) (range47 hX128 (ey.trans
      (mul_le_mul_of_nonneg_right (by norm_num) hA))) h1 h2
  · rw [ite_eq_right hs]
    have h7 : 1 / 128 ≤ |F32.val x| := by
      rcases Nat.lt_or_ge 0x3c000000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
      · exact (hc.2.2 h').le
      · exact (hc.2.1 (by omega)).ge
    obtain ⟨fy, ey⟩ := mainM_spec m hx h7 hlo hhi
    rw [ite_eq_right (not_lt.2 h7)] at h1 h2
    exact isRound_of_b m fy ey (by nlinarith) (range47 hX128 ey) h1 h2

end Mathri.Exp2m1
