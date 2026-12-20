/-
`mathri_exp2m1f_in` (`Mathri.Exp2m1.e2m1fInFn`) keeps `Exp2m1Spec32In` in every rounding mode
(`e2m1fInFn_spec`), on the axiom of `mathri_exp2m1f_cr`, `Mathri.TMD.exp2m1f_cell`, alone.

* The body, for `-25 < x < 128` with `|x| ≥ 2^-148`, takes the ends of a binary64 by
  `Mathri.F32.tail3FM`, which is `tailFM` (`tail3FM_eq_max`). An exception of
  `mathri_exp2m1f_cr` (its list `Ein`, checked by `excOK`, which holds every input the axiom
  lists) has a binary64 strictly inside the cell of
  `|2^x - 1|`, with its sign (`Mathri.F32.tailM_enclX_cell_signed`). At an integer from `-24` to
  `24` but `0` the kernel is exactly `2^x - 1`, a binary32, whose ends are `[2^x - 1, 2^x - 1]`
  (`Mathri.F32.tailM_exact`); at an integer from `25` to `53` it is exact and `2^x - 1`, odd and
  above `2^24`, no binary32 (`Mathri.F32.tailM_enclX_gap`); every other input is far from the
  25-bit grid by the axiom, and the kernel's binary64, within the axiom's margin, lies in the same
  cell.
* At `±2^-149`, `2^x - 1` lies strictly between `0` and `±2^-149`; at or below `-25` strictly
  between `-1` and `-1 + 2^-24`; from `128` up above the largest finite binary32.
-/
module

public import Mathri.Exp2m1.F32.IN.Fn
public import Mathri.Exp2m1.F32.CR.Spec
public import Mathri.Exp2m1.Spec
public import Mathri.F32.Decode
import Mathri.Exp2m1.F32.CR.Ker
import Mathri.Exp2m1.F32.Main
import Mathri.Exp2m1.F32.MainInt
import Mathri.Exp2m1.F32.Poly
import Mathri.Exp2.F32.IN.Spec
import Mathri.Exp2.F32.Spec
import Mathri.F32.CellInSigned
import Mathri.F32.EndsSel
import Mathri.F32.EndsSelEx
import Mathri.F32.EndsEx
import Mathri.F32.InShellSpec
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.InTiny
import Mathri.F32.Ends
import Mathri.F32.EndsX
import Mathri.Exp2m1.F32.Shell
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Ends32 endsW endsW_eq cpTailEFM inf32 ninf32 zero32)
open Mathri.Real (two_rpow_int two_rpow_pos)

set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

/-! ## Facts about binary32 values -/

private theorem bits_of_val' {x y : Binary32} (hv : F32.val x = F32.val y) (h0 : F32.val y ≠ 0) :
    ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits y := by
  have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel x)
    (y := ExecFloat.Binary.toModel y) hv (fun h => h0 (by rw [← hv]; exact h))
  show (ExecFloat.Binary.toModel x).bits.toNat = (ExecFloat.Binary.toModel y).bits.toNat
  rw [this]

/-- A finite `x` whose word without the sign is at least `2` has `|x| ≥ 2^-148`. -/
private theorem abs_ge_m148 {x : Binary32} (hx : F32.Fin32 x)
    (h2 : 2 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : (2 : ℝ) ^ (-148 : ℤ) ≤ |F32.val x| := by
  by_contra hlt
  push Not at hlt
  obtain ⟨m, e, hv, -, he⟩ := F32.onGrid_val hx
  set k : ℤ := m * 2 ^ (e + 149).toNat with hk
  have he2 : (2 : ℝ) ^ e = 2 ^ (((e + 149).toNat : ℕ) : ℤ) * 2 ^ (-149 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; omega
  have hvk : F32.val x = (k : ℝ) * 2 ^ (-149 : ℤ) := by
    rw [hv, hk, he2, zpow_natCast]; push_cast; ring
  have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
  have e48 : (2 : ℝ) ^ (-148 : ℤ) = 2 * 2 ^ (-149 : ℤ) := by
    rw [show (-148 : ℤ) = -149 + 1 by norm_num, zpow_add_one₀ two_ne_zero]; ring
  rw [hvk, abs_mul, abs_of_pos hp, e48] at hlt
  have hk2 : |(k : ℝ)| < 2 := lt_of_mul_lt_mul_right hlt hp.le
  have hk2' : |k| < 2 := by exact_mod_cast hk2
  have hw := F32.bits32_lt x
  obtain ⟨-, -, s3, -⟩ := F32.val_word_sign x hx
  obtain ⟨hka, hkb⟩ := abs_lt.1 hk2'
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = -1) with h | h | h
  · exact s3 (by omega) (by rw [hvk, h]; simp)
  · obtain ⟨-, v1⟩ := Mathri.F32.of_decodes (w := 1) (q := 1 / 2 ^ 149) (by decide +kernel)
    have hb := bits_of_val' (x := x) (y := ExecFloat.Binary.ofNatBits 1)
      (by rw [hvk, h, v1]; push_cast; norm_num) (by rw [v1]; norm_num)
    rw [F32.toNatBits_ofNatBits32 1 (by norm_num)] at hb
    omega
  · obtain ⟨-, v1⟩ := Mathri.F32.of_decodes (w := 0x80000001) (q := -(1 / 2 ^ 149))
      (by decide +kernel)
    have hb := bits_of_val' (x := x) (y := ExecFloat.Binary.ofNatBits 0x80000001)
      (by rw [hvk, h, v1]; push_cast; norm_num) (by rw [v1]; norm_num)
    rw [F32.toNatBits_ofNatBits32 _ (by norm_num)] at hb
    omega

/-- An odd integer above `2^24` is no binary32 value. -/
private theorem odd_ne_f32 {k : ℤ} (hk : 2 ^ 24 < k) (hodd : k % 2 = 1) {y : Binary32}
    (hy : F32.Fin32 y) : F32.val y ≠ k := by
  intro e
  obtain ⟨m, ex, hv, hm, -⟩ := F32.onGrid_val hy
  rw [hv] at e
  have hk' : (2 : ℝ) ^ 24 < k := by exact_mod_cast hk
  rcases le_or_gt ex 0 with h | h
  · have h1 : |(m : ℝ) * 2 ^ ex| ≤ |(m : ℝ)| := by
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) ex)]
      exact mul_le_of_le_one_right (abs_nonneg _) (zpow_le_one_of_nonpos₀ (by norm_num) h)
    have h2 : |(m : ℝ)| < 2 ^ 24 := by
      rw [← Int.cast_abs]; exact_mod_cast hm
    rw [e, abs_of_pos (by linarith only [hk'])] at h1
    linarith only [h1, h2, hk']
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, ex = (j : ℤ) + 1 := ⟨(ex - 1).toNat, by omega⟩
    have hr : (k : ℝ) = ((m * 2 * 2 ^ j : ℤ) : ℝ) := by
      rw [← e, hj]; push_cast
      rw [zpow_add_one₀ two_ne_zero, zpow_natCast]; ring
    have hkz : k = m * 2 * 2 ^ j := by exact_mod_cast hr
    have : (2 : ℤ) ∣ k := ⟨m * 2 ^ j, by rw [hkz]; ring⟩
    omega

/-- `2^N - 1` for `-24 ≤ N ≤ 24` is a binary32 value. -/
private theorem onGrid_two_pow_sub_one (N : ℤ) (h1 : -24 ≤ N) (h2 : N ≤ 24) :
    F32.OnGrid ((2 : ℝ) ^ N - 1) := by
  rcases Int.eq_nat_or_neg N with ⟨k, rfl | rfl⟩
  · have hk : k ≤ 24 := by omega
    refine ⟨2 ^ k - 1, 0, by push_cast; rw [zpow_natCast]; ring, ?_, by norm_num⟩
    have : (2 : ℤ) ^ k ≤ 2 ^ 24 := pow_le_pow_right₀ (by norm_num) hk
    have : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [abs_of_nonneg (by omega)]; omega
  · have hk : k ≤ 24 := by omega
    refine ⟨-(2 ^ k - 1), -(k : ℤ), ?_, ?_, by omega⟩
    · push_cast
      rw [zpow_neg, zpow_natCast]
      field_simp
      ring
    · have : (2 : ℤ) ^ k ≤ 2 ^ 24 := pow_le_pow_right₀ (by norm_num) hk
      have : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      rw [abs_neg, abs_of_nonneg (by omega)]; omega

/-! ## Facts about `2^x - 1` -/

private theorem log2_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith only [this]

private theorem log2_lt_one : Real.log 2 < 7 / 10 := by
  have := Real.log_two_lt_d9; linarith only [this]

/-- `|2^X - 1| ≥ 2^-149` for `|X| ≥ 2^-148`. -/
private theorem abs_sub_one_ge {X : ℝ} (h : (2 : ℝ) ^ (-148 : ℤ) ≤ |X|) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |(2 : ℝ) ^ X - 1| := by
  have hL := log2_gt_half
  have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
  have e48 : (2 : ℝ) ^ (-148 : ℤ) = 2 * 2 ^ (-149 : ℤ) := by
    rw [show (-148 : ℤ) = -149 + 1 by norm_num, zpow_add_one₀ two_ne_zero]; ring
  have hs : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 ^ 100 := by norm_num
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rcases le_or_gt 0 X with h0 | h0
  · rw [abs_of_nonneg h0, e48] at h
    have he := Real.add_one_le_exp (Real.log 2 * X)
    have : 2 ^ (-149 : ℤ) ≤ Real.log 2 * X := by nlinarith
    rw [abs_of_nonneg (by linarith only [he, this, hp])]
    linarith only [he, this]
  · rw [abs_of_neg h0, e48] at h
    set u := -(Real.log 2 * X) with hu
    have hL' : (69 : ℝ) / 100 < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith only [this]
    have hu0 : 2 ^ (-149 : ℤ) * (138 / 100) ≤ u := by
      have := mul_le_mul hL'.le h (by positivity) (by linarith only [hL'])
      rw [hu]; linarith only [this]
    have he := Real.add_one_le_exp u
    have hpos := Real.exp_pos u
    have hinv : Real.exp (Real.log 2 * X) = 1 / Real.exp u := by
      rw [hu, Real.exp_neg, one_div, inv_inv]
    have hlt1 : Real.exp (Real.log 2 * X) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    rw [abs_of_neg (by linarith only [hlt1])]
    -- 1 - 1/e^u ≥ u/(1+u) ≥ 2^-149
    have h1 : 1 - Real.exp (Real.log 2 * X) = (Real.exp u - 1) / Real.exp u := by
      rw [hinv]; field_simp
    rw [neg_sub, h1, le_div_iff₀ hpos]
    -- 2^-149·e^u ≤ e^u - 1 ⟸ e^u ≥ 1 + u, u ≥ 1.38·2^-149
    have hq : (2 : ℝ) ^ (-149 : ℤ) * Real.exp u ≤ Real.exp u - 1 := by
      have h10 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 10 := by norm_num
      generalize (2 : ℝ) ^ (-149 : ℤ) = ε at h10 hu0 hp ⊢
      generalize Real.exp u = E at he hpos ⊢
      have a1 := mul_le_mul_of_nonneg_left he (by linarith only [h10] : (0 : ℝ) ≤ 1 - ε)
      have a2 := mul_le_mul_of_nonneg_left hu0 (by linarith only [h10] : (0 : ℝ) ≤ 1 - ε)
      nlinarith
    linarith only [hq]

/-- `2^X - 1` at `X = ±2^-149`: strictly between `0` and `±2^-149`. -/
private theorem sub_one_tiny {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2 ^ 100) :
    (0 < (2 : ℝ) ^ t - 1 ∧ (2 : ℝ) ^ t - 1 < t) ∧
      (-t < (2 : ℝ) ^ (-t) - 1 ∧ (2 : ℝ) ^ (-t) - 1 < 0) := by
  have hL := log2_gt_half
  have hL1 := log2_lt_one
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num)]
  have hu : 0 < Real.log 2 * t := by positivity
  refine ⟨⟨by linarith only [Real.one_lt_exp_iff.2 hu], ?_⟩, ⟨?_, ?_⟩⟩
  · -- e^u ≤ 1/(1 - u) for u < 1
    have he := Real.add_one_le_exp (-(Real.log 2 * t))
    have hp := Real.exp_pos (Real.log 2 * t)
    rw [Real.exp_neg] at he
    have hu1 : Real.log 2 * t < 1 / 2 := by nlinarith
    have : Real.exp (Real.log 2 * t) * (1 - Real.log 2 * t) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left he hp.le
      rw [mul_inv_cancel₀ hp.ne'] at this; linarith only [this]
    nlinarith
  · have he := Real.add_one_le_exp (Real.log 2 * -t)
    nlinarith
  · have : Real.log 2 * -t < 0 := by nlinarith
    linarith only [Real.exp_lt_one_iff.2 this]

/-- The kernel within the axiom's margin, for finite `x ≠ 0` with `-25 ≤ x < 128`. -/
private theorem kerM_err (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0)
    (hlo : -25 ≤ F32.val x) (hhi : F32.val x < 128) :
    Fin64 (kerM m x) ∧ |val (kerM m x) - ((2 : ℝ) ^ F32.val x - 1)| ≤
      Mathri.TMD.exp2m1fCellB (F32.val x) := by
  have hw := F32.bits32_lt x
  have hc := F32.word_cmp32 hx (c := 0x3c000000) (by norm_num)
  have hcv : F32.wordAbs32 0x3c000000 = 1 / 128 := by unfold F32.wordAbs32; norm_num
  rw [hcv] at hc
  unfold kerM Mathri.TMD.exp2m1fCellB
  rw [F32.word_abs_toNat _ hw, show (BitVec.ofNat 32 wTiny32).toNat = 0x3c000000 from rfl]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c000000
  · rw [ite_eq_left hs]
    have ht := hc.1 hs
    rw [ite_eq_left ht]
    exact tinyM_spec m hx hx0 ht.le
  · rw [ite_eq_right hs]
    have h7 : 1 / 128 ≤ |F32.val x| := by
      rcases Nat.lt_or_ge 0x3c000000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
      · exact (hc.2.2 h').le
      · exact (hc.2.1 (by omega)).ge
    rw [ite_eq_right (not_lt.2 h7)]
    exact mainM_spec m hx h7 hlo hhi

/-- **An exception of `mathri_exp2m1f_cr`**: its binary64 and `2^x - 1` in one cell, signed. -/
private theorem exc_cell {near : List (ℕ × ℕ)} {p : ℕ × ℕ} (hE : excOK [p] near = true)
    (hax : Mathri.TMD.Exp2m1fCell near) {x : Binary32} (hpx : ExecFloat.Binary.toNatBits x = p.1) :
    ∃ n : ℕ, Fin64 (f64w p.2) ∧ (val (f64w p.2) < 0 ↔ (2 : ℝ) ^ F32.val x - 1 < 0) ∧
      |val (f64w p.2)| ≤ F32.maxR ∧ F32.g25 n < |val (f64w p.2)| ∧
      |val (f64w p.2)| < F32.g25 (n + 1) ∧ F32.g25 n < |(2 : ℝ) ^ F32.val x - 1| ∧
      |(2 : ℝ) ^ F32.val x - 1| < F32.g25 (n + 1) := by
  unfold excOK at hE
  have h := List.all_eq_true.1 hE p (List.mem_singleton_self p)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, -⟩, hc⟩ := h
  rw [← hpx, ExecFloat.Binary.ofNatBits_toNatBits] at hc
  cases hq : ExecFloat.Binary.toRat? x with
  | none => rw [hq] at hc; exact absurd hc (by simp)
  | some qx =>
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none => rw [hq, hl] at hc; exact absurd hc (by simp)
  | some n =>
  cases hz : ExecFloat.Binary.toRat? (f64w p.2) with
  | none => rw [hq, hl, hz] at hc; exact absurd hc (by simp)
  | some q =>
  rw [hq, hl, hz] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hq1, hq2⟩, hq0⟩, hqi⟩, hz0⟩, hsg⟩, hc1⟩, hc2⟩, hcm⟩ := hc
  have hx : F32.Fin32 x :=
    Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel x) hq
  have hxv : F32.val x = qx := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
  have hzf : Fin64 (f64w p.2) :=
    Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (f64w p.2)) hz
  have hzv : val (f64w p.2) = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hz
  have hlo : -25 < F32.val x := by rw [hxv]; exact_mod_cast hq1
  have hhi : F32.val x < 128 := by rw [hxv]; exact_mod_cast hq2
  have hx0 : F32.val x ≠ 0 := by rw [hxv]; exact_mod_cast hq0
  have hni : ∀ k : ℤ, k ≤ 53 → F32.val x ≠ k := by
    intro k hk he
    rw [hxv] at he
    have : qx = k := by exact_mod_cast he
    subst this
    rcases hqi with h | h
    · exact h (by simp)
    · exact h (by exact_mod_cast hk)
  obtain ⟨hv1, hv2⟩ := cell_of_lookup hax hx hlo hhi hx0 hni hl
  have habs : |val (f64w p.2)| = |(q : ℝ)| := by rw [hzv]
  refine ⟨n, hzf, ?_, ?_, ?_, ?_, hv1, hv2⟩
  · rw [hzv, sub_one_neg_iff, hxv]
    have : (q < 0 ↔ qx < 0) := by
      constructor
      · intro h; by_contra h'; exact h' (hsg ▸ (decide_eq_true h) |> of_decide_eq_true)
      · intro h; by_contra h'; exact h' (hsg.symm ▸ (decide_eq_true h) |> of_decide_eq_true)
    exact_mod_cast this
  · rw [habs, F32.maxR, F32.posMax_eq]
    have := (Rat.cast_le (K := ℝ)).2 hcm
    push_cast at this
    rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; exact this
  · rw [habs, ← g25Q_eq]
    have := (Rat.cast_lt (K := ℝ)).2 hc1; push_cast at this; exact this
  · rw [habs, ← g25Q_eq]
    have := (Rat.cast_lt (K := ℝ)).2 hc2; push_cast at this; exact this

/-- `|rnd(v) - v| ≤ 2^1023` for a binary64 within the binary32 range. -/
private theorem rnd_dist (m : Mode) {v : Binary64} (hc : F32.Fin32 (rndM m v))
    (hmax : |val v| ≤ F32.maxR) : |val v - F32.val (rndM m v)| ≤ 2 ^ (1023 : ℤ) := by
  have hcmax := F32.abs_val_le_max hc
  have hm : F32.maxR ≤ 2 ^ (1022 : ℤ) := by
    rw [F32.maxR, F32.posMax_eq]
    calc (16777215 : ℝ) * 2 ^ (104 : ℤ) ≤ 2 ^ 128 := by norm_num
      _ = 2 ^ (128 : ℤ) := by norm_num
      _ ≤ 2 ^ (1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e : (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ (1022 : ℤ) := by
    rw [show (1023 : ℤ) = 1022 + 1 by norm_num, zpow_add_one₀ two_ne_zero]; ring
  calc |val v - F32.val (rndM m v)| ≤ |val v| + |F32.val (rndM m v)| := abs_sub _ _
    _ ≤ 2 ^ (1023 : ℤ) := by rw [e]; linarith only [hmax, hcmax, hm]

/-- **An integer `-25 … 53`** other than `0`: the kernel is exactly `2^N - 1`. -/
private theorem ker_int (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {N : ℤ}
    (hN : F32.val x = N) (hN0 : N ≠ 0) (h1 : -25 ≤ N) (h53 : N ≤ 53) :
    Fin64 (kerM m x) ∧ val (kerM m x) = (2 : ℝ) ^ N - 1 := by
  have hw := F32.bits32_lt x
  have hc := F32.word_cmp32 hx (c := 0x3c000000) (by norm_num)
  have hcv : F32.wordAbs32 0x3c000000 = 1 / 128 := by unfold F32.wordAbs32; norm_num
  rw [hcv] at hc
  have hk : kerM m x = mainM m (extM m x) := by
    unfold kerM
    rw [F32.word_abs_toNat _ hw, show (BitVec.ofNat 32 wTiny32).toNat = 0x3c000000 from rfl,
      ite_eq_right]
    intro hs
    have h1' := hc.1 hs
    rw [hN] at h1'
    have : (1 : ℝ) ≤ |(N : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN0
    linarith only [h1', this]
  rw [hk]
  exact mainM_int m hx hN hN0 h1 h53

/-- **An integer `-24 … 24`** other than `0`: the kernel is `2^N - 1`, a binary32, whose ends
are `[2^N - 1, 2^N - 1]`. -/
private theorem int_small_enclX (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {N : ℤ}
    (hN : F32.val x = N) (hN0 : N ≠ 0) (h1 : -24 ≤ N) (h24 : N ≤ 24) :
    F32.EnclX (F32.tail3FM m (kerM m x)).1 (F32.tail3FM m (kerM m x)).2.1
      ((2 : ℝ) ^ F32.val x - 1) := by
  obtain ⟨fy, vy⟩ := ker_int m hx hN hN0 (by omega) (by omega)
  have hv : (2 : ℝ) ^ F32.val x - 1 = val (kerM m x) := by rw [vy, hN, two_rpow_int]
  have hmax : |val (kerM m x)| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [vy, F32.posMax_eq]
    have a1 : (2 : ℝ) ^ N ≤ 2 ^ (24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h24
    have a0 : (0 : ℝ) < 2 ^ N := zpow_pos (by norm_num) _
    rw [abs_le]
    constructor <;> norm_num at a1 ⊢ <;> linarith only [a1, a0]
  obtain ⟨hc, hcv⟩ := F32.rndM_roundAt m fy hmax
  have hg : F32.OnGrid (val (kerM m x)) := by
    rw [vy]; exact onGrid_two_pow_sub_one _ h1 h24
  have hcy : F32.val (rndM m (kerM m x)) = val (kerM m x) := by
    rw [hcv]; exact Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 hg) m
  rw [F32.tail3FM_eq_max m fy hmax]
  have := F32.tailM_exact m fy hc hcv hg (by rw [hcy, sub_self, abs_zero]; positivity)
  rwa [← hv] at this

/-- **An integer `25 … 53`**: the kernel is exact and `2^N - 1` no binary32. -/
private theorem int_big_enclX (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {N : ℤ}
    (hN : F32.val x = N) (h25 : 25 ≤ N) (h53 : N ≤ 53) :
    F32.EnclX (F32.tail3FM m (kerM m x)).1 (F32.tail3FM m (kerM m x)).2.1
      ((2 : ℝ) ^ F32.val x - 1) := by
  obtain ⟨fy, vy⟩ := ker_int m hx hN (by omega) (by omega) h53
  set v := kerM m x
  have hF : (2 : ℝ) ^ F32.val x - 1 = (2 : ℝ) ^ N - 1 := by rw [hN, two_rpow_int]
  rw [hF, ← vy]
  -- `2^N - 1`: an odd integer above `2^24`
  obtain ⟨K, hK⟩ : ∃ K : ℕ, N = K := ⟨N.toNat, by omega⟩
  have hKv : (2 : ℝ) ^ N - 1 = (((2 : ℤ) ^ K - 1 : ℤ) : ℝ) := by
    rw [hK]; push_cast; rw [zpow_natCast]
  have hK25 : 25 ≤ K := by omega
  have hbig : (2 : ℤ) ^ 24 < 2 ^ K - 1 := by
    have : (2 : ℤ) ^ 25 ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hK25
    omega
  have hodd : ((2 : ℤ) ^ K - 1) % 2 = 1 := by
    have : (2 : ℤ) ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this]; generalize (2 : ℤ) ^ (K - 1) = P; omega
  have hmax : |val v| ≤ F32.maxR := by
    rw [vy, hKv, F32.maxR, F32.posMax_eq]
    have : (2 : ℤ) ^ K ≤ 2 ^ 53 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h' : (((2 : ℤ) ^ K - 1 : ℤ) : ℝ) ≤ 2 ^ 53 := by
      exact_mod_cast (by omega : (2 : ℤ) ^ K - 1 ≤ 2 ^ 53)
    rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ 2 ^ K - 1))]
    refine h'.trans ?_
    norm_num
  obtain ⟨hcf, hcr⟩ := F32.rndM_roundAt m fy hmax
  have hr := rnd_dist m hcf hmax
  have hne : ∀ y : Binary32, F32.Fin32 y → F32.val y ≠ val v := by
    intro y hy e
    rw [vy, hKv] at e
    exact odd_ne_f32 hbig hodd hy e
  have hv0 : (0 : ℝ) < val v := by
    rw [vy, hKv]; exact_mod_cast (by omega : (0 : ℤ) < 2 ^ K - 1)
  -- `rnd(v) ≠ 0`: `v ≥ 2^24`, a binary32
  have h0 : F32.val (rndM m v) ≠ 0 := by
    obtain ⟨Pf, Pv⟩ := Mathri.F32.of_decodes (w := 0x4b800000) (q := 2 ^ 24) (by decide +kernel)
    have hP : F32.val (ExecFloat.Binary.ofNatBits 0x4b800000 : Binary32) = 2 ^ 24 := by
      rw [Pv]; push_cast; ring
    have gP := (F32.onGrid_iff _).2 (F32.onGrid_val Pf)
    have hvP : (2 : ℝ) ^ 24 ≤ val v := by
      rw [vy, hKv]; exact_mod_cast hbig.le
    have hrm := Model.roundAt_mono F32.fmt (hP ▸ hvP) m
    rw [Model.roundAt_of_genericFormat F32.fmt gP m, ← hcr, hP] at hrm
    intro e; rw [e] at hrm; linarith only [hrm, (by norm_num : (0 : ℝ) < 2 ^ 24)]
  rw [F32.tail3FM_eq_max m fy hmax]
  refine F32.tailM_enclX_gap m fy hcf hcr h0 hr fun y hy => ?_
  rcases lt_or_gt_of_ne (hne y hy) with h | h
  · exact .inl ⟨h, h⟩
  · exact .inr ⟨h, h⟩

/-! ## The body -/

/-- **The ends of the body** in the mode `m`, for `-25 < x < 128` with `|x| ≥ 2^-148`. -/
theorem e2m1fIn_body {near Ein : List (ℕ × ℕ)} (hax : Mathri.TMD.Exp2m1fCell near)
    (hexc : excOK Ein near = true) (hcov : nearInE near Ein = true)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : -25 < F32.val x) (hhi : F32.val x < 128)
    (h2 : 2 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    F32.EnclX (cpTailEFM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (kerM m x)).1
      (cpTailEFM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (kerM m x)).2.1
      ((2 : ℝ) ^ F32.val x - 1) := by
  have hw := F32.bits32_lt x
  have h148 := abs_ge_m148 hx h2
  have hf := abs_sub_one_ge h148
  have hx0 : F32.val x ≠ 0 := by
    intro e; rw [e, abs_zero] at h148
    linarith only [h148, (zpow_pos (by norm_num) _ : (0 : ℝ) < 2 ^ (-148 : ℤ))]
  unfold cpTailEFM
  cases hl : cpLook Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    -- an exception of `mathri_exp2m1f_cr`: its binary64 lies in the cell of `|2^x - 1|`
    obtain ⟨p, hpE, hpu, hpz⟩ := F32.cpLook_some' hl
    have hp := List.all_eq_true.1 hexc p hpE
    have hp1 : excOK [p] near = true := by
      unfold excOK; simp only [List.all_cons, List.all_nil, Bool.and_true]; exact hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hp32, -⟩, -⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp32,
        eq_comm] at this
    rw [← hpz]
    obtain ⟨n, zf, zs, zmax, z1, z2, f1, f2⟩ := exc_cell hp1 hax hpx
    show F32.EnclX (F32.tail3FM m (F64.f64w p.2)).1 (F32.tail3FM m (F64.f64w p.2)).2.1 _
    rw [F32.tail3FM_eq_max m zf zmax]
    exact F32.tailM_enclX_cell_signed m zf zmax hf zs z1 z2 f1 f2
  | none =>
    have hnl : near.lookup (ExecFloat.Binary.toNatBits x) = none := by
      cases hq : near.lookup (ExecFloat.Binary.toNatBits x) with
      | none => rfl
      | some n =>
        exfalso
        have hm := List.all_eq_true.1 hcov _ (mem_of_lookup hq)
        obtain ⟨q, hq', he⟩ := List.any_eq_true.1 hm
        exact F32.cpLook_none' hl q hq' (by rw [beq_iff_eq.1 he])
    by_cases hint : ∃ N : ℤ, N ≤ 53 ∧ F32.val x = N
    · obtain ⟨N, hN53, hN⟩ := hint
      have hN0 : N ≠ 0 := by rintro rfl; exact hx0 (by rw [hN]; simp)
      have hN1 : -24 ≤ N := by
        have : (-25 : ℝ) < N := by rw [← hN]; exact hlo
        have : (-25 : ℤ) < N := by exact_mod_cast this
        omega
      by_cases hN24 : N ≤ 24
      · exact int_small_enclX m hx hN hN0 hN1 hN24
      · exact int_big_enclX m hx hN (by omega) hN53
    · push Not at hint
      have hni : ∀ k : ℤ, k ≤ 53 → F32.val x ≠ k := hint
      have hc := hax x hx hlo hhi hx0 hni
      rw [hnl] at hc
      obtain ⟨n, h1, h2⟩ := hc
      obtain ⟨hyf, hyX⟩ := kerM_err m hx hx0 hlo.le hhi
      have hB0 : 0 ≤ Mathri.TMD.exp2m1fCellB (F32.val x) := by
        unfold Mathri.TMD.exp2m1fCellB; split_ifs <;> positivity
      have hB47 : Mathri.TMD.exp2m1fCellB (F32.val x) ≤
          1 / 2 ^ 47 * |(2 : ℝ) ^ F32.val x - 1| := by
        unfold Mathri.TMD.exp2m1fCellB
        have := abs_nonneg ((2 : ℝ) ^ F32.val x - 1)
        split_ifs
        · exact mul_le_mul_of_nonneg_right (by norm_num) this
        · exact le_rfl
      have hmax := range47 (Mathri.Exp2.f32_lt_128 hx hhi) (hyX.trans hB47)
      set F := (2 : ℝ) ^ F32.val x - 1
      set y := val (kerM m x)
      have hF0 : 0 < |F| := lt_of_lt_of_le (zpow_pos (by norm_num) _) hf
      have hBF : Mathri.TMD.exp2m1fCellB (F32.val x) < |F| := by
        have : 1 / 2 ^ 47 * |F| < |F| := by
          have : (1 : ℝ) / 2 ^ 47 < 1 := by norm_num
          nlinarith
        linarith only [hB47, this]
      have hy1 : |F| - Mathri.TMD.exp2m1fCellB (F32.val x) ≤ |y| := by
        have := abs_sub_abs_le_abs_sub F y; rw [abs_sub_comm] at hyX; linarith only [this, hyX]
      have hy2 : |y| ≤ |F| + Mathri.TMD.exp2m1fCellB (F32.val x) := by
        have := abs_sub_abs_le_abs_sub y F; linarith only [this, hyX]
      have hs : y < 0 ↔ F < 0 := by
        have hyF := abs_le.1 hyX
        rcases lt_or_gt_of_ne (abs_pos.1 hF0) with h | h
        · rw [abs_of_neg h] at hBF
          exact ⟨fun _ => h, fun _ => by linarith only [hyF.2, hBF]⟩
        · rw [abs_of_pos h] at hBF
          exact ⟨fun h' => by linarith only [hyF.1, hBF, h'], fun h' => absurd h' (not_lt.2 h.le)⟩
      rw [F32.tail3FM_eq_max m hyf hmax]
      exact F32.tailM_enclX_cell_signed m hyf hmax hf hs (by linarith only [h1, hy1])
        (by linarith only [h2, hy2]) (by linarith only [h1, hB0]) (by linarith only [h2, hB0])

/-! ## The ends outside the body -/

private theorem sub_eq (w : ℕ) (hw : w < 2 ^ 32) :
    e2m1fSubF (BitVec.ofNat 32 w) =
      if w < 2 ^ 31 then endsW 0#32 (BitVec.ofNat 32 w)
      else endsW (BitVec.ofNat 32 w) 0x80000000#32 := by
  unfold e2m1fSubF
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  rfl

/-- At `±0` and `±2^-149`. -/
private theorem sub_enclX {x : Binary32}
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2) :
    F32.EnclX (e2m1fSubF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (e2m1fSubF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1
      ((2 : ℝ) ^ F32.val x - 1) := by
  have hw := F32.bits32_lt x
  have t := sub_one_tiny (t := 2 ^ (-149 : ℤ)) (zpow_pos (by norm_num) _) (by norm_num)
  have hxe : ∀ w, ExecFloat.Binary.toNatBits x = w → x = ExecFloat.Binary.ofNatBits w := by
    intro w e; rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [sub_eq _ hw]
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 1 ∨
      ExecFloat.Binary.toNatBits x = 2 ^ 31 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 31 + 1)
    with e | e | e | e
  · rw [ite_eq_left (by omega)]
    have hv := hxe _ e
    rw [e]
    show F32.EnclX (ExecFloat.Binary.ofNatBits 0) (ExecFloat.Binary.ofNatBits 0) _
    obtain ⟨zf, zv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    have := F32.enclX_self zf
    rwa [show F32.val (ExecFloat.Binary.ofNatBits 0 : Binary32) = (2 : ℝ) ^ F32.val x - 1 by
      rw [hv, zv]; norm_num] at this
  · rw [ite_eq_left (by omega)]
    have hv := hxe _ e
    rw [e]
    show F32.EnclX (ExecFloat.Binary.ofNatBits 0) (ExecFloat.Binary.ofNatBits 1) _
    obtain ⟨-, v1⟩ := Mathri.F32.of_decodes (w := 1) (q := 1 / 2 ^ 149) (by decide +kernel)
    have e1 : F32.val x = 2 ^ (-149 : ℤ) := by
      rw [hv, v1]; push_cast; norm_num
    rw [e1]
    exact Mathri.Exp2.enclX_zero t.1.1 t.1.2
  · rw [ite_eq_right (by omega)]
    have hv := hxe _ e
    rw [e]
    show F32.EnclX (ExecFloat.Binary.ofNatBits 0x80000000) (ExecFloat.Binary.ofNatBits 0x80000000) _
    obtain ⟨zf, zv⟩ := Mathri.F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)
    have := F32.enclX_self zf
    rwa [show F32.val (ExecFloat.Binary.ofNatBits 0x80000000 : Binary32) =
      (2 : ℝ) ^ F32.val x - 1 by rw [hv]; norm_num [zv]] at this
  · rw [ite_eq_right (by omega)]
    have hv := hxe _ e
    rw [e]
    show F32.EnclX (ExecFloat.Binary.ofNatBits 0x80000001) (ExecFloat.Binary.ofNatBits 0x80000000) _
    obtain ⟨-, v1⟩ := Mathri.F32.of_decodes (w := 0x80000001) (q := -(1 / 2 ^ 149))
      (by decide +kernel)
    have e1 : F32.val x = -2 ^ (-149 : ℤ) := by
      rw [hv, show (2 : ℕ) ^ 31 + 1 = 0x80000001 from rfl, v1]; push_cast; norm_num
    rw [e1]
    have hX := Mathri.Exp2.enclX_zero (neg_pos.2 t.2.2) (neg_lt.1 t.2.1)
    have hE := F32.encl_neg hX.1
    have n1 : -(ExecFloat.Binary.ofNatBits 1 : Binary32) =
        ExecFloat.Binary.ofNatBits 0x80000001 := by
      rw [← F32.ofNatBits_xor_sign, F32.toNatBits_ofNatBits32 _ (by norm_num)]; rfl
    have n0 : -(ExecFloat.Binary.ofNatBits 0 : Binary32) =
        ExecFloat.Binary.ofNatBits 0x80000000 := by
      rw [← F32.ofNatBits_xor_sign, F32.toNatBits_ofNatBits32 _ (by norm_num)]; rfl
    rw [neg_neg, n1, n0] at hE
    have hne : (ExecFloat.Binary.ofNatBits 0 : Binary32) ≠ ExecFloat.Binary.ofNatBits 1 := by
      intro h
      have := congrArg ExecFloat.Binary.toNatBits h
      rw [F32.toNatBits_ofNatBits32 _ (by norm_num),
        F32.toNatBits_ofNatBits32 _ (by norm_num)] at this
      exact absurd this (by norm_num)
    refine F32.enclX_of hE (fun z hz e => ?_) (fun h => absurd h (not_lt.2 t.2.2.le))
      (fun _ _ _ => by rw [F32.signBit_word _ (by norm_num)]; decide)
    have := hX.2.1 hne (-z) (F32.neg_fin hz)
    rw [F32.val_neg hz, e] at this
    exact this rfl

/-- Below `-0x1.8ffffep4`, at or below `-25`: `2^x - 1` lies in `(-1, -1 + 2^-25]`. -/
private theorem neg_range {x : Binary32} (hx : F32.Fin32 x)
    (h : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wM25p : Binary32)) :
    -1 < (2 : ℝ) ^ F32.val x - 1 ∧ (2 : ℝ) ^ F32.val x - 1 < -1 + 2 ^ (-24 : ℤ) := by
  obtain ⟨hLf, hLv⟩ := vM25
  have hP := F32.next_neg hLf (by rw [hLv]; norm_num)
  rw [show ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits wM25 : Binary32) - 1 = wM25p by
    rw [F32.toNatBits_ofNatBits32 _ (by decide)]; rfl] at hP
  have h25 : F32.val x ≤ -25 := by
    by_contra hc
    push Not at hc
    have := hP.2.2 x hx (by rw [hLv]; exact hc)
    linarith only [this, h]
  have hp := two_rpow_pos (F32.val x)
  have hle : (2 : ℝ) ^ F32.val x ≤ 2 ^ (-25 : ℝ) := Mathri.Real.two_rpow_le h25
  have e25 : (2 : ℝ) ^ (-25 : ℝ) = 1 / 2 ^ 25 := by
    rw [show (-25 : ℝ) = ((-25 : ℤ) : ℝ) by norm_num, two_rpow_int]; norm_num
  have e24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  rw [e25] at hle
  rw [e24]
  constructor
  · linarith only [hp]
  · have : (1 : ℝ) / 2 ^ 25 < 1 / 2 ^ 24 := by norm_num
    linarith only [hle, this]

/-- **Every finite input**: the ends enclose `2^x - 1` strictly, in the mode `m`. -/
theorem e2m1fInF_enclX {near Ein : List (ℕ × ℕ)} (hax : Mathri.TMD.Exp2m1fCell near)
    (hexc : excOK Ein near = true) (hcov : nearInE near Ein = true) (m : Mode) {x : Binary32}
    (hx : F32.Fin32 x) :
    F32.EnclX (e2m1fInF m Ein x).1 (e2m1fInF m Ein x).2.1 ((2 : ℝ) ^ F32.val x - 1) := by
  obtain ⟨hHf, hHv⟩ := vHi
  obtain ⟨hLf, hLv⟩ := vM25
  have hP := F32.next_neg hLf (by rw [hLv]; norm_num)
  rw [show ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits wM25 : Binary32) - 1 = wM25p by
    rw [F32.toNatBits_ofNatBits32 _ (by decide)]; rfl] at hP
  obtain ⟨pf, pl, -⟩ := hP
  rw [hLv] at pl
  refine F32.m1InF_enclX (F := fun X => (2 : ℝ) ^ X - 1) m pf hHf (fun x hx h => neg_range hx h)
    (fun x hx h => ?_) (fun x _ ht _ _ => sub_enclX ht) (fun x hx ht hl hh => ?_) (by norm_num) hx
  · refine Mathri.Exp2.enclX_max (lt_of_lt_of_le ?_ (big_ge (by rw [← hHv]; exact h)))
    obtain ⟨-, hMv⟩ := Mathri.F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
      (by decide +kernel)
    rw [hMv]; push_cast; norm_num
  · rw [hHv] at hh
    exact e2m1fIn_body hax hexc hcov m hx (by linarith only [pl, hl]) hh ht

/-- **`mathri_exp2m1f_in` in every mode**, from the axiom of `mathri_exp2m1f_cr` and the checks of
the listed inputs `Ein`. -/
theorem e2m1fInFn_spec {near Ein : List (ℕ × ℕ)} (hax : Mathri.TMD.Exp2m1fCell near)
    (hexc : excOK Ein near = true) (hcov : nearInE near Ein = true) {H : ExHash}
    (hH : cpHashOK H Ein = true) (name : String) (m : Mode) :
    Exp2m1Spec32In ((e2m1fInFn Ein H name).runM m) := by
  have hrun := e2m1fInFn_runM m hH name
  obtain ⟨s1, s2, s3⟩ := F32.m1InF_special true m (kerM m) Ein 2 e2m1fSubF wM25p wHi
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hrun]; exact e2m1fInF_enclX hax hexc hcov m hx
  · rw [hrun]; exact s1 x hx
  · rw [hrun, e2m1fInF, s2]; rfl
  · rw [hrun, e2m1fInF, s3]; rfl

end Mathri.Exp2m1
