/-
The binary64 behind `mathri_dawsonf_cr` where no axiom speaks: in the cell of `F(a)` on the 25-bit grid
by proof.

* `cell_near`: for `0 < a < 2^-13`, `a·(1 - 2^-40)` and `F(a)` lie in the cell just below `a`
  (`word_cell`);
* `cell_pow`: at `a = 2^k`, `k ≥ 24`, both lie just above the grid point `1/(2a)`: `F(a) > 1/(2a)`
  (`gt_real`), and the expansion starts from `1 + 2^-52`, which no rounding brings back to `1`.
-/
module

public import Mathri.Special.Dawson.F32.Near
public import Mathri.F32.CellPoly
import Mathri.Special.Erfcx.F32.Kernel
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F32.Cmp
import Mathri.F32.InMin
import Mathri.F32.Bits
import Mathri.F32.Grid
import Mathri.F32.Directed
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace Mathri.Special.Dawson

open Mathri.F64 Mathri.Real Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Erf (dq forall₂_dq hornerR_eq_pv)
open Mathri.Exp10m1 (hornerM hornerE)
open Mathri.Special.Dawson.F32.Data (Q words)

set_option exponentiation.threshold 2000

/-- The binary64 lies in the cell of `F`, up to the largest binary32. -/
def InCellOf (z : Binary64) (F : ℝ) : Prop :=
  Fin64 z ∧ ∃ n : ℕ, F32.g25 n < val z ∧ val z < F32.g25 (n + 1) ∧ val z ≤ F32.maxR ∧
    F32.g25 n < F ∧ F < F32.g25 (n + 1)

private theorem maxR_ge : (4 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num

/-! ## Below `2^-13` -/

/-- A positive binary32 `a` of word `w` is the point `2w` of the 25-bit grid, and the point below
is at least `2^-25·a` away. -/
theorem word_cell {a : Binary32} (ha : F32.Fin32 a) (hp : 0 < F32.val a)
    (h31 : ExecFloat.Binary.toNatBits a < 2 ^ 31) (h0 : 0 < ExecFloat.Binary.toNatBits a) :
    F32.g25 (2 * ExecFloat.Binary.toNatBits a - 1 + 1) = F32.val a ∧
      F32.g25 (2 * ExecFloat.Binary.toNatBits a - 1) ≤ F32.val a * (1 - 1 / 2 ^ 25) := by
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 31 = ExecFloat.Binary.toNatBits a :=
    Nat.mod_eq_of_lt h31
  by_cases hs : ExecFloat.Binary.toNatBits a < 2 ^ 23
  · have hv := F32.abs_val_sub (x := a) (by rw [hm]; exact hs)
    rw [hm, abs_of_pos hp] at hv
    generalize ExecFloat.Binary.toNatBits a = w at *
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast h0
    have hw2 : (w : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hs.le
    have e149 : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by norm_num
    have hg : (0 : ℝ) < 2 ^ (-150 : ℤ) := by positivity
    unfold F32.g25
    rw [show 2 * w - 1 + 1 = 2 * w by omega, ite_eq_left (by omega), ite_eq_left (by omega), hv,
      e149, Nat.cast_sub (by omega)]
    push_cast
    generalize (2 : ℝ) ^ (-150 : ℤ) = g at hg
    refine ⟨by ring, ?_⟩
    have := mul_le_mul_of_nonneg_right hw2 hg.le
    norm_num at this ⊢
    nlinarith only [this, hg]
  · have hv := F32.abs_val_word ha (by rw [hm]; omega)
    rw [hm, abs_of_pos hp] at hv
    unfold F32.wordAbs32 at hv
    generalize ExecFloat.Binary.toNatBits a = w at *
    set r := w % 2 ^ 23 with hr
    set e := w / 2 ^ 23 with he
    have hr2 : r < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
    have he1 : 1 ≤ e := by omega
    have hrr : (r : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hr2.le
    have e150 : (2 : ℝ) ^ ((e : ℤ) - 150) = 2 * 2 ^ ((e : ℤ) - 151) := by
      rw [show (e : ℤ) - 150 = (e - 151) + 1 by ring, zpow_add₀ (by norm_num), zpow_one]; ring
    have hg : (0 : ℝ) < 2 ^ ((e : ℤ) - 151) := by positivity
    constructor
    · unfold F32.g25
      rw [show 2 * w - 1 + 1 = 2 * w by omega, ite_eq_right (by omega),
        show 2 * w % 2 ^ 24 = 2 * r by omega, show 2 * w / 2 ^ 24 = e by omega, hv, e150]
      push_cast; ring
    · by_cases h1 : 0 < r
      · unfold F32.g25
        rw [ite_eq_right (by omega), show (2 * w - 1) % 2 ^ 24 = 2 * r - 1 by omega,
          show (2 * w - 1) / 2 ^ 24 = e by omega, hv, e150]
        have hc : ((2 ^ 24 + (2 * r - 1) : ℕ) : ℝ) = 2 ^ 24 + 2 * r - 1 := by
          rw [show 2 ^ 24 + (2 * r - 1) = 2 ^ 24 + 2 * r - 1 by omega, Nat.cast_sub (by omega)]
          push_cast; ring
        rw [hc]
        push_cast
        generalize (2 : ℝ) ^ ((e : ℤ) - 151) = g at hg
        have := mul_le_mul_of_nonneg_right hrr hg.le
        norm_num at this ⊢
        nlinarith only [this, hg]
      · have hr0 : r = 0 := by omega
        rw [hv, hr0, e150]
        by_cases h2 : e = 1
        · unfold F32.g25
          rw [ite_eq_left (by omega), show 2 * w - 1 = 2 ^ 24 - 1 by omega, h2]
          norm_num
        · unfold F32.g25
          rw [ite_eq_right (by omega), show (2 * w - 1) % 2 ^ 24 = 2 ^ 24 - 1 by omega,
            show (2 * w - 1) / 2 ^ 24 = e - 1 by omega]
          have e152 : (2 : ℝ) ^ (((e - 1 : ℕ) : ℤ) - 151) = 2 ^ ((e : ℤ) - 151) / 2 := by
            rw [Nat.cast_sub he1, show ((e : ℤ) - (1 : ℕ)) - 151 = (e - 151) - 1 by push_cast; ring,
              zpow_sub_one₀ (by norm_num)]; ring
          rw [e152]
          generalize (2 : ℝ) ^ ((e : ℤ) - 151) = g at hg
          norm_num
          nlinarith only [hg]

/-- `F(a) < a` for a binary32 `0 < a ≤ 2^-13`. -/
theorem lt_self {a : Binary32} (ha : F32.Fin32 a) (hp : 0 < F32.val a)
    (hhi : F32.val a ≤ 1 / 2 ^ 13) : dawsonR (F32.val a) < F32.val a := by
  obtain ⟨mm, ee, he, -, -⟩ := F32.onGrid_val ha
  have hq : (((mm : ℚ) * 2 ^ ee : ℚ) : ℝ) = F32.val a := by rw [he]; push_cast; ring
  have h := near_real (X := (mm : ℚ) * 2 ^ ee) hp.le hq.ge
  rw [hq] at h
  set A := F32.val a
  have h1 := (abs_le.1 h).1
  have h2 : A ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ hp.le hhi 2).trans (by norm_num)
  have h3 : A ^ 4 ≤ 1 / 4 * A ^ 2 := by nlinarith only [h2, sq_nonneg A]
  have h4 := mul_le_mul_of_nonneg_right h3 hp.le
  have h5 : 0 < A ^ 2 * A := by positivity
  nlinarith only [h1, h4, h5]

/-- **Below `2^-13`.** -/
theorem cell_near (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (hp : 0 < F32.val a)
    (h : ExecFloat.Binary.toNatBits a < 0x39000000) :
    InCellOf (kval m a) (dawsonR (F32.val a)) := by
  have hw0 : 0 < ExecFloat.Binary.toNatBits a := by
    by_contra hz
    have := (F32.val_word_sign a ha).2.2.2 (by omega)
    exact hp.ne' this
  obtain ⟨g1, g2⟩ := word_cell ha hp (by omega) hw0
  have hA := le_near ha hp h
  obtain ⟨f, e1, e2⟩ := near_spec m ha hp hA
  have hlt := lt_self ha hp hA
  rw [kval_near m a h]
  set A := F32.val a
  obtain ⟨y1, y2⟩ := abs_le.1 e1
  have hF := (abs_le.1 e2).2
  refine ⟨f, _, lt_of_le_of_lt g2 ?_, ?_, ?_, lt_of_le_of_lt g2 ?_, ?_⟩
  · norm_num at y1 ⊢; linarith only [y1, hp]
  · rw [g1]; norm_num at y2 ⊢; linarith only [y2, hp]
  · have := maxR_ge; norm_num at y2 hA ⊢; linarith only [y2, hp, hA, this]
  · norm_num at hF ⊢; linarith only [hF, hp]
  · rw [g1]; exact hlt

/-! ## The powers of two from `2^24` on -/

/-- `F(x) > 1/(2x)` from `161/16` on. -/
theorem gt_real {x : ℝ} (hx : 161 / 16 < x) : 1 / (2 * x) < dawsonR x := by
  set g : ℝ → ℝ := fun s => Real.exp (s ^ 2) * (dawsonR s - 1 / 2 * s⁻¹) with hg
  have hd : ∀ s ∈ Set.Icc (161 / 16 : ℝ) x, HasDerivAt g (Real.exp (s ^ 2) * (1 / 2 * (s ^ 2)⁻¹)) s := by
    intro s hs
    have hs0 : s ≠ 0 := by have := hs.1; intro h; rw [h] at this; norm_num at this
    have e1 : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2)) (Real.exp (s ^ 2) * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).exp
    have e2 := (hasDerivAt_dawsonR s).sub ((hasDerivAt_inv hs0).const_mul (1 / 2 : ℝ))
    refine (e1.mul e2).congr_deriv ?_
    have : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
    simp only [Pi.sub_apply]
    linear_combination (-Real.exp (s ^ 2)) * this
  have hm : StrictMonoOn g (Set.Icc (161 / 16 : ℝ) x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => ?_)
    have hs' := interior_subset hs
    rw [(hd s hs').deriv]
    have : (0 : ℝ) < s := lt_of_lt_of_le (by norm_num) hs'.1
    positivity
  have h1 : 0 ≤ g (161 / 16) := by
    refine mul_nonneg (Real.exp_pos _).le ?_
    have h := (abs_le.1 (far_series (x := 161 / 16) le_rfl)).2
    have hv : (201 / 200 : ℚ) ≤ pvQ (asymL 13) (32 / (161 / 16) ^ 2) := by
      -- the first two terms: 1 + 1/(2·X²)
      decide +kernel
    have hv' := (Rat.cast_le (K := ℝ)).2 hv
    push_cast [pvQ_cast] at hv'
    norm_num at h hv' ⊢
    linarith only [h, hv']
  have h2 := h1.trans_lt (hm (Set.left_mem_Icc.2 hx.le) (Set.right_mem_Icc.2 hx.le) hx)
  have h3 := (mul_pos_iff_of_pos_left (Real.exp_pos (x ^ 2))).1 h2
  have e : 1 / (2 * x) = 1 / 2 * x⁻¹ := by rw [one_div, mul_inv]; ring
  rw [e]; linarith only [h3]

/-- The cell just above `2^(126 - e)`, as a check. -/
def powCell (e : ℕ) : ℕ :=
  if e ≤ 252 then (253 - e) * 2 ^ 24 else if e = 253 then 2 ^ 23 else 2 ^ 22

private theorem powCell_ok : ((List.range' 151 104).all fun e =>
    decide (g25Q (powCell e) = 1 / 2 ^ (e - 126)) &&
      decide (1 / 2 ^ (e - 126) * (1 + 1 / 2 ^ 30) ≤ g25Q (powCell e + 1))) = true := by
  decide +kernel

private theorem tail_low : hornerE (318 / 1000) (asymP.tail.map dq) +
    318 / 1000 * Mathri.Special.Erfcx.pvL (318 / 1000) (asymP.tail.map dq) ≤ 1 / 64 := by decide +kernel

private theorem c0_spec : Fin64 (f64w 0x3ff0000000000001) ∧
    val (f64w 0x3ff0000000000001) = 1 + 1 / 2 ^ 52 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000001) (q := 1 + 1 / 2 ^ 52) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩

/-- The expansion's sum in any mode is at least `1 + 2^-52`. -/
private theorem sum_ge (m : Mode) {v : Binary64} (vf : Fin64 v) (h0 : 0 ≤ val v)
    (h1 : val v ≤ 318 / 1000) :
    Fin64 (hornerM m v asymP) ∧ 1 + 1 / 2 ^ 52 ≤ val (hornerM m v asymP) := by
  have hvR : |val v| ≤ ((318 / 1000 : ℚ) : ℝ) := by
    rw [abs_of_nonneg h0]; push_cast; exact h1
  obtain ⟨Tf, Te⟩ := Erf.hornerM_HornerErr m (R := 318 / 1000) (by norm_num) (by norm_num) vf hvR
    (ws := asymP.tail) (forall₂_dq (by decide +kernel)) (by decide +kernel) (by decide)
  rw [hornerR_eq_pv] at Te
  have hL := Mathri.Special.Erfcx.abs_pv_sub_le (R := 318 / 1000) hvR (b := 0)
    (by rw [abs_zero]; push_cast; norm_num) (asymP.tail.map dq)
  have e0 : pv (asymP.tail.map dq) 0 = 1 / 64 := by
    have : (asymP.tail.map dq).headD 0 = 1 / 64 := by decide +kernel
    obtain ⟨c, l, hc⟩ : ∃ c l, asymP.tail.map dq = c :: l := ⟨_, _, rfl⟩
    rw [hc] at this ⊢
    simp only [List.headD_cons] at this
    simp [this]
  have ht := (Rat.cast_le (K := ℝ)).2 tail_low
  push_cast at ht
  have hL0 : (0 : ℝ) ≤ (Mathri.Special.Erfcx.pvL (318 / 1000) (asymP.tail.map dq) : ℚ) := by
    have : (0 : ℚ) ≤ Mathri.Special.Erfcx.pvL (318 / 1000) (asymP.tail.map dq) := by decide +kernel
    exact_mod_cast this
  rw [e0, sub_zero, abs_of_nonneg h0] at hL
  have hL' := hL.trans (mul_le_mul_of_nonneg_right h1 hL0)
  set T := hornerM m v asymP.tail with hT
  have hT0 : 0 ≤ val T := by
    have := (abs_le.1 Te).1; have := (abs_le.1 hL').1; linarith
  have hT1 : val T ≤ 1 := by
    have h2 := (abs_le.1 Te).2; have h3 := (abs_le.1 hL').2
    have h4 : (0 : ℝ) ≤ hornerE (318 / 1000) (asymP.tail.map dq) := (abs_nonneg _).trans Te
    have h5 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 318 / 1000) hL0
    linarith only [h2, h3, h4, h5, ht]
  have h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
  have hp0 : 0 ≤ val v * val T := mul_nonneg h0 hT0
  have hp1 : val v * val T ≤ 1 := by
    have := mul_le_mul h1 hT1 hT0 (by norm_num); linarith only [this]
  have big : (4 : ℝ) ≤ 2 ^ 1023 := by norm_num
  obtain ⟨pf, pv'⟩ := mulM_spec m vf Tf (by
    rw [abs_of_nonneg hp0, h1023]; linarith only [hp1, big])
  have hq0 : 0 ≤ val (mul64M m v T) := by
    rw [show val (mul64M m v T) = _ from pv', ← roundAtM_of_onGrid m onGrid_zero]
    exact Model.roundAt_mono F64.fmt hp0 m
  obtain ⟨pf', pe⟩ := mulM_err (m := m) vf Tf (by
    rw [abs_of_nonneg hp0, h1023]; linarith only [hp1, big])
  have hq1 : val (mul64M m v T) ≤ 2 := by
    have h2 := (abs_le.1 pe).2
    rw [abs_of_nonneg hp0] at h2
    have hu : u = 1 / 2 ^ 53 := by norm_num [u]
    have hη : 2 * η ≤ 1 / 4 := by norm_num [η]
    rw [hu] at h2
    linarith only [h2, hη, hp1]
  obtain ⟨cf, cv⟩ := c0_spec
  obtain ⟨sf, sv⟩ := addM_spec m cf pf (by
    rw [cv, abs_of_nonneg (by linarith only [hq0]), h1023]; linarith only [hq1, big])
  refine ⟨sf, ?_⟩
  have hs : val (hornerM m v asymP) = Model.roundAt F64.fmt
    (val (f64w 0x3ff0000000000001) + val (mul64M m v T)) m := sv
  have hg : OnGrid (1 + 1 / 2 ^ 52 : ℝ) := cv ▸ onGrid_val cf
  rw [hs, cv, ← roundAtM_of_onGrid m hg]
  refine Model.roundAt_mono F64.fmt ?_ m
  rw [roundAtM_of_onGrid m hg]; linarith only [hq0]

/-- **At `2^k`, `k ≥ 24`.** -/
theorem cell_pow (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (hp : 0 < F32.val a)
    (h31 : ExecFloat.Binary.toNatBits a < 0x7f800000) (hlo : 0x4b800000 ≤ ExecFloat.Binary.toNatBits a)
    (hz : ExecFloat.Binary.toNatBits a % 2 ^ 23 = 0) :
    InCellOf (kval m a) (dawsonR (F32.val a)) := by
  obtain ⟨yf, ye⟩ := val_spec m ha hp (by omega) (by omega)
  have hv := F32.abs_val_word ha (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  rw [Nat.mod_eq_of_lt (by omega), abs_of_pos hp] at hv
  unfold F32.wordAbs32 at hv
  rw [hz] at hv
  set e := ExecFloat.Binary.toNatBits a / 2 ^ 23 with he
  have he1 : 151 ≤ e := by omega
  have he2 : e ≤ 254 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, e = j + 127 := ⟨e - 127, by omega⟩
  have hA : F32.val a = 2 ^ j := by
    rw [hv, hj, show ((j + 127 : ℕ) : ℤ) - 150 = (j : ℤ) - 23 by push_cast; ring,
      zpow_sub₀ (by norm_num), zpow_natCast]
    norm_num
    ring
  have hc := List.all_eq_true.1 powCell_ok e (List.mem_range'_1.2 ⟨he1, by omega⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have g1 : F32.g25 (powCell e) = 1 / 2 ^ (j + 1) := by
    rw [← g25Q_eq, hc.1, hj, show j + 127 - 126 = j + 1 by omega]; push_cast; ring
  have g2 : (1 : ℝ) / 2 ^ (j + 1) * (1 + 1 / 2 ^ 30) ≤ F32.g25 (powCell e + 1) := by
    have := (Rat.cast_le (K := ℝ)).2 hc.2
    rw [g25Q_eq, show e - 126 = j + 1 by omega] at this
    push_cast at this; exact this
  have hj24 : (2 : ℝ) ^ 24 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlo16 : 161 / 16 < F32.val a := by rw [hA]; refine lt_of_lt_of_le ?_ hj24; norm_num
  have hF1 := gt_real hlo16
  have eP : 1 / (2 * F32.val a) = 1 / 2 ^ (j + 1) := by rw [hA, pow_succ]; ring
  rw [eP] at hF1
  -- the upper bound of `F`
  have hF2 : dawsonR (F32.val a) ≤ 1 / 2 ^ (j + 1) * (1 + 1 / 2 ^ 40) := by
    have h := (abs_le.1 (far_series hlo16.le)).1
    have hv1 : 32 / F32.val a ^ 2 ≤ 1 / 2 ^ 43 := by
      rw [hA, div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (by positivity) hj24 2
      norm_num at this ⊢; linarith only [this]
    have hv0 : 0 < 32 / F32.val a ^ 2 := by positivity
    have hL := Mathri.Special.Erfcx.abs_pv_sub_le (R := 318 / 1000) (a := 32 / F32.val a ^ 2) (b := 0)
      (by rw [abs_of_pos hv0]; push_cast; refine hv1.trans (by norm_num))
      (by rw [abs_zero]; push_cast; norm_num) (asymL 13)
    have e0 : pv (asymL 13) 0 = 1 := by
      have : (asymL 13).headD 0 = 1 := by decide +kernel
      obtain ⟨c, l, hc⟩ : ∃ c l, asymL 13 = c :: l := ⟨_, _, rfl⟩
      rw [hc] at this ⊢
      simp only [List.headD_cons] at this
      simp [this]
    have hLb : Mathri.Special.Erfcx.pvL (318 / 1000) (asymL 13) ≤ 1 := by decide +kernel
    have hLb' := (Rat.cast_le (K := ℝ)).2 hLb
    push_cast at hLb'
    rw [e0, sub_zero, abs_of_pos hv0] at hL
    have h2 := (abs_le.1 hL).2
    have h3 := mul_le_mul_of_nonneg_left hLb' hv0.le
    have h4 : 2 * F32.val a * dawsonR (F32.val a) ≤ 1 + 1 / 2 ^ 40 := by
      have h5 : (1 : ℝ) / 2 ^ 43 + 1 / 2 ^ 55 ≤ 1 / 2 ^ 40 := by norm_num
      linarith only [h, h2, h3, hv1, h5]
    rw [← eP, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith only [h4]
  have hP : (0 : ℝ) < 1 / 2 ^ (j + 1) := by positivity
  have hP1 : (1 : ℝ) / 2 ^ (j + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hy2 : val (kval m a) ≤ 1 / 2 ^ (j + 1) * (1 + 1 / 2 ^ 39) := by
    have h := (abs_le.1 ye).2
    unfold kval
    have h1 : (1 + 1 / 2 ^ 49) * dawsonR (F32.val a) ≤
        (1 + 1 / 2 ^ 49) * (1 / 2 ^ (j + 1) * (1 + 1 / 2 ^ 40)) :=
      mul_le_mul_of_nonneg_left hF2 (by positivity)
    have h2 : (1 + 1 / 2 ^ 49) * ((1 : ℝ) / 2 ^ (j + 1) * (1 + 1 / 2 ^ 40)) ≤
        1 / 2 ^ (j + 1) * (1 + 1 / 2 ^ 39) := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (by norm_num) hP.le
    linarith only [h, h1, h2]
  -- the lower bound of `y`
  have hy1 : 1 / 2 ^ (j + 1) < val (kval m a) := by
    obtain ⟨zf, zv⟩ := extM_spec m ha
    have hkv : kval m a = farM m (extM m a) := by
      unfold kval valM
      dsimp only
      rw [Mathri.Special.Erfcx.word_A, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 32),
        ite_eq_right (by unfold Erf.wSmall; omega), ite_eq_right (by unfold Mathri.Erfc.wTiny; omega)]
    have h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
    have hj128 : (2 : ℝ) ^ j ≤ 2 ^ 127 := pow_le_pow_right₀ (by norm_num) (by omega)
    have haa : F32.val a * F32.val a ≤ 2 ^ 254 := by
      rw [hA]
      exact (mul_le_mul hj128 hj128 (by positivity) (by positivity)).trans (by norm_num)
    have haa1 : 101 ≤ F32.val a * F32.val a := by nlinarith only [hlo16]
    obtain ⟨sf, sv⟩ := mulM_exact (m := m) zf zf
      (by rw [zv, abs_of_pos (by positivity), h1023]; exact haa.trans (by norm_num))
      (by rw [zv]; exact Mathri.Special.Erfcx.sq_onGrid ha)
    rw [zv] at sv
    obtain ⟨cf, cv⟩ := Mathri.Special.Erfcx.c32_spec
    have hq0 : 0 < 32 / (F32.val a * F32.val a) := by positivity
    have hq1 : 32 / (F32.val a * F32.val a) ≤ 317 / 1000 := by
      rw [div_le_iff₀ (by positivity)]; linarith only [haa1]
    have hqb : |val (f64w Mathri.Special.Erfcx.w32) / val (mul64M m (extM m a) (extM m a))| ≤
        2 ^ (1023 : ℤ) := by
      rw [cv, show val (mul64M m (extM m a) (extM m a)) = _ from sv, abs_of_pos hq0, h1023]
      exact hq1.trans (by norm_num)
    have hs0 : 0 < val (mul64M m (extM m a) (extM m a)) := by
      rw [show val (mul64M m (extM m a) (extM m a)) = _ from sv]; positivity
    have v0 := divM_nonneg m cf sf (by rw [cv]; norm_num) hs0 hqb
    obtain ⟨vf, ve⟩ := divM_err m cf sf hs0.ne' hqb
    rw [cv, show val (ExecFloat.Binary.mul (extM m a) (extM m a) m) = _ from sv,
      abs_of_pos hq0, show u = 1 / 2 ^ 53 by norm_num [u]] at ve
    have hη : 2 * η ≤ 1 / 2 ^ 60 := by norm_num [η]
    obtain ⟨Sf, Sg⟩ := sum_ge m vf v0 (by
      have := (abs_le.1 ve).2; norm_num at this hη ⊢; linarith only [this, hη, hq1])
    -- `t = 1/(2a)`, exactly
    obtain ⟨hf, hv'⟩ : Fin64 (f64w wHalf) ∧ val (f64w wHalf) = 1 / 2 := by
      obtain ⟨f, v⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
      exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩
    have et : 1 / 2 / F32.val a = 1 / 2 ^ (j + 1) := by rw [← eP]; field_simp
    have grid : ∀ k : ℤ, |k| < 2 ^ 53 → ∀ b : ℕ, b ≤ 1000 →
        OnGrid ((k : ℝ) * (1 / 2 ^ b)) := fun k hk b hb => by
      have : (1 : ℝ) / 2 ^ b = 2 ^ (-(b : ℤ)) := by rw [zpow_neg, zpow_natCast, one_div]
      rw [this]; exact onGrid_of_int k _ hk (by omega)
    obtain ⟨tf, tv⟩ := divM_spec m hf zf (by rw [zv]; exact hp.ne') (by
      rw [hv', zv, et, abs_of_pos hP, h1023]; exact hP1.trans (by norm_num))
    rw [hv', zv, et, roundAtM_of_onGrid m (by simpa using grid 1 (by norm_num) (j + 1) (by omega))] at tv
    -- `S ≤ 2`, from `y`'s own bound of the kernel
    obtain ⟨Sf', Se⟩ := Erf.hornerM_HornerErr m (R := 318 / 1000) (by norm_num) (by norm_num) vf (by
      rw [abs_of_nonneg v0]; push_cast
      have := (abs_le.1 ve).2; norm_num at this hη ⊢; linarith only [this, hη, hq1])
      (ws := asymP) (forall₂_dq (by decide +kernel)) (by decide +kernel) (by decide)
    set vv := div64M m (f64w Mathri.Special.Erfcx.w32) (mul64M m (extM m a) (extM m a)) with hvv
    rw [hornerR_eq_pv] at Se
    have hvR : |val vv| ≤ ((318 / 1000 : ℚ) : ℝ) := by
      rw [abs_of_nonneg v0]; push_cast
      have := (abs_le.1 ve).2; norm_num at this hη ⊢; linarith only [this, hη, hq1]
    have hSb : hornerE (318 / 1000) (asymP.map dq) + pabs (asymP.map dq) (318 / 1000) ≤ 2 := by
      decide +kernel
    have hSb' := (Rat.cast_le (K := ℝ)).2 hSb
    push_cast at hSb'
    have hSu : val (hornerM m vv asymP) ≤ 2 := by
      have h1 := (abs_le.1 Se).2
      have h2 := (abs_le.1 (abs_pv_le hvR (asymP.map dq))).2
      linarith only [h1, h2, hSb']
    have hS0 : 0 ≤ val (hornerM m vv asymP) := le_trans (by positivity) Sg
    obtain ⟨-, yv⟩ := mulM_spec m tf Sf (by
      rw [tv, abs_of_nonneg (mul_nonneg hP.le hS0), h1023]
      have := mul_le_mul hP1 hSu hS0 (by norm_num)
      refine this.trans (by norm_num))
    rw [tv] at yv
    rw [hkv, show val (farM m (extM m a)) = _ from yv]
    have hg : OnGrid ((1 : ℝ) / 2 ^ (j + 1) * (1 + 1 / 2 ^ 52)) := by
      have h := grid (2 ^ 52 + 1) (by norm_num) (j + 1 + 52) (by omega)
      have : (((2 ^ 52 + 1 : ℤ)) : ℝ) * (1 / 2 ^ (j + 1 + 52)) =
          (1 : ℝ) / 2 ^ (j + 1) * (1 + 1 / 2 ^ 52) := by
        rw [pow_add]; push_cast; field_simp; norm_num
      rwa [this] at h
    have hmono := Model.roundAt_mono F64.fmt (mul_le_mul_of_nonneg_left Sg hP.le) m
    rw [roundAtM_of_onGrid m hg] at hmono
    refine lt_of_lt_of_le ?_ hmono
    exact lt_mul_of_one_lt_right hP (by norm_num)
  refine ⟨yf, powCell e, by rw [g1]; exact hy1, lt_of_lt_of_le (lt_of_le_of_lt hy2 ?_) g2, ?_,
    by rw [g1]; exact hF1, lt_of_lt_of_le (lt_of_le_of_lt hF2 ?_) g2⟩
  · exact mul_lt_mul_of_pos_left (by norm_num) hP
  · have := maxR_ge
    have h1 : (1 : ℝ) / 2 ^ (j + 1) * (1 + 1 / 2 ^ 39) ≤ 1 * 2 :=
      mul_le_mul hP1 (by norm_num) (by positivity) zero_le_one
    linarith only [this, h1, hy2]
  · exact mul_lt_mul_of_pos_left (by norm_num) hP

end Mathri.Special.Dawson
