/-
**The tiny inputs of `asinpi` in the directed modes** (`Mathri.Atanpi.F64.AnyMode.RowTiny.tiny`): NaN, or `asinpi x`
rounded in the mode.
-/
module

public import Mathri.Atanpi.F64.AnyMode.RowTinyFn
public import Mathri.Atanpi.Spec
public import Mathri.F64.Directed
public import Mathri.Atanpi.F64.AnyMode.Cell
import Mathri.Atanpi.F64.MulZReal
import Mathri.Atanpi.F64.MulReal
import Mathri.F64.ModeZiv
import Mathri.F64.ModeDD
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Class
import Mathri.Real.ArcTiny
import Mathri.Pow.F64.SelKer

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.RowTiny

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.Atanpi FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR (Mode)

/-! ## Constants -/

theorem vC : Fin64 (d64 wC) ∧ val (d64 wC) = 5734161139222659 / 2 ^ 54 := by
  have := of_decodes (w := wC) (q := 5734161139222659 / 2 ^ 54) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem vC0 : Fin64 (d64 wC0) ∧ val (d64 wC0) = 5734161139222658 / 2 ^ 54 := by
  have := of_decodes (w := wC0) (q := 5734161139222658 / 2 ^ 54) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem vlo : Fin64 (d64 wLo) ∧ val (d64 wLo) = -3201843939293227 / 2 ^ 107 := by
  have := of_decodes (w := wLo) (q := -3201843939293227 / 2 ^ 107) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem vhi : Fin64 (d64 wHi) ∧ val (d64 wHi) = -3184251753248811 / 2 ^ 107 := by
  have := of_decodes (w := wHi) (q := -3184251753248811 / 2 ^ 107) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem ip_lo : (5734161139222659 : ℝ) / 2 ^ 54 + -3201843939293227 / 2 ^ 107 + 63 / 2 ^ 70 ≤
    1 / Real.pi := by
  have h := (abs_le.1 ip_close2).2
  norm_num at h ⊢; linarith only [h]

private theorem ip_hi : 1 / Real.pi + 63 / 2 ^ 70 ≤
    (5734161139222659 : ℝ) / 2 ^ 54 + -3184251753248811 / 2 ^ 107 := by
  have h := (abs_le.1 ip_close2).1
  norm_num at h ⊢; linarith only [h]

/-- `asinpi X` against `X/π` for a tiny `X`. -/
private theorem tiny_near {X : ℝ} (h : |X| < 1 / 2 ^ 32) :
    |asinpiR X - 1 / Real.pi * X| ≤ |X| * (1 / 2 ^ 66) := by
  have aX := abs_nonneg X
  have hp : 0 < 1 / Real.pi := by positivity
  unfold asinpiR
  rw [show Real.arcsin X / Real.pi - 1 / Real.pi * X = (Real.arcsin X - X) * (1 / Real.pi) by ring, abs_mul,
    abs_of_pos hp]
  have h2 : |X| ^ 2 ≤ (1 / 2 ^ 32) ^ 2 := pow_le_pow_left₀ aX h.le 2
  have h3 : |X| ^ 3 / 2 ≤ |X| * (1 / 2 ^ 65) := by
    have := mul_le_mul_of_nonneg_left h2 aX
    rw [show |X| ^ 3 = |X| * |X| ^ 2 by ring]
    norm_num at this ⊢; linarith only [this]
  refine (mul_le_mul ((Mathri.Real.arcsin_sub_le (h.trans (by norm_num))).trans h3) ip_close.2.2 hp.le
    (by positivity)).trans ?_
  norm_num; linarith only [aX]

private theorem le_maxR {r : ℝ} (h : r ≤ 2) : r ≤ maxR := by
  rw [maxR, posMax_eq]; exact h.trans (by norm_num)

/-! ## `2^-1009 ≤ |x| < 2^-32` -/

/-- One argument of the two roundings. -/
private theorem arg_near (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 1009 ≤ |val x|)
    (h1 : |val x| < 1 / 2 ^ 32) {w : ℕ} {W : ℝ} (hw : Fin64 (d64 w) ∧ val (d64 w) = W) (aW : |W| ≤ 1 / 2 ^ 50) :
    ∃ p : ℝ, Fin64 (lin m w x) ∧ val (lin m w x) = Model.roundAt fmt p m ∧
      |p - val x * (5734161139222659 / 2 ^ 54 + W)| ≤ |val x| * (33 / 2 ^ 70) := by
  set X := val x with hX
  have aX := abs_nonneg X
  have hη : 2 * η ≤ |X| * (1 / 2 ^ 65) := by
    have : 2 * η ≤ 1 / 2 ^ 1009 * (1 / 2 ^ 65) := by
      rw [show (1 : ℝ) / 2 ^ 1009 * (1 / 2 ^ 65) = 2 * 2 ^ (-1075 : ℤ) by
        rw [show (-1075 : ℤ) = -((1009 + 65 : ℕ) : ℤ) - 1 by norm_num, zpow_sub₀ (by norm_num), zpow_neg,
          zpow_natCast, pow_add]
        field_simp]
    exact this.trans (mul_le_mul_of_nonneg_right h0 (by norm_num))
  have aXW : |X * W| ≤ |X| * (1 / 2 ^ 50) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left aW aX
  obtain ⟨fm, em⟩ := mulM_err m hx hw.1 (by
    rw [hw.2, ← hX]
    refine big64 (aXW.trans ?_)
    norm_num at h1 ⊢; linarith only [h1])
  rw [hw.2, ← hX] at em
  have hd : |val (ExecFloat.Binary.mul x (d64 w) m) - X * W| ≤ |X| * (33 / 2 ^ 70) := by
    rw [u_eq] at em
    norm_num at em aXW hη ⊢; linarith only [em, aXW, hη, aX]
  have aw : |val (ExecFloat.Binary.mul x (d64 w) m)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.mul x (d64 w) m)) (X * W)
    norm_num at this hd aXW h1 ⊢; linarith only [this, hd, aXW, h1]
  obtain ⟨fy, vy⟩ := fmaM_val m vC.1 hx fm (big64 (by
    rw [vC.2, ← hX]
    have := mul_le_mul (show |(5734161139222659 : ℝ) / 2 ^ 54| ≤ 1 by norm_num [abs_of_pos]) h1.le aX (by norm_num)
    rw [← abs_mul] at this
    refine (abs_add_le _ _).trans ?_
    norm_num at this aw ⊢; linarith only [this, aw]))
  refine ⟨_, fy, vy, ?_⟩
  rw [vC.2, ← hX]
  have e : 5734161139222659 / 2 ^ 54 * X + val (ExecFloat.Binary.mul x (d64 w) m) -
    X * (5734161139222659 / 2 ^ 54 + W) = val (ExecFloat.Binary.mul x (d64 w) m) - X * W := by ring
  rw [e]; exact hd

private theorem lin_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 1009 ≤ |val x|)
    (h1 : |val x| < 1 / 2 ^ 32) (he : lin m wLo x = lin m wHi x) : IsRound m (asinpiR (val x)) (lin m wLo x) := by
  obtain ⟨p, fy, vy, ey⟩ := arg_near m hx h0 h1 vlo (by rw [abs_of_neg (by norm_num)]; norm_num)
  obtain ⟨q, fz, vz, ez⟩ := arg_near m hx h0 h1 vhi (by rw [abs_of_neg (by norm_num)]; norm_num)
  have hv := tiny_near h1
  have hpq : Model.roundAt fmt p m = Model.roundAt fmt q m := by rw [← vy, ← vz, he]
  have hr : Model.roundAt fmt (asinpiR (val x)) m = Model.roundAt fmt p m := by
    have hL := ip_lo
    have hU := ip_hi
    clear h0 h1 he vy vz fy fz hx
    generalize asinpiR (val x) = v at *
    generalize (5734161139222659 : ℝ) / 2 ^ 54 + -3201843939293227 / 2 ^ 107 = l at *
    generalize (5734161139222659 : ℝ) / 2 ^ 54 + -3184251753248811 / 2 ^ 107 = r at *
    generalize 1 / Real.pi = c at *
    generalize val x = X at *
    have by1 := abs_le.1 ey
    have bz1 := abs_le.1 ez
    have bv := abs_le.1 hv
    rcases le_total 0 X with s | s
    · rw [abs_of_nonneg s] at by1 bz1 bv
      have t1 := mul_le_mul_of_nonneg_left hL s
      have t2 := mul_le_mul_of_nonneg_left hU s
      refine roundAtM_squeeze m ?_ ?_ hpq
      · norm_num at by1 bv t1 ⊢; linarith only [by1.2, bv.1, t1, s]
      · norm_num at bz1 bv t2 ⊢; linarith only [bz1.1, bv.2, t2, s]
    · rw [abs_of_nonpos s] at by1 bz1 bv
      have t1 := mul_le_mul_of_nonpos_left hL s
      have t2 := mul_le_mul_of_nonpos_left hU s
      rw [hpq]
      refine roundAtM_squeeze m ?_ ?_ hpq.symm
      · norm_num at bz1 bv t2 ⊢; linarith only [bz1.2, bv.1, t2, s]
      · norm_num at by1 bv t1 ⊢; linarith only [by1.1, bv.2, t1, s]
  -- the result is not zero
  have big : 1 / 2 ^ 1012 ≤ |asinpiR (val x)| := by
    have h2 := abs_sub_abs_le_abs_sub (1 / Real.pi * val x) (asinpiR (val x))
    rw [abs_sub_comm (1 / Real.pi * val x), abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)] at h2
    have h3 := mul_le_mul_of_nonneg_right ip_close.2.1 (abs_nonneg (val x))
    have h4 : (1 : ℝ) / 2 ^ 1012 = 1 / 2 ^ 1009 * (1 / 2 ^ 3) := by
      rw [show (1012 : ℕ) = 1009 + 3 by rfl, pow_add]; field_simp
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_right h0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 3)
    have a := abs_nonneg (val x)
    norm_num at h5 hv h3 h2 ⊢; linarith only [h5, hv, h3, h2, a]
  have small : |asinpiR (val x)| ≤ 1 := by
    have h2 := abs_sub_abs_le_abs_sub (asinpiR (val x)) (1 / Real.pi * val x)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)] at h2
    have h3 := mul_le_mul_of_nonneg_right ip_close.2.2 (abs_nonneg (val x))
    norm_num at h1 hv h3 h2 ⊢; linarith only [h1, hv, h3, h2]
  have g : OnGrid (1 / 2 ^ 1012) := onGrid_pow 1012 (by norm_num)
  have gp : (0 : ℝ) < 1 / 2 ^ 1012 := by positivity
  have g1 : OnGrid (-1) := onGrid_neg onGrid_one
  have up := Model.roundAt_mono fmt (abs_le.1 small).2 m
  have dn := Model.roundAt_mono fmt (abs_le.1 small).1 m
  rw [roundAtM_of_onGrid m onGrid_one] at up
  rw [roundAtM_of_onGrid m g1] at dn
  unfold IsRound
  rw [ite_eq_left (le_maxR ((abs_le.2 ⟨dn, up⟩).trans (by norm_num)))]
  refine ⟨fy, vy.trans hr.symm, fun e => absurd e ?_⟩
  rcases le_total 0 (asinpiR (val x)) with s | s
  · rw [abs_of_nonneg s] at big
    have := Model.roundAt_mono fmt big m
    rw [roundAtM_of_onGrid m g] at this
    exact (gp.trans_le this).ne'
  · rw [abs_of_nonpos s] at big
    have := Model.roundAt_mono fmt (show asinpiR (val x) ≤ -(1 / 2 ^ 1012) by linarith only [big]) m
    rw [roundAtM_of_onGrid m (onGrid_neg g)] at this
    exact (this.trans_lt (neg_lt_zero.2 gp)).ne

/-! ## `|x| < 2^-1021` -/

/-- Rounding where the grid has step `2^e`. -/
theorem round_step (m : Mode) {t : ℝ} {e : ℤ}
    (h : cexp binaryRadix (Model.fexpOf fmt) (t * 2 ^ e) = e) :
    Model.roundAt fmt (t * 2 ^ e) m = (roundingFunction m t : ℝ) * 2 ^ e := by
  rw [Model.roundAt_eq_round]
  unfold Formats.Flocq.round FloatLib.Floats.Formats.Flocq.toReal scaledMantissa
  simp only
  rw [h]
  simp only [bpow_two]
  rw [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]

private theorem cexp_sub {t : ℝ} (h0 : t ≠ 0) (h : |t| < 2 ^ 52) :
    cexp binaryRadix (Model.fexpOf fmt) (t * 2 ^ (-1074 : ℤ)) = -1074 := by
  have g0 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  have hm := magnitude_le_of_abs_lt_bpow binaryRadix (t * 2 ^ (-1074 : ℤ)) (-1022) (mul_ne_zero h0 g0.ne') (by
    rw [bpow_two, abs_mul, abs_of_pos g0, show (-1022 : ℤ) = 52 + -1074 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast h) g0)
  unfold cexp Model.fexpOf fltExp
  rw [fmt_minSub, fmt_frac]
  push_cast
  exact max_eq_right (by omega)

theorem cexp_B {t : ℝ} (h0 : 2 ^ 52 ≤ |t|) (h : |t| < 2 ^ 53) :
    cexp binaryRadix (Model.fexpOf fmt) (t * 2 ^ (-474 : ℤ)) = -474 := by
  have g0 : (0 : ℝ) < 2 ^ (-474 : ℤ) := by positivity
  have hm := magnitude_eq_of_bpow_bounds binaryRadix (t * 2 ^ (-474 : ℤ)) (-421) (by
    rw [bpow_two, abs_mul, abs_of_pos g0, show (-421 - 1 : ℤ) = 52 + -474 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h0) g0.le) (by
    rw [bpow_two, abs_mul, abs_of_pos g0, show (-421 : ℤ) = 53 + -474 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast h) g0)
  unfold cexp Model.fexpOf fltExp
  rw [fmt_minSub, fmt_frac, hm]
  norm_num

/-- The sign of `s`. -/
def sg (s : Bool) : ℤ := if s then -1 else 1

/-- Rounding in a directed mode is the same to multiples of `2^-1074` and, after `±2^52`, of `2^-474`. -/
private theorem shift {m : Mode} (hm : IvDir m) (s : Bool) {T : ℝ} (h0 : 0 < T) (h1 : T ≤ 2 ^ 52 - 1) :
    ∃ k : ℕ, k < 2 ^ 52 ∧
      Model.roundAt fmt (sg s * T * 2 ^ (-1074 : ℤ)) m = sg s * (k : ℝ) * 2 ^ (-1074 : ℤ) ∧
      Model.roundAt fmt (sg s * (2 ^ 52 + T) * 2 ^ (-474 : ℤ)) m =
        sg s * ((2 ^ 52 + k : ℕ) : ℝ) * 2 ^ (-474 : ℤ) := by
  have a1 : |(sg s : ℝ)| = 1 := by cases s <;> simp [sg]
  rw [round_step m (cexp_sub (by
      intro h
      have := congrArg abs h
      rw [abs_mul, a1, one_mul, abs_zero, abs_of_pos h0] at this; exact h0.ne' this)
      (by rw [abs_mul, a1, one_mul, abs_of_pos h0]; linarith only [h1])),
    round_step m (cexp_B (by rw [abs_mul, a1, one_mul, abs_of_pos (by positivity)]; linarith only [h0])
      (by rw [abs_mul, a1, one_mul, abs_of_pos (by positivity)]; linarith only [h1]))]
  have f0 : 0 ≤ ⌊T⌋ := Int.floor_nonneg.2 h0.le
  have f1 : ⌊T⌋ < 2 ^ 52 := Int.floor_lt.2 (by push_cast; linarith only [h1])
  have c0 : 0 ≤ ⌈T⌉ := Int.ceil_nonneg h0.le
  have c1 : ⌈T⌉ < 2 ^ 52 := by
    have : ⌈T⌉ ≤ 2 ^ 52 - 1 := Int.ceil_le.2 (by push_cast; linarith only [h1])
    omega
  have fl : ((⌊T⌋.toNat : ℕ) : ℤ) = ⌊T⌋ := Int.toNat_of_nonneg f0
  have cl : ((⌈T⌉.toNat : ℕ) : ℤ) = ⌈T⌉ := Int.toNat_of_nonneg c0
  have key : ∀ (k : ℕ) (a b : ℤ), a = sg s * (k : ℤ) → b = sg s * (2 ^ 52 + k : ℤ) →
      (a : ℝ) * 2 ^ (-1074 : ℤ) = sg s * (k : ℝ) * 2 ^ (-1074 : ℤ) ∧
      (b : ℝ) * 2 ^ (-474 : ℤ) = sg s * ((2 ^ 52 + k : ℕ) : ℝ) * 2 ^ (-474 : ℤ) := by
    rintro k a b rfl rfl; push_cast; exact ⟨rfl, rfl⟩
  have e1 : ⌊(2 : ℝ) ^ 52 + T⌋ = 2 ^ 52 + ⌊T⌋ := by
    rw [← Int.floor_intCast_add, Int.cast_pow, Int.cast_ofNat]
  have e2 : ⌈(2 : ℝ) ^ 52 + T⌉ = 2 ^ 52 + ⌈T⌉ := by
    rw [← Int.ceil_intCast_add, Int.cast_pow, Int.cast_ofNat]
  have p : (0 : ℝ) < 2 ^ 52 + T := by positivity
  cases s
  · simp only [sg, Bool.false_eq_true, ite_false, Int.cast_one, one_mul] at key ⊢
    rcases hm with rfl | rfl | rfl
    · exact ⟨⌊T⌋.toNat, by omega, key _ _ _ fl.symm (by rw [fl]; exact e1)⟩
    · exact ⟨⌈T⌉.toNat, by omega, key _ _ _ cl.symm (by rw [cl]; exact e2)⟩
    · refine ⟨⌊T⌋.toNat, by omega, key _ _ _ ?_ ?_⟩
      · rw [fl]; exact truncRound_eq_floor h0.le
      · rw [fl]; exact (truncRound_eq_floor p.le).trans e1
  · simp only [sg, ite_true, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at key ⊢
    rcases hm with rfl | rfl | rfl
    · refine ⟨⌈T⌉.toNat, by omega, key _ _ _ ?_ ?_⟩
      · rw [cl]; exact Int.floor_neg
      · rw [cl]; exact Int.floor_neg.trans (by rw [e2])
    · refine ⟨⌊T⌋.toNat, by omega, key _ _ _ ?_ ?_⟩
      · rw [fl]; exact Int.ceil_neg
      · rw [fl]; exact Int.ceil_neg.trans (by rw [e1])
    · refine ⟨⌊T⌋.toNat, by omega, key _ _ _ ?_ ?_⟩
      · rw [fl]; exact (truncRound_eq_ceil (neg_nonpos.2 h0.le)).trans Int.ceil_neg
      · rw [fl]; exact (truncRound_eq_ceil (neg_nonpos.2 p.le)).trans (Int.ceil_neg.trans (by rw [e1]))

/-- The word of `B` with the sign of `x`. -/
private theorem word_B (x : Binary64) :
    (wB ||| (bits64 x &&& wSgn64)).toNat =
      (if decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x) then 2 ^ 63 else 0) + 600 * 2 ^ 52 + 2 ^ 52 := by
  unfold wSgn64 wB
  rw [sp64_sign_mask _ (toNatBits_lt64 x)]
  by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left h, decide_eq_false (not_le.2 h)]; rfl
  · rw [ite_eq_right h, decide_eq_true (not_lt.1 h)]; rfl

/-- The operands of `sub`: `X = ±w·2^-474` and `B = ±2^52·2^-474`, `w` the word of `|x|`. -/
theorem sub_args (m : Mode) {x : Binary64} (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53) :
    (Fin64 (ExecFloat.Binary.mul x (d64 wS) m) ∧ val (ExecFloat.Binary.mul x (d64 wS) m) =
      sg (decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x)) * (ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) *
        2 ^ (-474 : ℤ)) ∧
    (Fin64 (.ofNatBits (wB ||| (bits64 x &&& wSgn64)).toNat : Binary64) ∧
      val (.ofNatBits (wB ||| (bits64 x &&& wSgn64)).toNat : Binary64) =
        sg (decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x)) * 2 ^ 52 * 2 ^ (-474 : ℤ)) ∧
    val x = sg (decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x)) *
      ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) * 2 ^ (-1074 : ℤ)) := by
  have hB := word_B x
  have hxw := toNatBits_lt64 x
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hwd
  have hxs : ExecFloat.Binary.toNatBits x =
      (if decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x) = true then 2 ^ 63 else 0) + 0 * 2 ^ 52 + w := by
    by_cases h : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x
    · rw [decide_eq_true h, ite_eq_left rfl]; omega
    · rw [decide_eq_false h, ite_eq_right (by decide)]; omega
  generalize decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x) = s at *
  have a1 : |(sg s : ℝ)| = 1 := by cases s <;> simp [sg]
  have sgr : (if s = true then (-1 : ℝ) else 1) = sg s := by cases s <;> simp [sg]
  obtain ⟨fx, vx⟩ := val_ofNatBits_grid s 0 w hw.le (by norm_num) (.inl rfl)
  rw [← hxs, ExecFloat.Binary.ofNatBits_toNatBits, sgr, Nat.cast_zero, zero_sub] at vx
  rw [← hxs, ExecFloat.Binary.ofNatBits_toNatBits] at fx
  obtain ⟨fB, vB⟩ := val_ofNatBits_grid s 600 (2 ^ 52) (by norm_num) (by norm_num) (.inr le_rfl)
  rw [← hB] at fB vB
  rw [sgr] at vB
  have hk : Fin64 (d64 wS) ∧ val (d64 wS) = 2 ^ (600 : ℤ) := by
    have := of_decodes (w := wS) (q := 2 ^ 600) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; push_cast; norm_cast⟩
  have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have w1 : (w : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hw.le
  have g1 : (2 : ℝ) ^ (-474 : ℤ) ≤ 1 / 2 ^ 60 := by
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g0 : (0 : ℝ) < 2 ^ (-474 : ℤ) := by positivity
  have hp : val x * val (d64 wS) = ((sg s * (w : ℤ) : ℤ) : ℝ) * 2 ^ (-474 : ℤ) := by
    rw [vx, hk.2, mul_assoc, ← zpow_add₀ (by norm_num)]; push_cast; norm_num
  obtain ⟨fX, vX⟩ := mulM_exact m fx hk.1 (by
    rw [hp]; push_cast
    rw [abs_mul, abs_mul, a1, one_mul, abs_of_nonneg w0, abs_of_pos g0]
    exact (le_trans ((mul_le_mul w1 g1 g0.le (by positivity)).trans (by norm_num : _ ≤ (2 : ℝ) ^ 64)) two64_le))
    (by
      rw [hp]
      refine onGrid_of_int _ _ ?_ (by norm_num)
      cases s <;> simp only [sg, ite_true, Bool.false_eq_true, ite_false] <;> rw [abs_lt] <;> omega)
  refine ⟨⟨fX, by rw [vX, hp]; push_cast; ring⟩, ⟨fB, by rw [vB]; push_cast; ring⟩, by rw [vx]; ring⟩

/-- `sub` rounds `±(2^52 + C·w)` at `2^-474`, `w` the word of `|x|`. -/
theorem sub_val (m : Mode) {x : Binary64} (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53) {c : ℕ}
    {C : ℝ} (hc : Fin64 (d64 c) ∧ val (d64 c) = C) (c0 : 0 ≤ C) (c1 : C ≤ 2 / 5) :
    val (sub m c x) = Model.roundAt fmt (sg (decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x)) *
      (2 ^ 52 + C * (ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ)) * 2 ^ (-474 : ℤ)) m := by
  obtain ⟨⟨fX, vX⟩, ⟨fB, vB⟩, -⟩ := sub_args m hw
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hwd
  generalize decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x) = s at *
  have a1 : |(sg s : ℝ)| = 1 := by cases s <;> simp [sg]
  have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have w1 : (w : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hw.le
  have g1 : (2 : ℝ) ^ (-474 : ℤ) ≤ 1 / 2 ^ 60 := by
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g0 : (0 : ℝ) < 2 ^ (-474 : ℤ) := by positivity
  have es : val (d64 c) * val (ExecFloat.Binary.mul x (d64 wS) m) +
      val (ExecFloat.Binary.ofNatBits (wB ||| (bits64 x &&& wSgn64)).toNat : Binary64) =
      sg s * (2 ^ 52 + C * w) * 2 ^ (-474 : ℤ) := by
    rw [hc.2, vX, vB]; ring
  have ht : 2 ^ 52 + C * w ≤ 2 ^ 53 := by
    have := mul_le_mul c1 w1 w0 (by norm_num)
    linarith only [this, show (2 / 5 : ℝ) * 2 ^ 53 ≤ 2 ^ 52 by norm_num]
  have cw := mul_nonneg c0 w0
  have r := (fmaM_val m hc.1 fX fB (by
    rw [es, abs_mul, abs_mul, a1, one_mul, abs_of_pos g0, abs_of_pos (by positivity)]
    exact le_trans ((mul_le_mul ht g1 g0.le (by norm_num)).trans (by norm_num : _ ≤ (2 : ℝ) ^ 64)) two64_le)).2
  rw [es] at r
  exact r

/-- `asinpi` of a tiny positive number is strictly between its products with the two constants. -/
theorem sub_between {X : ℝ} (h0 : 0 < X) (h1 : X < 1 / 2 ^ 32) :
    5734161139222658 / 2 ^ 54 * X < asinpiR X ∧ asinpiR X < 5734161139222659 / 2 ^ 54 * X := by
  have hv := tiny_near (X := X) (by rw [abs_of_pos h0]; exact h1)
  rw [abs_of_pos h0] at hv
  have bv := abs_le.1 hv
  have hi := abs_le.1 ip_close2
  have l := mul_lt_mul_of_pos_right (show (5734161139222658 : ℝ) / 2 ^ 54 + 1 / 2 ^ 60 < 1 / Real.pi by
    have := hi.2; norm_num at this ⊢; linarith only [this]) h0
  have r := mul_lt_mul_of_pos_right (show 1 / Real.pi < (5734161139222659 : ℝ) / 2 ^ 54 - 1 / 2 ^ 60 by
    have := hi.1; norm_num at this ⊢; linarith only [this]) h0
  constructor
  · norm_num at bv l ⊢; linarith only [bv.1, l, h0]
  · norm_num at bv r ⊢; linarith only [bv.2, r, h0]

private theorem sub_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hz : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53) (he : sub m wC0 x = sub m wC x) :
    IsRound m (asinpiR (val x)) (.ofNatBits (bits64 (sub m wC0 x) - wB).toNat) := by
  have vy := sub_val m hw vC0 (by norm_num) (by norm_num)
  have vz := sub_val m hw vC (by norm_num) (by norm_num)
  have hxw := toNatBits_lt64 x
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hwd
  have hxs : ExecFloat.Binary.toNatBits x =
      (if decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x) = true then 2 ^ 63 else 0) + 0 * 2 ^ 52 + w := by
    by_cases h : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x
    · rw [decide_eq_true h, ite_eq_left rfl]; omega
    · rw [decide_eq_false h, ite_eq_right (by decide)]; omega
  generalize decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x) = s at *
  have sgr : (if s = true then (-1 : ℝ) else 1) = sg s := by cases s <;> simp [sg]
  obtain ⟨-, vx⟩ := val_ofNatBits_grid s 0 w hw.le (by norm_num) (.inl rfl)
  rw [← hxs, ExecFloat.Binary.ofNatBits_toNatBits, sgr, Nat.cast_zero, zero_sub, mul_assoc] at vx
  have g0 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  have w0 : (0 : ℝ) < w := by exact_mod_cast hz
  have w1 : (w : ℝ) < 2 ^ 53 := by exact_mod_cast hw
  have X0 : 0 < (w : ℝ) * 2 ^ (-1074 : ℤ) := mul_pos w0 g0
  have X1 : (w : ℝ) * 2 ^ (-1074 : ℤ) < 1 / 2 ^ 32 := by
    have h2 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 2 ^ 90 := by
      rw [show (1 : ℝ) / 2 ^ 90 = 2 ^ (-90 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact (mul_lt_mul w1 h2 g0 (by positivity)).trans_le (by norm_num)
  obtain ⟨b1, b2⟩ := sub_between X0 X1
  -- `asinpi x = ±T·2^-1074`
  obtain ⟨T, hT⟩ : ∃ T, T = asinpiR ((w : ℝ) * 2 ^ (-1074 : ℤ)) / 2 ^ (-1074 : ℤ) := ⟨_, rfl⟩
  have hTu : asinpiR ((w : ℝ) * 2 ^ (-1074 : ℤ)) = T * 2 ^ (-1074 : ℤ) := by rw [hT, div_mul_cancel₀ _ g0.ne']
  rw [hTu, ← mul_assoc] at b1 b2
  have t1 := lt_of_mul_lt_mul_right b1 g0.le
  have t2 := lt_of_mul_lt_mul_right b2 g0.le
  have T0 : 0 < T := lt_trans (by positivity) t1
  have T1 : T ≤ 2 ^ 52 - 1 := by
    have := mul_le_mul_of_nonneg_left w1.le (show (0 : ℝ) ≤ 5734161139222659 / 2 ^ 54 by positivity)
    norm_num at t2 this ⊢; linarith only [t2, this]
  have hv : asinpiR (val x) = sg s * T * 2 ^ (-1074 : ℤ) := by
    rw [vx]
    cases s
    · simp only [sg, Bool.false_eq_true, ite_false, Int.cast_one, one_mul]; exact hTu
    · simp only [sg, ite_true, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      rw [← hTu]; unfold asinpiR; rw [Real.arcsin_neg, neg_div]
  obtain ⟨k, k1, k2, k3⟩ := shift hm s T0 T1
  -- the two roundings enclose that of `±(2^52 + T)`
  have hr : val (sub m wC0 x) = sg s * ((2 ^ 52 + k : ℕ) : ℝ) * 2 ^ (-474 : ℤ) := by
    rw [← k3, vy]
    have e := vy.symm.trans ((congrArg val he).trans vz)
    have gB : (0 : ℝ) < 2 ^ (-474 : ℤ) := by positivity
    have l1 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ 52 + 5734161139222658 / 2 ^ 54 * w ≤ 2 ^ 52 + T by
      linarith only [t1]) gB.le
    have l2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ 52 + T ≤ 2 ^ 52 + 5734161139222659 / 2 ^ 54 * w by
      linarith only [t2]) gB.le
    cases s
    · simp only [sg, Bool.false_eq_true, ite_false, Int.cast_one, one_mul] at e ⊢
      exact (roundAtM_squeeze m l1 l2 e).symm
    · simp only [sg, ite_true, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at e ⊢
      rw [e]
      exact (roundAtM_squeeze m (neg_le_neg l2) (neg_le_neg l1) e.symm).symm
  obtain ⟨-, vg⟩ := val_ofNatBits_grid s 600 (2 ^ 52 + k) (by omega) (by norm_num) (.inr (by omega))
  rw [sgr] at vg
  have ey : sub m wC0 x = d64 ((if s = true then 2 ^ 63 else 0) + 600 * 2 ^ 52 + (2 ^ 52 + k)) := by
    refine Mathri.Pow.F64.Sel.eq_of_val (by rw [hr, vg]; norm_num) ?_
    rw [vg]
    have a : (sg s : ℝ) ≠ 0 := by cases s <;> simp [sg]
    have b : ((2 ^ 52 + k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 2 ^ 52 + k ≠ 0 by omega)
    exact mul_ne_zero (mul_ne_zero a b) (by positivity)
  have ew : (bits64 (sub m wC0 x) - wB).toNat = (if s = true then 2 ^ 63 else 0) + 0 * 2 ^ 52 + k := by
    have hl : (if s = true then 2 ^ 63 else 0) + 600 * 2 ^ 52 + (2 ^ 52 + k) < 2 ^ 64 := by split_ifs <;> omega
    rw [ey, BitVec.toNat_sub, sp64_bits, toNatBits_ofNatBits_lt _ hl,
      show wB.toNat = 0x2590000000000000 from rfl]
    split_ifs <;> omega
  rw [ew]
  obtain ⟨fr, vr⟩ := val_ofNatBits_grid s 0 k (by omega) (by norm_num) (.inl rfl)
  rw [sgr, Nat.cast_zero, zero_sub] at vr
  rw [hv]
  unfold IsRound
  have a1 : |(sg s : ℝ)| = 1 := by cases s <;> simp [sg]
  rw [k2, ite_eq_left (le_maxR (by
    rw [abs_mul, abs_mul, a1, one_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos g0]
    have h1 : (k : ℝ) ≤ 2 ^ 52 := by exact_mod_cast k1.le
    have h2 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 2 ^ 90 := by
      rw [show (1 : ℝ) / 2 ^ 90 = 2 ^ (-90 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact (mul_le_mul h1 h2 g0.le (by positivity)).trans (by norm_num)))]
  refine ⟨fr, vr, fun _ => ?_⟩
  have tg := mul_pos T0 g0
  unfold signBit
  rw [toNatBits_ofNatBits_lt _ (by split_ifs <;> omega), decide_eq_true_iff]
  cases s
  · simp only [sg, Bool.false_eq_true, ite_false, Int.cast_one, one_mul]
    exact iff_of_false (by omega) (not_lt.2 tg.le)
  · simp only [sg, ite_true, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    exact iff_of_true (by omega) (neg_lt_zero.2 tg)

/-! ## The program -/

private theorem bits_inj {a b : Binary64} (h : bits64 a = bits64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rw [sp64_bits, sp64_bits] at this
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, ← ExecFloat.Binary.ofNatBits_toNatBits b, this]

/-- **The tiny inputs**: NaN, or `asinpi x` rounded in the mode. -/
theorem tiny_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x)
    (hz : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    tiny m x = d64 0x7ff8000000000000 ∨ IsRound m (asinpiR (val x)) (tiny m x) := by
  unfold tiny
  split_ifs with h1 h2 h3 h4
  · refine .inr (lin_spec m hx ?_ ?_ (bits_inj h2))
    all_goals
      have hb : (absW x).toNat < 2 ^ 63 := by rw [sp64_absW]; omega
      rw [BitVec.toNat_sub, show (0x00e0000000000000#64).toNat = 0x00e0000000000000 from rfl] at h1
      have hw : 0x00e0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3df0000000000000 := by rw [← sp64_absW]; omega
    · refine le_trans (le_of_eq ?_) (word_ge hx (c := 0x00e0000000000000) (by norm_num) (not_lt.2 hw.1))
      unfold wordAbs; norm_num
    · refine ((word_cmp hx (c := 0x3df0000000000000) (by norm_num)).1 hw.2).trans_le (le_of_eq ?_)
      unfold wordAbs; norm_num
  · exact .inl rfl
  · refine .inr (sub_spec hm hz ?_ (bits_inj h4))
    rw [sp64_absW] at h3; exact h3
  · exact .inl rfl
  · exact .inl rfl

end Mathri.Atanpi.F64.AnyMode.RowTiny
