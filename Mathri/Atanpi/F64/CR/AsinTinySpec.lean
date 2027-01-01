/-
What the blocks of `Mathri.Atanpi.F64.CR.AsinTinyFn` return: `asinpi x` correctly rounded.
-/
module

public import Mathri.Atanpi.F64.CR.AsinTinyFn
public import Mathri.Atanpi.Spec
import Mathri.Atanpi.F64.MulZReal
import Mathri.Atanpi.F64.MulReal
import Mathri.Atanpi.F64.CR.Spec
import Mathri.Atan.F64.FnEval
import Mathri.Atan.F64.CR.FastSpecOut
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.ArcTiny
import Mathri.Exp2.F64.CR.AccOut
import Mathri.Pow.F64.SelKer

@[expose] public section

namespace Mathri.Atanpi

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Atan Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## `2^-1010 ≤ |x| < 2^-32` -/

theorem asinpiTinyQ_ok : asinpiTinyQ.Ok := ⟨by decide, by decide, by decide⟩

private theorem vch : Fin64 (d64 asinpiTinyQ.ch) ∧ val (d64 asinpiTinyQ.ch) = 5734161139222659 / 2 ^ 54 := by
  have := of_decodes (w := asinpiTinyQ.ch) (q := 5734161139222659 / 2 ^ 54) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem vlo : Fin64 (d64 asinpiTinyQ.lo) ∧ val (d64 asinpiTinyQ.lo) = -3201843939293227 / 2 ^ 107 := by
  have := of_decodes (w := asinpiTinyQ.lo) (q := -3201843939293227 / 2 ^ 107) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem vhi : Fin64 (d64 asinpiTinyQ.hi) ∧ val (d64 asinpiTinyQ.hi) = -3184251753248811 / 2 ^ 107 := by
  have := of_decodes (w := asinpiTinyQ.hi) (q := -3184251753248811 / 2 ^ 107) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem ip_lo : (5734161139222659 : ℝ) / 2 ^ 54 + -3201843939293227 / 2 ^ 107 + 63 / 2 ^ 70 ≤ 1 / Real.pi := by
  have h := (abs_le.1 ip_close2).2
  norm_num at h ⊢; linarith only [h]

private theorem ip_hi : 1 / Real.pi + 63 / 2 ^ 70 ≤ (5734161139222659 : ℝ) / 2 ^ 54 + -3184251753248811 / 2 ^ 107 := by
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

/-- One argument of the two roundings: the product by `W` is off by less than `2^-65·|X|`, in the subnormal
range too. -/
private theorem arg_near {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 1010 ≤ |val x|) (h1 : |val x| < 1 / 2 ^ 32)
    {w : ℕ} {W : ℝ} (hw : Fin64 (d64 w) ∧ val (d64 w) = W) (aW : |W| ≤ 1 / 2 ^ 50) :
    Fin64 (ExecFloat.Binary.fma (d64 asinpiTinyQ.ch) x (x * d64 w)) ∧
      |val (d64 asinpiTinyQ.ch) * val x + val (x * d64 w) - val x * (5734161139222659 / 2 ^ 54 + W)| ≤
        |val x| * (33 / 2 ^ 70) := by
  set X := val x with hX
  have aX := abs_nonneg X
  have hη : η ≤ |X| * (1 / 2 ^ 65) := by
    have : η ≤ 1 / 2 ^ 1010 * (1 / 2 ^ 65) := by
      rw [show (1 : ℝ) / 2 ^ 1010 * (1 / 2 ^ 65) = 2 ^ (-1075 : ℤ) by
        rw [zpow_neg, show (1075 : ℤ) = ((1010 + 65 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_add, one_div,
          one_div, mul_inv]]
    exact this.trans (mul_le_mul_of_nonneg_right h0 (by norm_num))
  obtain ⟨fm, em, -⟩ := rn_mul hx hw.1 (le_refl |X|)
    (show |val (d64 w)| ≤ 1 / 2 ^ 50 by rw [hw.2]; exact aW) (by
      have := mul_le_mul_of_nonneg_right h1.le (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 50)
      norm_num at this ⊢; linarith only [this])
  rw [hw.2, ← hX] at em
  have aXW : |X * W| ≤ |X| * (1 / 2 ^ 50) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left aW aX
  have hd : |val (x * d64 w) - X * W| ≤ |X| * (33 / 2 ^ 70) := by
    rw [u_eq] at em
    norm_num at em aXW hη ⊢; linarith only [em, aXW, hη, aX]
  have aw : |val (x * d64 w)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (x * d64 w)) (X * W)
    norm_num at this hd aXW h1 ⊢; linarith only [this, hd, aXW, h1]
  constructor
  · refine fma_fin vch.1 hx fm (le_trans ?_ two64_le)
    rw [vch.2, ← hX]
    have := mul_le_mul (show |(5734161139222659 : ℝ) / 2 ^ 54| ≤ 1 by norm_num [abs_of_pos]) h1.le aX (by norm_num)
    rw [← abs_mul] at this
    refine (abs_add_le _ _).trans ?_
    norm_num at this aw ⊢; linarith only [this, aw]
  · rw [vch.2]
    have e : 5734161139222659 / 2 ^ 54 * X + val (x * d64 w) - X * (5734161139222659 / 2 ^ 54 + W) =
      val (x * d64 w) - X * W := by ring
    rw [e]; exact hd

private theorem wL : wordAbs asinpiTinyQ.L = 1 / 2 ^ 1010 := by unfold wordAbs asinpiTinyQ; norm_num
private theorem wS : wordAbs asinpiTinyQ.S = 1 / 2 ^ 32 := by unfold wordAbs asinpiTinyQ; norm_num

/-- **What the block returns** on `2^-1010 ≤ |x| < 2^-32`. -/
theorem asinpiTiny_lin {x : Binary64} (h : LinTakes asinpiTinyQ x) :
    Fin64 x ∧ val x ≠ 0 ∧ |val x| < 1 ∧ Fin64 (linY asinpiTinyQ x) ∧
      val (linY asinpiTinyQ x) = Model.roundAt fmt (asinpiR (val x)) := by
  obtain ⟨hx, c⟩ := linTakes_spec asinpiTinyQ_ok (by decide) h
  obtain ⟨t, h0, h1⟩ | ⟨f, -⟩ := c
  swap
  · exact absurd f (not_linFar rfl x)
  rw [wL] at h0
  rw [wS] at h1
  refine ⟨hx, fun e => ?_, h1.trans (by norm_num), ?_⟩
  · rw [e, abs_zero] at h0
    exact absurd h0 (not_le.2 (by positivity))
  have he := h.2
  have eu : linU asinpiTinyQ x = x := by rw [linU, ite_eq_left t]
  have eh : linH asinpiTinyQ x = d64 asinpiTinyQ.ch := by rw [linH, ite_eq_right (not_linFar rfl x)]
  unfold linY linZ at he
  unfold linY
  rw [eu, eh] at he ⊢
  obtain ⟨fy, ey⟩ := arg_near hx h0 h1 vlo (by rw [abs_of_neg (by norm_num)]; norm_num)
  obtain ⟨fz, ez⟩ := arg_near hx h0 h1 vhi (by rw [abs_of_neg (by norm_num)]; norm_num)
  have hv := tiny_near h1
  refine ⟨fy, fma_squeeze fy fz he ?_⟩
  clear h0 h1 h he t fy fz eu eh hx
  have hL := ip_lo
  have hU := ip_hi
  generalize val (d64 asinpiTinyQ.ch) * val x + val (x * d64 asinpiTinyQ.lo) = p at *
  generalize val (d64 asinpiTinyQ.ch) * val x + val (x * d64 asinpiTinyQ.hi) = q at *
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
    refine .inl ⟨?_, ?_⟩
    · norm_num at by1 bv t1 ⊢; linarith only [by1.2, bv.1, t1, s]
    · norm_num at bz1 bv t2 ⊢; linarith only [bz1.1, bv.2, t2, s]
  · rw [abs_of_nonpos s] at by1 bz1 bv
    have t1 := mul_le_mul_of_nonpos_left hL s
    have t2 := mul_le_mul_of_nonpos_left hU s
    refine .inr ⟨?_, ?_⟩
    · norm_num at bz1 bv t2 ⊢; linarith only [bz1.2, bv.1, t2, s]
    · norm_num at by1 bv t1 ⊢; linarith only [by1.1, bv.2, t1, s]

/-! ## `|x| < 2^-1021` -/

/-- `2^600·|x|`. -/
def subX (x : Binary64) : Binary64 := d64 (absW x).toNat * d64 0x6570000000000000

/-- `2^-422 + c·2^600·|x|` rounded, for the word `c`. -/
def subY (c : ℕ) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (d64 c) (subX x) (d64 0x2590000000000000)

/-- The result of the block. -/
def subR (x : Binary64) : Binary64 :=
  a64Sgn (d64 (bits64 (subY 0x3fd45f306dc9c882 x) - 0x2590000000000000#64).toNat) x

/-- One rounding of `2^52 + t` in units of `2^-474` is a rounding of `t` to an integer. -/
private theorem rn_int {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 ^ 52 - 1) :
    ∃ n : ℕ, n < 2 ^ 52 ∧ |(n : ℝ) - t| ≤ 1 / 2 ∧
      Model.roundAt fmt ((2 ^ 52 + t) * 2 ^ (-474 : ℤ)) = ((2 ^ 52 + n : ℕ) : ℝ) * 2 ^ (-474 : ℤ) := by
  have g0 : (0 : ℝ) < 2 ^ (-474 : ℤ) := by positivity
  obtain ⟨n, hn⟩ := Mathri.Exp2.roundAt_mul_of_step (y := (2 ^ 52 + t) * 2 ^ (-474 : ℤ)) (e := -474) (by norm_num)
    (.inr (by
      rw [zpow_add₀ (by norm_num), mul_comm]
      exact mul_le_mul_of_nonneg_right (by norm_num; exact h0) g0.le))
  have hr := abs_sub_round t
  have r0 : 0 ≤ round t := by rw [round_eq]; exact Int.floor_nonneg.2 (by linarith only [h0])
  have r1 : (round t : ℝ) ≤ 2 ^ 52 - 1 / 2 := by linarith only [(abs_le.1 hr).1, h1]
  have r2 : round t < 2 ^ 52 := by
    have : (round t : ℝ) < 2 ^ 52 := by linarith only [r1]
    exact_mod_cast this
  have hg : OnGrid (((2 ^ 52 + round t : ℤ) : ℝ) * 2 ^ (-474 : ℤ)) :=
    onGrid_of_int _ _ (by rw [abs_of_nonneg (by omega)]; omega) (by norm_num)
  have hm := round_nearest hg ((2 ^ 52 + t) * 2 ^ (-474 : ℤ))
  rw [hn, ← sub_mul, ← sub_mul, abs_mul, abs_mul] at hm
  have hm' := le_of_mul_le_mul_right hm (abs_pos.2 g0.ne')
  have hd : |(n : ℝ) - (2 ^ 52 + t)| ≤ 1 / 2 := by
    refine hm'.trans ?_
    rw [show ((2 ^ 52 + round t : ℤ) : ℝ) - (2 ^ 52 + t) = -(t - round t) by push_cast; ring, abs_neg]
    exact hr
  have b := abs_le.1 hd
  have n0 : (2 ^ 52 : ℤ) ≤ n := by
    have : ((2 ^ 52 - 1 : ℤ) : ℝ) < n := by push_cast; linarith only [b.1, h0]
    have := Int.cast_lt.1 this; omega
  have n1 : n < 2 ^ 53 := by
    have : (n : ℝ) < ((2 ^ 53 : ℤ) : ℝ) := by push_cast; linarith only [b.2, h1]
    exact Int.cast_lt.1 this
  refine ⟨(n - 2 ^ 52).toNat, by omega, ?_, ?_⟩
  · have e : (((n - 2 ^ 52).toNat : ℕ) : ℝ) = n - 2 ^ 52 := by
      have : (((n - 2 ^ 52).toNat : ℕ) : ℤ) = n - 2 ^ 52 := Int.toNat_of_nonneg (by omega)
      have := congrArg (Int.cast (R := ℝ)) this
      push_cast at this; norm_num at this ⊢; exact this
    rw [e, show (n : ℝ) - 2 ^ 52 - t = n - (2 ^ 52 + t) by ring]; exact hd
  · rw [hn]; congr 1
    have : ((2 ^ 52 + (n - 2 ^ 52).toNat : ℕ) : ℤ) = n := by push_cast; omega
    exact_mod_cast (congrArg (Int.cast (R := ℝ)) this).symm

/-- `y` is `2^-422` plus `n` of its last places, `n` an integer nearest to `c·w`, `w` the word of `|x|`. -/
private theorem subY_spec {x : Binary64} (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53) {c : ℕ} {C : ℝ}
    (hc : Fin64 (d64 c) ∧ val (d64 c) = C) (c0 : 0 ≤ C) (c1 : C ≤ 2 / 5) :
    ∃ n : ℕ, n < 2 ^ 52 ∧ |(n : ℝ) - C * (ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ)| ≤ 1 / 2 ∧
      bits64 (subY c x) - 0x2590000000000000#64 = BitVec.ofNat 64 n := by
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hwd
  have ew : (absW x).toNat = w := sp64_absW x
  obtain ⟨fa, va⟩ := val_ofNatBits_grid false 0 w hw.le (by norm_num) (.inl rfl)
  rw [show (if false = true then 2 ^ 63 else 0) + 0 * 2 ^ 52 + w = w by simp] at fa va
  have va' : val (d64 w) = (w : ℝ) * 2 ^ (-1074 : ℤ) := by rw [va]; simp
  have hk : Fin64 (d64 0x6570000000000000) ∧ val (d64 0x6570000000000000) = 2 ^ (600 : ℤ) := by
    have := of_decodes (w := 0x6570000000000000) (q := 2 ^ 600) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; push_cast; norm_cast⟩
  have hB : Fin64 (d64 0x2590000000000000) ∧ val (d64 0x2590000000000000) = 2 ^ 52 * 2 ^ (-474 : ℤ) := by
    obtain ⟨f, v⟩ := val_ofNatBits_grid false 600 (2 ^ 52) (by norm_num) (by norm_num) (.inr le_rfl)
    rw [show (if false = true then 2 ^ 63 else 0) + 600 * 2 ^ 52 + 2 ^ 52 = 0x2590000000000000 by norm_num] at f v
    exact ⟨f, by rw [v]; norm_num⟩
  have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have w1 : (w : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hw.le
  have g1 : (2 : ℝ) ^ (-474 : ℤ) ≤ 1 / 2 ^ 60 := by
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g0 : (0 : ℝ) < 2 ^ (-474 : ℤ) := by positivity
  have hp : val (d64 w) * val (d64 0x6570000000000000) = (w : ℝ) * 2 ^ (-474 : ℤ) := by
    rw [va', hk.2, mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num
  have hpl : |(w : ℝ) * 2 ^ (-474 : ℤ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    refine (mul_le_mul w1 g1 g0.le (by positivity)).trans (by norm_num)
  obtain ⟨fX, vX⟩ := mul_ok fa hk.1 (by rw [hp]; exact hpl.trans (by norm_num))
  rw [hp, roundAt_of_onGrid (by exact_mod_cast onGrid_of_int (w : ℤ) (-474) (by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hw) (by norm_num))] at vX
  have hX : subX x = d64 w * d64 0x6570000000000000 := by unfold subX; rw [ew]
  have ht : C * w ≤ 2 ^ 52 - 1 := by
    have := mul_le_mul c1 w1 w0 (by norm_num)
    linarith only [this, show (2 / 5 : ℝ) * 2 ^ 53 ≤ 2 ^ 52 - 1 by norm_num]
  obtain ⟨n, n1, n2, n3⟩ := rn_int (mul_nonneg c0 w0) ht
  have es : val (d64 c) * val (subX x) + val (d64 0x2590000000000000) = (2 ^ 52 + C * w) * 2 ^ (-474 : ℤ) := by
    rw [hc.2, hX, vX, hB.2]; ring
  have fy : Fin64 (subY c x) := fma_fin hc.1 (hX ▸ fX) hB.1 (le_trans (by
    rw [es, abs_of_nonneg (by have := mul_nonneg c0 w0; positivity)]
    refine (mul_le_mul (show 2 ^ 52 + C * w ≤ 2 ^ 53 by linarith only [ht]) g1 g0.le (by norm_num)).trans
      (?_ : _ ≤ (2 : ℝ) ^ 64)
    norm_num) two64_le)
  have vy : val (subY c x) = ((2 ^ 52 + n : ℕ) : ℝ) * 2 ^ (-474 : ℤ) := by
    rw [← n3, ← es]; exact fma_val fy
  obtain ⟨-, vg⟩ := val_ofNatBits_grid false 600 (2 ^ 52 + n) (by omega) (by norm_num) (.inr (by omega))
  rw [show (if false = true then 2 ^ 63 else 0) + 600 * 2 ^ 52 + (2 ^ 52 + n) = 0x2590000000000000 + n by
    simp only [Bool.false_eq_true, ite_false]; omega] at vg
  have e : subY c x = d64 (0x2590000000000000 + n) := by
    refine Mathri.Pow.F64.Sel.eq_of_val (by rw [vy, vg]; norm_num) ?_
    rw [vg]; simp only [Bool.false_eq_true, ite_false, one_mul]
    exact (mul_pos (by exact_mod_cast (show 0 < 2 ^ 52 + n by omega)) (by positivity)).ne'
  refine ⟨n, n1, n2, ?_⟩
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, sp64_bits, toNatBits_ofNatBits_lt _ (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem v82 : Fin64 (d64 0x3fd45f306dc9c882) ∧
    val (d64 0x3fd45f306dc9c882) = 5734161139222658 / 2 ^ 54 := by
  have := of_decodes (w := 0x3fd45f306dc9c882) (q := 5734161139222658 / 2 ^ 54) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `asinpi` of a tiny positive number is strictly between its products with the two constants. -/
private theorem sub_between {X : ℝ} (h0 : 0 < X) (h1 : X < 1 / 2 ^ 32) :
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

/-- **What the block returns** on `|x| < 2^-1021`: `asinpi x` correctly rounded, and `±0` for `±0`. -/
theorem asinpiTiny_sub {x : Binary64} (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53)
    (he : subY 0x3fd45f306dc9c882 x = subY 0x3fd45f306dc9c883 x) :
    (Fin64 (subR x) ∧ val (subR x) = Model.roundAt fmt (asinpiR (val x))) ∧ (val x = 0 → subR x = x) := by
  obtain ⟨n, n1, n2, n3⟩ := subY_spec hw v82 (by norm_num) (by norm_num)
  obtain ⟨m, m1, m2, m3⟩ := subY_spec hw vch (by norm_num) (by norm_num)
  change bits64 (subY 0x3fd45f306dc9c883 x) - _ = _ at m3
  have hnm : n = m := by
    rw [← he, n3] at m3
    have := congrArg BitVec.toNat m3
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
  subst hnm
  have hR : subR x = a64Sgn (d64 n) x := by
    unfold subR; rw [n3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hxw := toNatBits_lt64 x
  have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  obtain ⟨fn, vn⟩ := val_sub_word n1
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hwd
  -- `x = ±w·2^-1074`
  obtain ⟨fa, va⟩ := val_ofNatBits_grid false 0 w hw.le (by norm_num) (.inl rfl)
  rw [show (if false = true then 2 ^ 63 else 0) + 0 * 2 ^ 52 + w = w by simp] at fa va
  have va' : val (d64 w) = (w : ℝ) * 2 ^ (-1074 : ℤ) := by rw [va]; simp
  have hsx : a64Sgn (d64 w) x = x := by
    unfold a64Sgn
    rw [← ExecFloat.Binary.ofNatBits_toNatBits x]
    congr 1
    rw [ExecFloat.Binary.ofNatBits_toNatBits x]
    have : bits64 (d64 w) = absW x := by
      apply BitVec.eq_of_toNat_eq
      rw [sp64_bits, sp64_absW, toNatBits_ofNatBits_lt _ (by omega)]
    rw [this, ← sp64_bits x]
    congr 1
    unfold absW wSgn64
    ext i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_and]
    have : (0x7fffffffffffffff#64)[i] = !(0x8000000000000000#64)[i] := by
      revert i; decide
    rw [this]; cases (bits64 x)[i] <;> cases (0x8000000000000000#64)[i] <;> rfl
  have g0 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  rcases Nat.eq_zero_or_pos w with z | z
  · -- `±0`
    have n0 : n = 0 := by
      rw [z, Nat.cast_zero, mul_zero, sub_zero, Nat.abs_cast] at n2
      have : (n : ℝ) < 1 := by linarith only [n2]
      have : n < 1 := by exact_mod_cast this
      omega
    have e : subR x = x := by rw [hR, n0, ← z]; exact hsx
    have vx : val x = 0 := by
      by_contra h
      have h2 : val (d64 w) = 0 := by rw [va', z]; simp
      rw [← hsx, sp64_sgn] at h
      split_ifs at h
      · exact h h2
      · exact h (by rw [val_neg fa, h2, neg_zero])
    refine ⟨?_, fun _ => e⟩
    rw [e, vx, show asinpiR 0 = 0 by unfold asinpiR; simp, roundAt_of_onGrid onGrid_zero]
    exact ⟨hx, rfl⟩
  have w0 : (0 : ℝ) < w := by exact_mod_cast z
  have X0 : 0 < (w : ℝ) * 2 ^ (-1074 : ℤ) := mul_pos w0 g0
  have X1 : (w : ℝ) * 2 ^ (-1074 : ℤ) < 1 / 2 ^ 32 := by
    have h1 : (w : ℝ) < 2 ^ 53 := by exact_mod_cast hw
    have h2 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 2 ^ 90 := by
      rw [show (1 : ℝ) / 2 ^ 90 = 2 ^ (-90 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine (mul_lt_mul h1 h2 g0 (by positivity)).trans_le (by norm_num)
  -- the rounding of `v = asinpi |x|`
  have key : Model.roundAt fmt (asinpiR ((w : ℝ) * 2 ^ (-1074 : ℤ))) = (n : ℝ) * 2 ^ (-1074 : ℤ) := by
    obtain ⟨b1, b2⟩ := sub_between X0 X1
    set v := asinpiR ((w : ℝ) * 2 ^ (-1074 : ℤ)) with hv
    obtain ⟨k, hk⟩ := Mathri.Exp2.roundAt_mul_of_step (y := v) (e := -1074) le_rfl (.inl rfl)
    have hg : OnGrid (((n : ℤ) : ℝ) * 2 ^ (-1074 : ℤ)) :=
      onGrid_of_int _ _ (by rw [abs_of_nonneg (by positivity)]; omega) le_rfl
    have hr := round_nearest hg v
    have hT : v = v / 2 ^ (-1074 : ℤ) * 2 ^ (-1074 : ℤ) := (div_mul_cancel₀ _ g0.ne').symm
    rw [hk]
    rw [hk] at hr
    set T := v / 2 ^ (-1074 : ℤ) with hTd
    rw [hT, ← sub_mul, ← sub_mul, abs_mul, abs_mul] at hr
    have hr' := le_of_mul_le_mul_right hr (abs_pos.2 g0.ne')
    rw [hT, ← mul_assoc] at b1 b2
    have b1' := lt_of_mul_lt_mul_right b1 g0.le
    have b2' := lt_of_mul_lt_mul_right b2 g0.le
    have n2' := abs_le.1 n2
    have m2' := abs_le.1 m2
    have hN : |((n : ℤ) : ℝ) - T| < 1 / 2 := by
      rw [Int.cast_natCast, abs_lt]
      exact ⟨by linarith only [m2'.1, b2'], by linarith only [n2'.2, b1']⟩
    have hK := abs_lt.1 (hr'.trans_lt hN)
    have hN' := abs_lt.1 hN
    have kn : k = n := by
      have h1 : ((k - n : ℤ) : ℝ) < 1 := by rw [Int.cast_sub]; linarith only [hK.2, hN'.1]
      have h2 : ((-1 : ℤ) : ℝ) < ((k - n : ℤ) : ℝ) := by
        rw [Int.cast_sub, Int.cast_neg, Int.cast_one]; linarith only [hK.1, hN'.2]
      have h1' : k - n < 1 := by exact_mod_cast h1
      have h2' := Int.cast_lt.1 h2
      omega
    rw [kn, Int.cast_natCast]
  have hodd : ∀ t, asinpiR (-t) = -asinpiR t := fun t => by unfold asinpiR; rw [Real.arcsin_neg]; ring
  have vx : val x = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then (w : ℝ) * 2 ^ (-1074 : ℤ) else
      -((w : ℝ) * 2 ^ (-1074 : ℤ)) := by
    conv_lhs => rw [← hsx, sp64_sgn]
    split_ifs
    · exact va'
    · rw [val_neg fa, va']
  refine ⟨?_, fun h => ?_⟩
  · rw [hR, sp64_sgn, vx]
    split_ifs
    · exact ⟨fn, by rw [vn, key]⟩
    · refine ⟨neg_fin fn, ?_⟩
      rw [val_neg fn, hodd, Model.roundAt_neg_nearest, key, vn]
  · rw [vx] at h
    split_ifs at h
    · exact absurd h X0.ne'
    · exact absurd (neg_eq_zero.1 h) X0.ne'

end Mathri.Atanpi
