/-
**The tiny accurate path of the binary64 `exp2m1_in`** (axiom `Mathri.TMD.exp2m1_in_tmd`): on a finite
`x` with `0 < |x| < 2^-53`, the ends `endsSF(c, bits x)` around the word `c` of
`exp2m1_accurate_tiny_in` enclose `2^x - 1` strictly (`tinyZ_encl`).

`cr`'s values (`accT0_val`, `accT1_val`, `accT2_val`) lie within `2^-118·|2^x - 1|` of `|2^x - 1|`:

* `2^-128 ≤ |x| < 2^-53` and `2^-1021 ≤ |x| < 2^-128`: `atan`'s truncating output, scaled, truncates
  `2^x - 1` strictly (`tOutZ_trunc`);
* `|x| < 2^-1021`: `⌊|x|·⌊log 2·2^128⌋/2^128⌋·2^-1074` with the sign truncates it on the grid of
  `2^-1074` (`truncOK_sub`), except at `x = ±2^-1074`, where `0 < |2^x - 1| < 2^-1074` and the word is
  `±0`: the ends are `[+0, 2^-1074]` and `[-2^-1074, -0]`.

A strict truncation `c` has the sign of `x`, so the ends from the sign word of `x` are those from the
word of `c` (`endsSF_congr`).
-/
module

public import Mathri.Exp2m1.F64.IN.LinIR
public import Mathri.Exp2m1.F64.IN.TMD
public import Mathri.F64.EndsS
public import Mathri.F64.Directed
public import Mathri.Expm1.F64.Fn
import Mathri.Exp2m1.F64.IN.Out
import Mathri.Exp2m1.F64.IN.AccPath
import Mathri.Exp2m1.F64.CR.AccTiny
import Mathri.F64.EndsZ
import Mathri.F64.SignBit
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 Mathri.Expm1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Atan (arcS arcE arcM arcOutZ)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `2^x - 1` is no zero off `x = 0`. -/
theorem e2_ne_zero {X : ℝ} (h : X ≠ 0) : (2 : ℝ) ^ X - 1 ≠ 0 := by
  intro e
  have e' : Real.exp (Real.log 2 * X) = 1 := by
    rw [← Real.rpow_def_of_pos (by norm_num)]; linarith only [e]
  rw [Real.exp_eq_one_iff] at e'
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rcases mul_eq_zero.1 e' with h1 | h1
  · linarith only [h1, this]
  · exact h h1

/-- A nonzero `x` below `1` in magnitude is no integer. -/
theorem not_int_small {X : ℝ} (h0 : X ≠ 0) (h1 : |X| < 1) : ∀ n : ℤ, X ≠ n := by
  intro n hn
  rw [hn] at h0 h1
  have : n ≠ 0 := by exact_mod_cast h0
  have : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs this
  linarith only [this, h1]

/-- The axiom's far side for `|x| ≤ 1`, `x ≠ 0`. -/
theorem e2_far_small {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) (h1 : |val x| < 1) :
    ∀ y : Binary64, Fin64 y →
      |(2 : ℝ) ^ val x - 1| / 2 ^ 118 < |val y - ((2 : ℝ) ^ val x - 1)| :=
  e2_far hx (by linarith only [neg_abs_le (val x), h1]) (by linarith only [le_abs_self (val x), h1])
    (not_int_small h0 h1)

private theorem mask_ne {a : Binary64} (h : ExecFloat.Binary.toNatBits a % 2 ^ 63 ≠ 0) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) &&& 0x7fffffffffffffff#64 ≠ 0 := by
  intro e
  have := and_mask (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a))
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 a)] at this
  exact h (by rw [← this]; rfl)

/-- **The ends from the sign word of `x`** around a strict truncation `c` of a `y` of the sign of
`x`. -/
theorem enclX_trunc_x {c x : Binary64} {y : ℝ} (t : TruncOK c y) (hx : Fin64 x)
    (hx0 : val x ≠ 0) (hs : 0 < val x ↔ 0 < y) :
    EnclX (endsSF c (wordOf x)).1 (endsSF c (wordOf x)).2 y := by
  have fc := t.1
  have hc0 : val c ≠ 0 := fun h0 => by have := t.2.1; rw [h0, zero_mul] at this; exact lt_irrefl 0 this
  obtain ⟨xs1, xs2, -, xz⟩ := val_word_sign x hx
  obtain ⟨cs1, cs2, -, cz⟩ := val_word_sign c fc
  have hxm : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun h => hx0 (xz h)
  have hcm : ExecFloat.Binary.toNatBits c % 2 ^ 63 ≠ 0 := fun h => hc0 (cz h)
  have hcy : 0 < val c ↔ 0 < y := by
    have := t.2.1
    constructor
    · intro h; by_contra h'; rw [not_lt] at h'; nlinarith only [this, h, h']
    · intro h; by_contra h'; rw [not_lt] at h'; nlinarith only [this, h, h']
  have hwx := toNatBits_lt64 x
  have hwc := toNatBits_lt64 c
  have hsw : ExecFloat.Binary.toNatBits x < 2 ^ 63 ↔ ExecFloat.Binary.toNatBits c < 2 ^ 63 := by
    constructor
    · intro h
      have hp : 0 < val c := hcy.2 (hs.1 (lt_of_le_of_ne (xs1 h) (Ne.symm hx0)))
      by_contra h'; exact absurd (cs2 (by omega)) (not_le.2 hp)
    · intro h
      have hp : 0 < val x := hs.2 (hcy.1 (lt_of_le_of_ne (cs1 h) (Ne.symm hc0)))
      by_contra h'; exact absurd (xs2 (by omega)) (not_le.2 hp)
  rw [endsSF_congr c (mask_ne hxm) (mask_ne hcm) (by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hwx, Nat.mod_eq_of_lt hwc, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have := hsw.1 h; omega
    · have := mt hsw.2 h; omega)]
  exact enclX_trunc t

/-! ## `2^-1021 ≤ |x| < 2^-53` -/

theorem tV0_lt3 (w : ℕ) : tV0 w < 3 * 2 ^ 189 := by
  unfold tV0
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have := Mathri.Atan.arcM_lt w
  have h := wL192T_le
  calc arcM w * wL192T < 2 ^ 53 * (2 ^ 192 * 7 / 10 + 1) := by
        refine Nat.mul_lt_mul_of_lt_of_le this ?_ (by positivity); omega
    _ ≤ _ := by norm_num

/-- **`2^-1021 ≤ |x| < 2^-128`**: the word truncates `2^x - 1` strictly. -/
theorem accT1Z_trunc {x : Binary64} (hx : Fin64 x)
    (ha0 : 2 ^ 53 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (ha1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x37f0000000000000) :
    TruncOK (accTZF (wordOf x)) ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨hE2, hE3, hV1, hs, hX1, hv⟩ := accT1_val hx ha0 ha1
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  have hx0 : val x ≠ 0 := (val_word_sign x hx).2.2.1 (by omega)
  have hX1' : |val x| < 1 := by
    have := (word_cmp hx (c := 0x37f0000000000000) (by norm_num)).1 ha1
    have e : wordAbs 0x37f0000000000000 = 1 / 2 ^ 128 := by unfold wordAbs; norm_num
    rw [e] at this; linarith only [this]
  have hfar := e2_far_small hx hx0 hX1'
  obtain ⟨hk, t⟩ := tOutZ_trunc hV1 (tV0_lt W) hE2 (by omega) hs (e2_ne_zero hx0) hfar hv
  rw [show wordOf x = ow W from rfl, accTZF_eval1 ⟨hW, le_trans (by norm_num) hV1,
    lt_trans (tV0_lt W) (by norm_num), hk⟩ ha0 ha1]
  exact t

/-- **`2^-128 ≤ |x| < 2^-53`**: the word truncates `2^x - 1` strictly. -/
theorem accT2Z_trunc {x : Binary64} (hx : Fin64 x)
    (ha0 : 0x37f0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (ha1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52) :
    TruncOK (accTZF (wordOf x)) ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨hE1, hE2, hV1, hV2, hs, hX1, hvw⟩ := accT2_val hx ha0 ha1
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  have hx0 : val x ≠ 0 := (val_word_sign x hx).2.2.1 (by omega)
  have hX1' : |val x| < 1 := by
    have := (word_cmp hx (c := 970 * 2 ^ 52) (by norm_num)).1 ha1
    have e : wordAbs (970 * 2 ^ 52) = 1 / 2 ^ 53 := by unfold wordAbs; norm_num
    rw [e] at this; linarith only [this]
  have hfar := e2_far_small hx hx0 hX1'
  have hV2' : tV2 W < 2 ^ 191 := by
    have h0 := tV0_lt3 W
    have h1 := tT1_lt (w := W) (by omega)
    have h2 := tT2_lt (w := W) (by omega)
    unfold tV2; split_ifs <;> omega
  obtain ⟨hk, t⟩ := tOutZ_trunc hV1 hV2' (by omega) (by omega) hs (e2_ne_zero hx0) hfar hvw
  rw [show wordOf x = ow W from rfl, accTZF_eval2 ⟨⟨hW, le_trans (by norm_num) hV1, hV2, hk⟩,
    Nat.lt_succ_of_le hE2⟩ ha0]
  exact t

/-! ## `0 < |x| < 2^-1021` -/

set_option maxHeartbeats 800000 in
/-- **`0 < |x| < 2^-1021`**: the ends enclose `2^x - 1` strictly. -/
theorem accT0Z_encl {x : Binary64} (hx : Fin64 x) (ha0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0)
    (ha1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53) :
    EnclX (endsSF (accTZF (wordOf x)) (wordOf x)).1 (endsSF (accTZF (wordOf x)) (wordOf x)).2
      ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨hs0, hz, hsg, hX1, hsy, hpos, hneg⟩ := accT0_val hx ha0 ha1
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  set A := W % 2 ^ 63 with hAd
  set y := (2 : ℝ) ^ val x - 1 with hyd
  set N := A * wL128 with hNd
  set Q := N / 2 ^ 128 with hQd
  have hx0 : val x ≠ 0 := (val_word_sign x hx).2.2.1 ha0
  have hfar := e2_far_small hx hx0 (by
    have := hX1; rcases this.lt_or_eq with h | h
    · exact h
    · exfalso
      have := (small_word x (by omega)).2
      rw [← hWd, ← hAd] at this
      have hA : (A : ℝ) * 2 ^ (-1074 : ℤ) < 1 := by
        have : (A : ℝ) < 2 ^ 53 := by exact_mod_cast ha1
        calc (A : ℝ) * 2 ^ (-1074 : ℤ) < 2 ^ 53 * 2 ^ (-1074 : ℤ) :=
              mul_lt_mul_of_pos_right this (two_zpow_pos _)
          _ < 1 := by norm_num
      rw [this, abs_mul] at h
      have : |(if W < 2 ^ 63 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
      rw [this, one_mul, abs_of_nonneg (by positivity)] at h
      linarith only [h, hA])
  rw [← hyd] at hfar
  -- the word
  have htw : tw0Z W = (if arcS W then 2 ^ 63 else 0) + Q := by
    unfold tw0Z
    rw [show W % 2 ^ 53 = A by omega, Nat.div_div_eq_div_mul, show (2 : ℕ) ^ 127 * 2 = 2 ^ 128 by norm_num]
  have hev : accTZF (wordOf x) = ExecFloat.Binary.ofNatBits (tw0Z W) := by
    rw [show wordOf x = ow W from rfl]; exact accTZF_eval0 hW (by omega)
  rw [hev, htw]
  have hL := wL128_real
  have hLl := Real.log_two_lt_d9
  have hLg := Real.log_two_gt_d9
  -- `z = N·2^-1202`, between `Q` and `Q + 1` on the grid
  have hg := two_zpow_pos (-1074 : ℤ)
  have ez : (N : ℝ) * 2 ^ ((-1074 : ℤ) - 128) = (N : ℝ) / 2 ^ 128 * 2 ^ (-1074 : ℤ) := by
    rw [zpow_sub₀ (by norm_num)]; norm_num; ring
  have hQ1 : (Q : ℝ) * 2 ^ 128 ≤ N := by exact_mod_cast Nat.div_mul_le_self N (2 ^ 128)
  have hQ2 : (N : ℝ) < ((Q : ℝ) + 1) * 2 ^ 128 := by
    have := Nat.lt_div_mul_add (a := N) (show 0 < 2 ^ 128 by positivity)
    rw [← hQd] at this
    have : (N : ℝ) < ((Q * 2 ^ 128 + 2 ^ 128 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith only [this]
  have hz1 : (Q : ℝ) * 2 ^ (-1074 : ℤ) ≤ (N : ℝ) * 2 ^ ((-1074 : ℤ) - 128) := by
    rw [ez]; exact mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ (by positivity)]; exact hQ1) hg.le
  have hz2 : (N : ℝ) * 2 ^ ((-1074 : ℤ) - 128) < ((Q : ℝ) + 1) * 2 ^ (-1074 : ℤ) := by
    rw [ez]; exact mul_lt_mul_of_pos_right (by rw [div_lt_iff₀ (by positivity)]; exact hQ2) hg
  have hsgn : 0 < val x ↔ 0 < y := by
    constructor
    · intro h; have := hsy; by_cases hn : val x < 0
      · exact absurd hn (not_lt.2 h.le)
      · rw [ite_eq_right hn, one_mul] at this; rw [this]; exact hs0
    · intro h; by_contra hn; rw [not_lt] at hn
      have hn' : val x < 0 := lt_of_le_of_ne hn hx0
      have := hsy; rw [ite_eq_left hn', neg_one_mul] at this
      linarith only [this, hs0, h]
  have hWs : W < 2 ^ 63 ↔ 0 < val x := by
    constructor
    · exact hpos
    · intro h; by_contra h'; exact absurd (hneg h') (not_lt.2 h.le)
  by_cases hQ0 : Q = 0
  · -- `A = 1`: `x = ±2^-1074`
    have hA1 : A = 1 := by
      by_contra hA
      have h2 : 2 ≤ A := by omega
      have hw2 : (2 : ℝ) ^ 127 ≤ wL128 := by nlinarith only [hL.2, hLg]
      have : (2 : ℝ) ^ 128 ≤ N := by
        rw [hNd]; push_cast
        have : (2 : ℝ) ≤ A := by exact_mod_cast h2
        nlinarith only [this, hw2]
      rw [hQ0] at hQ2; push_cast at hQ2; linarith only [hQ2, this]
    have hyl : |y| < 2 ^ (-1074 : ℤ) := by
      have hN : (N : ℝ) * 2 ^ ((-1074 : ℤ) - 128) ≤ 7 / 10 * 2 ^ (-1074 : ℤ) := by
        rw [ez, hNd, hA1]; push_cast
        refine mul_le_mul_of_nonneg_right ?_ hg.le
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hL.1, hLl]
      have := (abs_le.1 hz).1
      have hy0 : 0 ≤ |y| := abs_nonneg _
      generalize (N : ℝ) * 2 ^ ((-1074 : ℤ) - 128) = z at this hN
      generalize (2 : ℝ) ^ (-1074 : ℤ) = g at hN hg ⊢
      generalize |y| = Y at this hy0 ⊢
      linarith only [this, hN, hy0, hg]
    simp only [hQ0, Nat.add_zero]
    by_cases hp : W < 2 ^ 63
    · have hWv : W = 1 := by omega
      have hs : arcS W = false := by unfold arcS; simp; omega
      have hyp : 0 < y := hsgn.1 (hWs.1 hp)
      rw [hs, show wordOf x = 1#64 by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW, ← hWd, hWv]; rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show endsSF (ExecFloat.Binary.ofNatBits 0) 1#64 =
          (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 1) by decide]
      exact enclX_zero_pos hyp (by rw [abs_of_pos hyp] at hyl; exact hyl)
    · have hWv : W = 2 ^ 63 + 1 := by omega
      have hs : arcS W = true := by unfold arcS; simp; omega
      have hyn : y < 0 := by
        by_contra h; rw [not_lt] at h
        have := hsgn.2 (lt_of_le_of_ne h (e2_ne_zero hx0).symm)
        exact hp (hWs.2 this)
      rw [hs, show wordOf x = 0x8000000000000001#64 by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW, ← hWd, hWv]; rfl]
      simp only [↓reduceIte]
      rw [show endsSF (ExecFloat.Binary.ofNatBits (2 ^ 63)) 0x8000000000000001#64 =
          (ExecFloat.Binary.ofNatBits (1 + 2 ^ 63), ExecFloat.Binary.ofNatBits (0 + 2 ^ 63)) by decide]
      exact enclX_zero_neg hyn (by rw [abs_of_neg hyn] at hyl; linarith only [hyl])
  · -- `Q ≥ 1`: the truncation on the grid
    have hQ53 : Q < 2 ^ 53 := by
      rw [hQd, Nat.div_lt_iff_lt_mul (by positivity)]
      calc N = A * wL128 := rfl
        _ < 2 ^ 53 * 2 ^ 128 := Nat.mul_lt_mul_of_lt_of_le ha1 wL128_lt.le (by positivity)
        _ = _ := by norm_num
    set c : Binary64 := ExecFloat.Binary.ofNatBits ((if arcS W then 2 ^ 63 else 0) + Q) with hcd
    have hcw : ExecFloat.Binary.toNatBits c = (if arcS W then 2 ^ 63 else 0) + Q :=
      toNatBits_ofNatBits_lt _ (by split_ifs <;> omega)
    obtain ⟨fc, vc⟩ := small_word c (by rw [hcw]; split_ifs <;> omega)
    rw [hcw] at vc
    have vc' : val c = (if arcS W then -1 else 1) * ((Q : ℝ) * 2 ^ (-1074 : ℤ)) := by
      rw [vc]
      by_cases hs : arcS W = true
      · rw [hs]; simp only [↓reduceIte]
        rw [ite_eq_right (by omega), show (2 ^ 63 + Q) % 2 ^ 63 = Q by omega]
      · rw [Bool.eq_false_iff.2 hs]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
    have hsY : arcS W = true ↔ y < 0 := by
      constructor
      · intro hs
        have hp : ¬ W < 2 ^ 63 := by unfold arcS at hs; simp at hs; omega
        by_contra h; rw [not_lt] at h
        exact hp (hWs.2 (hsgn.2 (lt_of_le_of_ne h (e2_ne_zero hx0).symm)))
      · intro hy
        unfold arcS; simp
        by_contra h; rw [not_le] at h
        have := hsgn.1 (hWs.1 h); linarith only [this, hy]
    have t := truncOK_sub fc vc' (by omega) hQ53 hz1 hz2
      (le_trans hz (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num))) hsY
      (far_abs hfar)
    exact enclX_trunc_x t hx hx0 hsgn

/-! ## The tiny inputs -/

/-- **The tiny path's ends**: `0 < |x| < 2^-53`. -/
theorem tinyZ_encl {x : Binary64} (hx : Fin64 x) (h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52) :
    EnclX (endsSF (accTZF (wordOf x)) (wordOf x)).1 (endsSF (accTZF (wordOf x)) (wordOf x)).2
      ((2 : ℝ) ^ val x - 1) := by
  have hx0 : val x ≠ 0 := (val_word_sign x hx).2.2.1 h0
  have hsgn : 0 < val x ↔ 0 < (2 : ℝ) ^ val x - 1 := by
    constructor
    · intro h; have := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) h; linarith only [this]
    · intro h; by_contra hn; rw [not_lt] at hn
      have := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2) hn
      linarith only [this, h]
  by_cases t0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53
  · exact accT0Z_encl hx h0 t0
  by_cases t1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x37f0000000000000
  · exact enclX_trunc_x (accT1Z_trunc hx (by omega) t1) hx hx0 hsgn
  · exact enclX_trunc_x (accT2Z_trunc hx (by omega) h1) hx hx0 hsgn

end Mathri.Exp2m1
