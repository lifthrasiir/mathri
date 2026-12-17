/-
The small accurate path of the binary64 `log2p1_in` (`|x| < 2^-8`), as a model on naturals: that of
`mathri_log2p1_cr` (`Mathri.Log2p1.lpAccS`) with truncating outputs, and its proof
(`lpAccSZ_spec`): the word is a strict truncation of `log2(1 + x)` (`Mathri.F64.TruncOK`) under the
axiom `Mathri.TMD.log2p1_in_tmd`.

* subnormal `x` (`lpSubZ_spec`): `⌊m·Cs/2^128⌋` with the sign: `m·Cs/2^128·2^-1074` is within
  `2^-124·|y|` below `|y|`, `y = log2(1 + x)` (as in `lpSub_spec`), so its integer part on the
  grid of `2^-1074` is the truncation of `|y|` (`truncOK_grid`);
* normal `x` (`lpNormZ`): `cr`'s value `±N/2^224·2^(E - 979)` within `2^-123·|x|` of `y` (as in
  `lpNorm_full`), truncated (`Mathri.Log2p1.lpZSh_truncOK`).

The two proofs repeat those of `cr` up to its rounding step.
-/
module

public import Mathri.Log2p1.F64.CR.AccSmall
public import Mathri.Log2p1.F64.CR.LinSmall
public import Mathri.Log2p1.F64.IN.TMD
public import Mathri.Log2p1.F64.IN.ZOut
public import Mathri.F64.EndsZ
import Mathri.Exp2.F64.CR.AccOut
import Mathri.Log2p1.F64.Consts
import Mathri.Log2p1.Real
import Mathri.F64.Abs
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F64 Mathri.Log2 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The word of the small accurate path for a subnormal `x`, from its fraction `m` and sign bit `s`:
`⌊m·(2C₁ - 3)/2^128⌋`, the truncation. -/
def lpSubZ (C1 m s : ℕ) : ℕ := m * (2 * C1 - 3) / 2 ^ 128 + s * 2 ^ 63

/-- **The small accurate path of `_in`**, `|x| < 2^-8`: the word of `RZ(log2(1 + x))` from the word
`w` (`lpAccS` with `c64BitsZ` for `c64Bits` and the subnormal word truncated). -/
def lpAccSZ (C : List ℕ) (w : ℕ) : ℕ :=
  if w / 2 ^ 52 % 2048 = 0 then lpSubZ (C.getD 0 0) (w % 2 ^ 52) (w / 2 ^ 63)
  else Mathri.Log2.c64BitsZ (lpN C w) (decide (w / 2 ^ 63 = 1)) + w / 2 ^ 52 % 2048 * 2 ^ 52 -
    979 * 2 ^ 52

/-- A margin around `Y` as the strict axiom states it, around `|Y|`. -/
theorem far_abs' {Y B : ℝ} (h : ∀ y : Binary64, Fin64 y → B < |val y - Y|) :
    ∀ w : Binary64, Fin64 w → B < abs (val w - |Y|) := by
  intro w hw
  rcases le_or_gt 0 Y with h0 | h0
  · rw [abs_of_nonneg h0]; exact h w hw
  · have := h (-w) (neg_fin hw)
    rw [val_neg hw, show -val w - Y = -(val w - -Y) by ring, abs_neg] at this
    rw [abs_of_neg h0]; exact this

/-- **A truncation on the grid of `2^-1074`**: `c = ±Q·2^-1074`, `Q ≥ 1`, the integer part of
`z/2^-1074`, `z` at most `B` below `|Y|`, `c` of the sign of `Y`, and no binary64 within `B` of
`|Y|`: `c` is a strict truncation of `Y`. -/
theorem truncOK_grid {c : Binary64} {Q : ℕ} {s : Bool} {z Y B : ℝ} (fc : Fin64 c)
    (hv : val c = (if s then -1 else 1) * (Q * 2 ^ (-1074 : ℤ))) (hQ : 1 ≤ Q)
    (hz1 : (Q : ℝ) * 2 ^ (-1074 : ℤ) ≤ z) (hz2 : z < ((Q : ℝ) + 1) * 2 ^ (-1074 : ℤ))
    (hzY : z ≤ |Y|) (hzB : |Y| - z ≤ B) (hsg : s = true ↔ Y < 0)
    (hfar : ∀ w : Binary64, Fin64 w → B < abs (val w - |Y|)) : TruncOK c Y := by
  have hg := two_zpow_pos (-1074)
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hT0 : 0 < (Q : ℝ) * 2 ^ (-1074 : ℤ) := by positivity
  have hB0 : 0 ≤ B := by linarith only [hzB, hzY]
  have hY0 : 0 < |Y| := by linarith only [hT0, hz1, hzY]
  have hcabs : |val c| = (Q : ℝ) * 2 ^ (-1074 : ℤ) := by
    rw [hv, abs_mul, abs_of_pos hT0]; split_ifs <;> simp
  -- no binary64 at `|Y|`
  have hnot : ∀ w : Binary64, Fin64 w → |val w| ≠ |Y| := by
    intro w hw e
    have := hfar _ (abs_fin hw)
    rw [val_abs hw, e, sub_self, abs_zero] at this
    exact absurd this (not_lt.2 hB0)
  have hlt : |val c| < |Y| := lt_of_le_of_ne (by rw [hcabs]; linarith only [hz1, hzY]) (hnot c fc)
  refine ⟨fc, ?_, hlt, fun w hw hcw => ?_, fun w hw e => hnot w hw (by rw [e])⟩
  · rcases Bool.eq_false_or_eq_true s with hs | hs
    · have hY : Y < 0 := hsg.1 hs
      rw [hv, hs]; simp only [↓reduceIte]; nlinarith only [hT0, hY]
    · have hY : 0 ≤ Y := not_lt.1 fun h => by simp [hsg.2 h] at hs
      have hY' : 0 < Y := lt_of_le_of_ne hY fun h => by rw [← h, abs_zero] at hY0; exact lt_irrefl 0 hY0
      rw [hv, hs]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; positivity
  · -- `|w|` is a multiple of `2^-1074` above `Q·2^-1074`
    obtain ⟨n, hn⟩ := Mathri.Exp2.roundAt_mul_of_step (y := val (ExecFloat.Binary.abs w)) (e := -1074)
      le_rfl (Or.inl rfl)
    rw [roundAt_of_onGrid (onGrid_val (abs_fin hw)), val_abs hw] at hn
    rw [hcabs, hn] at hcw
    have hnQ : (Q : ℝ) < n := lt_of_mul_lt_mul_right hcw hg.le
    have hnQ' : (Q : ℤ) + 1 ≤ n := by
      have : (Q : ℤ) < n := by exact_mod_cast hnQ
      omega
    have hnQ'' : ((Q : ℝ) + 1) ≤ n := by exact_mod_cast hnQ'
    have hwz : z < |val w| := by rw [hn]; nlinarith only [hz2, hnQ'', hg]
    by_contra hc
    rw [not_lt] at hc
    have := hfar _ (abs_fin hw)
    rw [val_abs hw, abs_of_nonpos (by linarith only [hc])] at this
    linarith only [this, hwz, hzB]

/-! ## Subnormal `x` -/

set_option maxHeartbeats 400000 in
/-- **The subnormal inputs**: the word is a strict truncation of `log2(1 + x)`. -/
theorem lpSubZ_spec {C1 : ℕ} (hC : |(C1 : ℝ) - 2 ^ 127 / (((1 : ℕ) : ℝ) * Real.log 2)| ≤ 1)
    {x : Binary64} (hx : Fin64 x) (hE : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 0)
    (h0 : val x ≠ 0) (hne : ∀ n : ℤ, val x ≠ (2 : ℝ) ^ n - 1) :
    lpSubZ C1 (ExecFloat.Binary.toNatBits x % 2 ^ 52) (ExecFloat.Binary.toNatBits x / 2 ^ 63) < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (lpSubZ C1 (ExecFloat.Binary.toNatBits x % 2 ^ 52)
        (ExecFloat.Binary.toNatBits x / 2 ^ 63)) : Binary64) (log2p1R (val x)) := by
  obtain ⟨-, -, -, -, -, -, -, -, k1, k2⟩ := kConsts
  have hw := toNatBits_lt64 x
  set w := ExecFloat.Binary.toNatBits x with hwd
  set m := w % 2 ^ 52 with hmd
  have hv := val_of_word_sub x hE
  rw [← hwd] at hv
  have hm0 : m ≠ 0 := by intro h; apply h0; rw [hv, ← hmd, h]; simp
  have hm52 : m < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  set a := (m : ℝ) * 2 ^ (-1074 : ℤ) with had
  have ha0 : 0 < a := by have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
                         positivity
  have haS : a < 1 / 2 ^ 1022 := by
    have : (m : ℝ) < 2 ^ 52 := by exact_mod_cast hm52
    rw [had]; have e : (1 : ℝ) / 2 ^ 1022 = 2 ^ 52 * 2 ^ (-1074 : ℤ) := by norm_num
    rw [e]; exact mul_lt_mul_of_pos_right this (by positivity)
  have hax : |val x| = a := by
    rw [hv, ← hmd]; split_ifs <;> simp [abs_mul, had]
  -- `C1` as a real, and `Cs = 2·C1 - 3`
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hiL : 2 ^ 127 / (((1 : ℕ) : ℝ) * Real.log 2) = 2 ^ 127 * iL2 := by unfold iL2; push_cast; ring
  rw [hiL] at hC
  have hC3 : 3 ≤ 2 * C1 := by
    have := (abs_le.1 hC).1
    have h3 : (3 : ℝ) ≤ 2 * C1 := by nlinarith only [this, k1]
    exact_mod_cast h3
  set Cs := 2 * C1 - 3 with hCs
  have hCsR : (Cs : ℝ) = 2 * C1 - 3 := by rw [hCs, Nat.cast_sub hC3]; push_cast; ring
  set N := m * Cs with hNd
  have hNa : (N : ℝ) * 2 ^ ((-1074 : ℤ) - (128 : ℕ)) = a * (Cs / 2 ^ 128) := by
    rw [hNd, had]; push_cast
    rw [show (2 : ℝ) ^ (-1202 : ℤ) = 2 ^ (-1074 : ℤ) / 2 ^ 128 by norm_num]; ring
  -- `y`
  have hx1 : |val x| ≤ 1 / 2 ^ 8 := by rw [hax]; linarith only [haS]
  obtain ⟨b1, b2⟩ := lp_abs_bounds hx1
  rw [hax] at b1 b2
  set y := log2p1R (val x) with hyd
  set sy := |y| with hsy
  have hy0 : 0 < sy := by
    have : 0 < a * (1442 / 1000) * (1 - a) := by
      have : 0 < 1 - a := by linarith only [haS]
      positivity
    linarith only [this, b1]
  -- `z = N·2^(-1202)` within `2^-124·|y|` below `|y|`
  have hcs1 : (Cs : ℝ) / 2 ^ 128 ≤ iL2 - 1 / 2 ^ 128 := by
    rw [hCsR]; have := (abs_le.1 hC).2; rw [div_le_iff₀ (by positivity)]; nlinarith only [this]
  have hcs2 : iL2 - 5 / 2 ^ 128 ≤ (Cs : ℝ) / 2 ^ 128 := by
    rw [hCsR]; have := (abs_le.1 hC).1; rw [le_div_iff₀ (by positivity)]; nlinarith only [this]
  -- the real bounds on `|y|`, sharper than `lp_abs_bounds`
  have hx1' : -1 < val x := by have := abs_le.1 hx1; linarith only [this.1]
  have hl1 := abs_log_one_add_ge hx1'
  have hl2 := abs_log_one_add_le (w := val x) (by rw [hax]; linarith only [haS])
  rw [hax] at hl1 hl2
  have hsyL : sy = |Real.log (1 + val x)| * iL2 := by
    rw [hsy, hyd, lp_eq, abs_mul, abs_of_pos (by linarith only [k1] : (0 : ℝ) < iL2)]
  have u1 : a * iL2 - a * (a * 2) ≤ sy := by
    rw [hsyL]
    have e1 : a * (1 - a) ≤ a / (1 + a) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [ha0, mul_pos ha0 ha0]
    have := mul_le_mul_of_nonneg_right (e1.trans hl1) (by linarith only [k1] : (0 : ℝ) ≤ iL2)
    nlinarith only [this, k2, mul_pos ha0 ha0]
  have u2 : sy ≤ a * iL2 + a * (a * 4) := by
    rw [hsyL]
    have e2 : a / (1 - a) ≤ a * (1 + 2 * a) := by
      rw [div_le_iff₀ (by linarith only [haS])]; nlinarith only [ha0, haS, mul_pos ha0 ha0]
    have := mul_le_mul_of_nonneg_right (hl2.trans e2) (by linarith only [k1] : (0 : ℝ) ≤ iL2)
    nlinarith only [this, k2, mul_pos ha0 ha0]
  have hsmall : a * (a * 4) ≤ a * (1 / 2 ^ 1000) := by
    refine mul_le_mul_of_nonneg_left ?_ ha0.le; linarith only [haS]
  have hz2 : (N : ℝ) * 2 ^ ((-1074 : ℤ) - (128 : ℕ)) ≤ sy := by
    rw [hNa]
    have := mul_le_mul_of_nonneg_left hcs1 ha0.le
    nlinarith only [this, u1, hsmall, mul_pos ha0 ha0]
  have hz1 : sy - sy / 2 ^ 124 ≤ (N : ℝ) * 2 ^ ((-1074 : ℤ) - (128 : ℕ)) := by
    rw [hNa]
    have := mul_le_mul_of_nonneg_left hcs2 ha0.le
    have h4 := mul_le_mul_of_nonneg_right u2 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 124)
    have h5 := mul_le_mul_of_nonneg_left k1 ha0.le
    have e : sy - sy / 2 ^ 124 = sy * (1 - 1 / 2 ^ 124) := by ring
    rw [e]
    nlinarith only [this, h4, h5, hsmall, ha0]
  -- the truncation
  have hfar := far_abs' (Mathri.TMD.log2p1_in_tmd x hx hx1' hne)
  unfold Mathri.TMD.log2p1B at hfar
  rw [← hyd, ← hsy] at hfar
  set Q := N / 2 ^ 128 with hQd
  have hQ53 : Q ≤ 2 ^ 53 := by
    rw [hQd, Nat.div_le_iff_le_mul_add_pred (by positivity)]
    have hCs' : Cs ≤ 2 ^ 129 := by
      have : (Cs : ℝ) ≤ 2 ^ 129 := by
        have := hcs1; rw [div_le_iff₀ (by positivity)] at this; nlinarith only [this, k2]
      exact_mod_cast this
    have : N ≤ 2 ^ 52 * 2 ^ 129 := Nat.mul_le_mul hm52.le hCs'
    omega
  have hzN : (N : ℝ) * 2 ^ ((-1074 : ℤ) - (128 : ℕ)) = (N : ℝ) / 2 ^ 128 * 2 ^ (-1074 : ℤ) := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; ring
  rw [hzN] at hz1 hz2
  have q1 : (Q : ℝ) * 2 ^ 128 ≤ N := by exact_mod_cast Nat.div_mul_le_self N (2 ^ 128)
  have q2 : (N : ℝ) < (Q + 1) * 2 ^ 128 := by
    have := Nat.lt_div_mul_add (a := N) (show 0 < 2 ^ 128 by positivity)
    have : (N : ℝ) < ((N / 2 ^ 128 : ℕ) : ℝ) * 2 ^ 128 + 2 ^ 128 := by exact_mod_cast this
    rw [← hQd] at this; linarith only [this]
  have z1 : (Q : ℝ) * 2 ^ (-1074 : ℤ) ≤ (N : ℝ) / 2 ^ 128 * 2 ^ (-1074 : ℤ) :=
    mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ (by positivity)]; exact q1) (by positivity)
  have z2 : (N : ℝ) / 2 ^ 128 * 2 ^ (-1074 : ℤ) < ((Q : ℝ) + 1) * 2 ^ (-1074 : ℤ) :=
    mul_lt_mul_of_pos_right (by rw [div_lt_iff₀ (by positivity)]; exact q2) (by positivity)
  have hQ1 : 1 ≤ Q := by
    by_contra hc
    have hQ0 : Q = 0 := by omega
    rw [hQ0, Nat.cast_zero, zero_add, one_mul] at z2
    have : (2 : ℝ) ^ (-1074 : ℤ) ≤ sy - sy / 2 ^ 124 := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
      have e : a * iL2 - a * (a * 2) ≤ sy := u1
      have h2 : 2 ^ (-1074 : ℤ) ≤ a := by rw [had]; nlinarith only [hm1, two_zpow_pos (-1074)]
      have h3 : a * (a * 2) ≤ a * (1 / 2 ^ 1000) := by
        refine mul_le_mul_of_nonneg_left ?_ ha0.le; linarith only [haS]
      have s1 : a * (1442 / 1000) ≤ a * iL2 := mul_le_mul_of_nonneg_left k1 ha0.le
      have hsy : a * (14 / 10) ≤ sy := by linarith only [e, h3, s1, ha0]
      have hsy2 : sy / 2 ^ 124 ≤ sy * (1 / 2 ^ 124) := le_of_eq (by ring)
      have hsy3 : a ≤ sy - sy / 2 ^ 124 := by linarith only [hsy, hsy2, ha0]
      exact h2.trans hsy3
    linarith only [this, hz1, z2]
  -- the word
  have hsb : w / 2 ^ 63 = 0 ∨ w / 2 ^ 63 = 1 := by omega
  have hword : lpSubZ C1 m (w / 2 ^ 63) = (if w / 2 ^ 63 = 1 then 2 ^ 63 else 0) + 0 * 2 ^ 52 + Q := by
    have e : lpSubZ C1 m (w / 2 ^ 63) = Q + w / 2 ^ 63 * 2 ^ 63 := rfl
    rw [e]; rcases hsb with h | h <;> rw [h] <;> norm_num; ring
  rw [hword]
  obtain ⟨hf, hval⟩ := val_ofNatBits_grid (decide (w / 2 ^ 63 = 1)) 0 Q hQ53 (by norm_num)
    (Or.inl rfl)
  simp only [decide_eq_true_eq] at hf hval
  refine ⟨by split_ifs <;> omega, ?_⟩
  rw [show ((0 : ℕ) : ℤ) - 1074 = -1074 by norm_num] at hval
  have hyx : (y < 0 ↔ w / 2 ^ 63 = 1) := by
    rw [hyd, lp_eq]
    have hs := log_one_add_neg_iff hx1'
    obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
    have hne : val x ≠ 0 := h0
    constructor
    · intro hy; by_contra hc
      have : 0 ≤ val x := s0 (by omega)
      have := hs.not.2 (by intro h; exact absurd h (not_lt.2 this))
      nlinarith only [hy, this, k1, mul_nonneg (not_lt.1 this) (by linarith only [k1] : (0 : ℝ) ≤ iL2)]
    · intro h1
      have : val x < 0 := lt_of_le_of_ne (s1 (by omega)) hne
      have := hs.2 this
      nlinarith only [this, k1]
  refine truncOK_grid hf (s := decide (w / 2 ^ 63 = 1)) (by simpa using hval) hQ1 z1 z2 hz2
    (B := sy / 2 ^ 118) (by
      have : sy / 2 ^ 124 ≤ sy / 2 ^ 118 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hy0]
      linarith only [hz1, this]) (by simpa using hyx.symm) hfar

/-! ## Normal `x` -/

set_option maxHeartbeats 1000000 in
/-- **The normal inputs**, `2^-1022 ≤ |x| < 2^-8`, without the axiom: what the word program needs
(`LpSPre`), and `N` within `2^-118·|y|` of `y = log2(1 + x)`. -/
theorem lpNormCoreZ {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true) {x : Binary64}
    (hx : Fin64 x) (hE : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≠ 0)
    (h8 : |val x| < 1 / 2 ^ 8) :
    (1 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ∧
      ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≤ 1014 ∧
      lpA (2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52) (ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048)
        ≤ 2 ^ 120 ∧
      2 ^ 180 ≤ lpN D.C (ExecFloat.Binary.toNatBits x) ∧ lpN D.C (ExecFloat.Binary.toNatBits x) < 2 ^ 225) ∧
    0 < |log2p1R (val x)| ∧
    |(if decide (ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1) then -1 else 1) *
        ((lpN D.C (ExecFloat.Binary.toNatBits x) : ℝ) / 2 ^ 224 *
          2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 : ℕ) : ℤ) - 979)) - log2p1R (val x)| ≤
      |log2p1R (val x)| / 2 ^ 118 := by
  obtain ⟨-, -, -, -, -, -, -, -, k1, k2⟩ := kConsts
  have hw := toNatBits_lt64 x
  set w := ExecFloat.Binary.toNatBits x with hwd
  set E := w / 2 ^ 52 % 2048 with hEd
  set mx := 2 ^ 52 + w % 2 ^ 52 with hmxd
  set sg := decide (w / 2 ^ 63 = 1) with hsg
  have hn : 2 ^ 52 ≤ w % 2 ^ 63 := by omega
  have hfl := sp64_fin_lt hx
  -- `x = ±mx·2^(E - 1075)`
  have hwa : wordAbs (w % 2 ^ 63) = (mx : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
    unfold wordAbs; rw [hmxd, hEd]; congr 3 <;> [skip; congr 2] <;> omega
  have hxv : val x = (if sg then -1 else 1) * ((mx : ℝ) * 2 ^ ((E : ℤ) - 1075)) := by
    rw [val_word hx hn, ← hwd, hwa, hsg]
    by_cases h : w < 2 ^ 63
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), decide_eq_false (by omega)]; simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), decide_eq_true (by omega)]; simp
  have hax : |val x| = (mx : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
    have e : |(if sg then -1 else 1 : ℝ)| = 1 := by split_ifs <;> simp
    rw [hxv, abs_mul, e, one_mul, abs_of_pos (by positivity)]
  have hmx1 : (2 : ℝ) ^ 52 ≤ mx := by rw [hmxd]; push_cast; linarith only [show (0 : ℝ) ≤ ((w % 2 ^ 52 : ℕ) : ℝ) by positivity]
  have hmx2 : (mx : ℝ) < 2 ^ 53 := by
    have : mx < 2 ^ 53 := by omega
    exact_mod_cast this
  have hE1 : 1 ≤ E := Nat.one_le_iff_ne_zero.2 hE
  have hE2 : E ≤ 1014 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (-8 : ℤ) ≤ 2 ^ ((E : ℤ) - 1075 + 52) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ ((E : ℤ) - 1075 + 52) ≤ (mx : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
      have e : (2 : ℝ) ^ ((E : ℤ) - 1075 + 52) = 2 ^ 52 * 2 ^ ((E : ℤ) - 1075) := by
        rw [zpow_add₀ (by norm_num), mul_comm]; norm_num
      rw [e]; exact mul_le_mul_of_nonneg_right hmx1 (by positivity)
    rw [← hax] at h2
    have : (2 : ℝ) ^ (-8 : ℤ) = 1 / 2 ^ 8 := by norm_num
    exact absurd (((this.symm.trans_le h1).trans h2).trans_lt h8) (lt_irrefl _)
  -- `a = ⌊|x|·2^128⌋`
  have hx128 : |val x| * 2 ^ 128 = (mx : ℝ) * 2 ^ ((E : ℤ) - 947) := by
    rw [hax, mul_assoc, ← zpow_natCast (2 : ℝ) 128, ← zpow_add₀ (by norm_num)]; congr 2; push_cast; ring
  set a := lpA mx E with had
  have ha : (a : ℝ) ≤ |val x| * 2 ^ 128 ∧ |val x| * 2 ^ 128 < a + 1 ∧
      (1 / 2 ^ 76 ≤ |val x| → (a : ℝ) = |val x| * 2 ^ 128) := by
    rw [hx128]
    by_cases hb : 947 ≤ E
    · have e : (a : ℝ) = (mx : ℝ) * 2 ^ ((E : ℤ) - 947) := by
        rw [had, lpA, ite_eq_left_of_eq_true _ _ (eq_true hb)]; push_cast
        rw [show ((E : ℤ) - 947) = ((E - 947 : ℕ) : ℤ) by omega, zpow_natCast]
      exact ⟨e.le, by rw [e]; linarith only, fun _ => e⟩
    · have hd : (a : ℝ) = ((mx / 2 ^ (947 - E) : ℕ) : ℝ) := by rw [had, lpA, ite_eq_right_of_eq_false _ _ (eq_false hb)]
      have e : (mx : ℝ) * 2 ^ ((E : ℤ) - 947) = (mx : ℝ) / 2 ^ (947 - E) := by
        rw [show ((E : ℤ) - 947) = -((947 - E : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]; ring_nf
      rw [e, hd]
      have q1 := Nat.div_mul_le_self mx (2 ^ (947 - E))
      have q2 := Nat.lt_div_mul_add (a := mx) (show 0 < 2 ^ (947 - E) by positivity)
      have hp : (0 : ℝ) < 2 ^ (947 - E) := by positivity
      refine ⟨?_, ?_, fun h76 => ?_⟩
      · rw [le_div_iff₀ hp]; exact_mod_cast q1
      · rw [div_lt_iff₀ hp]
        have : (mx : ℝ) < ((mx / 2 ^ (947 - E) : ℕ) : ℝ) * 2 ^ (947 - E) + 2 ^ (947 - E) := by
          exact_mod_cast q2
        linarith only [this]
      · exfalso
        have h1 : (mx : ℝ) * 2 ^ ((E : ℤ) - 1075) < 2 ^ 53 * 2 ^ ((946 : ℤ) - 1075) :=
          mul_lt_mul hmx2 (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)
            (by positivity)
        rw [← hax] at h1
        have : (2 : ℝ) ^ 53 * 2 ^ ((946 : ℤ) - 1075) = 1 / 2 ^ 76 := by norm_num
        exact absurd (h76.trans_lt (h1.trans_eq this)) (lt_irrefl _)
  obtain ⟨ha1, ha2, hex⟩ := ha
  have hneg : sg = true ↔ val x < 0 := by
    rw [hxv]; cases sg
    · simp only [Bool.false_eq_true, ite_false, one_mul, false_iff, not_lt]; positivity
    · simp only [ite_true, neg_one_mul, true_iff, neg_lt_zero]; positivity
  have hH := lpH_err hD (x := val x) (by linarith only [h8]) ha1 ha2 hex sg hneg
  set H := l64Hor sg a D.C with hHd
  set N := 2 * (mx * H) with hNd
  -- `V = ±N/2^224·2^(E - 979)` against `y`
  set V := (if sg then -1 else 1) * ((N : ℝ) / 2 ^ 224 * 2 ^ ((E : ℤ) - 979)) with hVd
  have hV : 2 ^ 129 * val x * (H : ℝ) = 2 ^ 256 * V := by
    rw [hxv, hVd, hNd]; push_cast
    rw [show ((E : ℤ) - 979) = ((E : ℤ) - 1075) + 96 by ring, zpow_add₀ (by norm_num)]
    norm_num; ring_nf
  rw [hV] at hH
  set y := log2p1R (val x) with hyd
  obtain ⟨b1, b2⟩ := lp_abs_bounds (x := val x) (by linarith only [h8])
  rw [← hyd] at b1 b2
  have hx0 := abs_nonneg (val x)
  have hVy : |V - y| ≤ |val x| / 2 ^ 123 := by
    rw [abs_le] at hH ⊢; constructor <;> nlinarith only [hH.1, hH.2]
  have hy1 : |val x| * (143 / 100) ≤ |y| := by nlinarith only [b1, h8, hx0]
  -- `N` in range
  have hHlo : (2 : ℝ) ^ 127 ≤ H ∧ (H : ℝ) < 2 ^ 128 := by
    have hxp : 0 < |val x| := by rw [hax]; positivity
    have e1 : |2 ^ 129 * val x * (H : ℝ)| = 2 ^ 129 * |val x| * H := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 129),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) H)]
    have hH' := abs_sub_abs_le_abs_sub (2 ^ 129 * val x * (H : ℝ)) (2 ^ 256 * y)
    have hH'' := abs_sub_abs_le_abs_sub (2 ^ 256 * y) (2 ^ 129 * val x * (H : ℝ))
    rw [abs_sub_comm] at hH''
    rw [← hV] at hH
    rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 256)] at hH' hH''
    constructor
    · by_contra hc; push Not at hc
      have : 2 ^ 129 * |val x| * (H : ℝ) ≤ 2 ^ 129 * |val x| * 2 ^ 127 :=
        mul_le_mul_of_nonneg_left hc.le (by positivity)
      nlinarith only [this, hH'', hH, hy1, hxp]
    · by_contra hc; push Not at hc
      have : 2 ^ 129 * |val x| * 2 ^ 128 ≤ 2 ^ 129 * |val x| * (H : ℝ) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      nlinarith only [this, hH', hH, b2, hxp, h8]
  have hN1 : 2 ^ 180 ≤ N := by
    have : (2 : ℝ) ^ 180 ≤ N := by
      rw [hNd]; push_cast; nlinarith only [hmx1, hHlo.1]
    exact_mod_cast this
  have hN2 : N < 2 ^ 225 := by
    have : (N : ℝ) < 2 ^ 225 := by
      rw [hNd]; push_cast; nlinarith only [hmx2, hHlo.2, (Nat.cast_nonneg H : (0 : ℝ) ≤ H), (Nat.cast_nonneg mx : (0 : ℝ) ≤ mx)]
    exact_mod_cast this
  have ha120 : a ≤ 2 ^ 120 := by
    have : (a : ℝ) ≤ 2 ^ 120 := by
      have := mul_lt_mul_of_pos_right h8 (by positivity : (0 : ℝ) < 2 ^ 128)
      have e : (1 : ℝ) / 2 ^ 8 * 2 ^ 128 = 2 ^ 120 := by norm_num
      linarith only [ha1, this, e]
    exact_mod_cast this
  have hy0 : 0 < |y| := by
    have : 0 < |val x| := by rw [hax]; positivity
    linarith only [hy1, this]
  refine ⟨⟨hE1, hE2, ha120, hN1, hN2⟩, hy0, ?_⟩
  have : |val x| / 2 ^ 123 ≤ |y| / 2 ^ 118 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hy1, hx0]
  exact hVy.trans this

/-- **The normal inputs**, `2^-1022 ≤ |x| < 2^-8` (axiom `Mathri.TMD.log2p1_in_tmd`). -/
theorem lpNormZ {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true) {x : Binary64}
    (hx : Fin64 x) (hE : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≠ 0)
    (h8 : |val x| < 1 / 2 ^ 8) (hne : ∀ n : ℤ, val x ≠ (2 : ℝ) ^ n - 1) :
    lpAccSZ D.C (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (lpAccSZ D.C (ExecFloat.Binary.toNatBits x)) : Binary64)
        (log2p1R (val x)) := by
  obtain ⟨⟨hE1, hE2, -, hN1, hN2⟩, hy0, hVy⟩ := lpNormCoreZ hD hx hE h8
  have hword : lpAccSZ D.C (ExecFloat.Binary.toNatBits x) =
      Mathri.Log2.c64BitsZ (lpN D.C (ExecFloat.Binary.toNatBits x))
        (decide (ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1)) +
        ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 * 2 ^ 52 - 979 * 2 ^ 52 := by
    unfold lpAccSZ; rw [ite_eq_right_of_eq_false _ _ (eq_false hE)]
  rw [hword]
  have hx1 : -1 < val x := by have := abs_lt.1 h8; linarith only [this.1]
  have hfar := far_abs' (Mathri.TMD.log2p1_in_tmd x hx hx1 hne)
  unfold Mathri.TMD.log2p1B at hfar
  exact lpZSh_truncOK hN1 hN2 hE1 hE2 (B := |log2p1R (val x)| / 2 ^ 118) hVy
    (div_lt_self hy0 (by norm_num)) hfar

/-- `x = 2^n - 1` only at `0` below `2^-8`. -/
theorem lp_ne_small {x : ℝ} (h0 : x ≠ 0) (h8 : |x| < 1 / 2 ^ 8) : ∀ n : ℤ, x ≠ (2 : ℝ) ^ n - 1 := by
  intro n e
  have h1 := abs_lt.1 h8
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have : (2 : ℝ) ^ n ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this
    linarith only [this, e, h1.1]
  · rw [hn, zpow_zero, sub_self] at e; exact h0 e
  · have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ n := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this
    linarith only [this, e, h1.2]

/-- **The small accurate path of `_in` is a strict truncation** of `log2(1 + x)` on every finite
nonzero `x` with `|x| < 2^-8` (axiom `Mathri.TMD.log2p1_in_tmd`). -/
theorem lpAccSZ_spec {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true) {x : Binary64}
    (hx : Fin64 x) (h0 : val x ≠ 0) (h8 : |val x| < 1 / 2 ^ 8) :
    lpAccSZ D.C (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (lpAccSZ D.C (ExecFloat.Binary.toNatBits x)) : Binary64)
        (log2p1R (val x)) := by
  have hne := lp_ne_small h0 h8
  by_cases hE : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 0
  · obtain ⟨-, -, -, -, -, hC, -⟩ := L64AccOK_spec hD
    have hC1 := l64CoefOK_spec (by norm_num) (hC 0 (by norm_num))
    have e : lpAccSZ D.C (ExecFloat.Binary.toNatBits x) = lpSubZ (D.C.getD 0 0)
        (ExecFloat.Binary.toNatBits x % 2 ^ 52) (ExecFloat.Binary.toNatBits x / 2 ^ 63) := by
      unfold lpAccSZ; rw [ite_eq_left_of_eq_true _ _ (eq_true hE)]
    rw [e]
    exact lpSubZ_spec (by simpa using hC1) hx hE h0 hne
  · exact lpNormZ hD hx hE h8 hne

end Mathri.Log2p1
