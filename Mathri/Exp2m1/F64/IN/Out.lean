/-
The outputs of the binary64 `exp2m1_in`: strict truncations and the ends around them.

* `tOutZ_trunc`: `atan`'s truncating output on `V/2^190` in `[1/2, 2)`, less `(1023 - E)·2^52` on
  the word, truncates `y` strictly when `V/2^190·2^(E-1023)` is within `2^-118·|y|` of `|y|` and no
  binary64 lies that near `y` (the tiny paths `T1`, `T2`);
* `truncOK_sub`: `±Q·2^-1074` truncates `Y` strictly when `Q·2^-1074 ≤ z < (Q + 1)·2^-1074` for a
  `z` within `B` of `|Y|`, and no binary64 lies within `B` of `|Y|` (the tiny path `T0`);
* `enclX_zero_pos`, `enclX_zero_neg`: `[+0, 2^-1074]` and `[-2^-1074, -0]` around what lies strictly
  between their ends (`x = ±2^-1074`, where the truncation is a zero);
* `endsSF_congr`: the ends depend on the sign word only through its sign and whether its magnitude
  is zero;
* `maxZ_truncOK`, `m1Z_truncOK`: the largest finite binary64 and `-1 + 2^-53` at the ends of the
  range.

Move candidates: `endsSF_congr`, `word_add_negK`, `enclX_zero_pos`, `enclX_zero_neg`, `truncOK_sub`
and `maxZ_truncOK` are generic (`Mathri.F64.EndsS`, `Mathri.F64.EndsX`, `Mathri.F64.EndsZ`).
-/
module

public import Mathri.F64.EndsZ
public import Mathri.F64.EndsS
public import Mathri.F64.Directed
public import Mathri.Atan.F64.IN.AccOut
public import Mathri.Expm1.F64.IN.Fn
public import Mathri.Sinh.F64.IN.Big
import Mathri.F64.EndsX
import Mathri.F64.Scale
import Mathri.F64.SignBit
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.F64.Word
import Mathri.Sinh.F64.IN.SinhAccOut
import Mathri.Sinh.F64.IN.FastCosh
import Mathri.Expm1.F64.IN.Near
import Mathri.Expm1.F64.IN.AccPath
import Mathri.Atan.F64.IN.LinAcc
import Mathri.Exp2m1.F64.CR.Int
import Mathri.Exp2m1.F64.CR.AccTiny
import Mathri.Exp2.F64.CR.AccOut

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (arcOutZ)

set_option exponentiation.threshold 2000

/-! ## Words -/

/-- Adding the word of `-K·2^52` subtracts `K·2^52` from a word at least that large. -/
theorem word_add_negK {o K : ℕ} (ho : o < 2 ^ 64) (hK : K * 2 ^ 52 ≤ o) :
    (BitVec.ofNat 64 o + BitVec.ofInt 64 (-(K : ℤ) * 2 ^ 52)).toNat = o - K * 2 ^ 52 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  norm_num
  omega

/-- **The ends depend on the sign word** only through its sign and whether its magnitude is zero. -/
theorem endsSF_congr (c : Binary64) {e1 e2 : BitVec 64} (h1 : e1 &&& 0x7fffffffffffffff#64 ≠ 0)
    (h2 : e2 &&& 0x7fffffffffffffff#64 ≠ 0) (hs : e1 >>> 63 = e2 >>> 63) :
    endsSF c e1 = endsSF c e2 := by
  have k : ∀ e : BitVec 64, e &&& 0x7fffffffffffffff#64 ≠ 0 →
      ((e &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63 = 1#64 := by
    intro e he
    have := toNat_and_mag64 e
    generalize e &&& 0x7fffffffffffffff#64 = a at he this ⊢
    bv_omega
  unfold endsSF
  rw [k e1 h1, k e2 h2, hs]

/-- A margin around `Y` is one around `|Y|`. -/
theorem far_abs {Y B : ℝ} (h : ∀ y : Binary64, Fin64 y → B < |val y - Y|) :
    ∀ w : Binary64, Fin64 w → B < abs (val w - |Y|) := by
  intro w hw
  rcases le_or_gt 0 Y with h0 | h0
  · rw [abs_of_nonneg h0]; exact h w hw
  · have := h (-w) (neg_fin hw)
    rw [val_neg hw, show -val w - Y = -(val w - -Y) by ring, abs_neg] at this
    rw [abs_of_neg h0]; exact this

/-! ## The scaled output of the tiny paths -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- **The scaled truncating output, positive**: for `V/2^190` in `[1/2, 2)` and `E ≥ 2`, the word
`arcOutZ V false` less `(1023 - E)·2^52` truncates `y > 0` strictly when `V/2^190·2^(E-1023)` is
within `2^-118·y` of `y` and every binary64 is farther. -/
theorem tOutZ_pos {V E : ℕ} {y : ℝ} (hV1 : 2 ^ 189 ≤ V) (hV2 : V < 2 ^ 191) (hE1 : 2 ≤ E)
    (hE2 : E ≤ 1023) (hy0 : 0 < y)
    (hfar : ∀ w : Binary64, Fin64 w → y / 2 ^ 118 < |val w - y|)
    (hv : |(V : ℝ) / 2 ^ 190 * 2 ^ ((E : ℤ) - 1023) - y| ≤ y / 2 ^ 118) :
    (1023 - E) * 2 ^ 52 ≤ arcOutZ V false ∧
      TruncOK (ExecFloat.Binary.ofNatBits (arcOutZ V false - (1023 - E) * 2 ^ 52) :
        Binary64) y := by
  set k : ℤ := (E : ℤ) - 1023 with hkd
  have hK0 : (0 : ℝ) < 2 ^ k := two_zpow_pos k
  have hKm : (0 : ℝ) < 2 ^ (-k) := two_zpow_pos (-k)
  have hKi : (2 : ℝ) ^ k * 2 ^ (-k) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have hK1 : (2 : ℝ) ^ k ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hKl : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h1022 : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 * 2 ^ (-1021 : ℤ) := by
    rw [show (-1022 : ℤ) = -1 + -1021 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  set s := y * 2 ^ (-k) with hsd
  have hs0 : 0 < s := mul_pos hy0 hKm
  have hss : s * 2 ^ k = y := by rw [hsd, mul_assoc, mul_comm ((2 : ℝ) ^ (-k)), hKi, mul_one]
  set u := (V : ℝ) / 2 ^ 190 with hud
  have hu1 : 1 / 2 ≤ u := by
    rw [hud, le_div_iff₀ (by positivity)]
    have : ((2 ^ 189 : ℕ) : ℝ) ≤ V := by exact_mod_cast hV1
    push_cast at this; linarith only [this]
  have hu2 : u < 2 := by
    rw [hud, div_lt_iff₀ (by positivity)]
    have : (V : ℝ) < ((2 ^ 191 : ℕ) : ℝ) := by exact_mod_cast hV2
    push_cast at this; linarith only [this]
  have hv' : |u - s| ≤ s / 2 ^ 118 := by
    have e : u - s = (u * 2 ^ k - y) * 2 ^ (-k) := by
      rw [hsd, sub_mul, mul_assoc, hKi, mul_one]
    rw [e, abs_mul, abs_of_pos hKm]
    calc _ ≤ y / 2 ^ 118 * 2 ^ (-k) := mul_le_mul_of_nonneg_right hv hKm.le
      _ = s / 2 ^ 118 := by rw [hsd]; ring
  clear_value s
  -- `1/2` is farther than `2^-118·s` from `s`: its scaling `2^(E - 1024)` is a binary64
  obtain ⟨fH, vH⟩ := pow_word (n := E - 1) (by omega) (by omega)
  have eH : (2 : ℝ) ^ (((E - 1 : ℕ) : ℤ) - 1023) = 1 / 2 * 2 ^ k := by
    rw [show (((E - 1 : ℕ) : ℤ) - 1023) = -1 + k by rw [hkd]; push_cast [show 1 ≤ E by omega]; ring,
      zpow_add₀ (by norm_num)]
    norm_num
  have hhalf : s / 2 ^ 118 < |1 / 2 - s| := by
    have := hfar _ fH
    rw [vH, eH, ← hss, ← sub_mul, abs_mul, abs_of_pos hK0] at this
    have h' : s / 2 ^ 118 * 2 ^ k < |1 / 2 - s| * 2 ^ k := by linarith only [this]
    exact lt_of_mul_lt_mul_right h' hK0.le
  have hsh : 1 / 2 < s := by
    by_contra hc; rw [not_lt] at hc
    rw [abs_of_nonneg (by linarith only [hc])] at hhalf
    have := (abs_le.1 hv').2
    linarith only [hhalf, this, hu1]
  rw [abs_of_neg (by linarith only [hsh])] at hhalf
  have hs2 : s < 3 := by
    have := (abs_le.1 hv').1
    linarith only [this, hu2, hs0]
  have hfar' : ∀ w : Binary64, Fin64 w → s / 2 ^ 118 < |val w - s| := by
    intro w fw
    by_cases hw : val w < 1 / 2
    · rw [abs_sub_comm, abs_of_pos (by linarith only [hw, hsh])]
      linarith only [hhalf, hw]
    · rw [not_lt] at hw
      by_contra hn; rw [not_lt] at hn
      have hn' := abs_le.1 hn
      have hw1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val w := le_trans (by norm_num) hw
      have hw2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val w * 2 ^ k := by
        rw [h1022]; exact mul_le_mul hw hKl (by positivity) (by linarith only [hw])
      have hw3 : val w * 2 ^ k < 2 ^ (1024 : ℤ) := by
        have : val w ≤ 4 := by linarith only [hn'.2, hs2, hs0]
        calc val w * 2 ^ k ≤ 4 * 1 := mul_le_mul this hK1 hK0.le (by norm_num)
          _ < 2 ^ (1024 : ℤ) := by norm_num
      obtain ⟨f2, v2⟩ := scale_word fw k hw1 hw2 hw3
      have := hfar _ f2
      rw [v2, ← hss, ← sub_mul, abs_mul, abs_of_pos hK0] at this
      have h2 := mul_le_mul_of_nonneg_right hn hK0.le
      linarith only [this, h2]
  have hB : s / 2 ^ 118 < s := by linarith only [hs0]
  have hV1' : 2 ^ 134 ≤ V := le_trans (by norm_num) hV1
  have t0 := Mathri.Sinh.arcOutZ_trunc hV1' hV2 hs0 hv' hB hfar'
  set c : Binary64 := ExecFloat.Binary.ofNatBits (arcOutZ V false) with hcd
  obtain ⟨fh, vh⟩ := pow_word (n := 1022) (by norm_num) (by norm_num)
  have vh' : val (ExecFloat.Binary.ofNatBits (1022 * 2 ^ 52) : Binary64) = 1 / 2 := by
    rw [vh]; norm_num
  have hc2 := Mathri.Sinh.truncOK_abs_ge t0 fh (by
    rw [vh', abs_of_pos hs0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact hsh.le)
  have hc0 : 0 < val c := by
    have := t0.2.1; by_contra hn; rw [not_lt] at hn; nlinarith only [this, hn, hs0]
  rw [vh', abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hc0] at hc2
  have hc : (2 : ℝ) ^ (-1022 : ℤ) ≤ val c := le_trans (by norm_num) hc2
  have hck : (2 : ℝ) ^ (-1022 : ℤ) ≤ val c * 2 ^ k := by
    rw [h1022]; exact mul_le_mul hc2 hKl (by positivity) hc0.le
  have hsv : s * 2 ^ k < 2 ^ (1024 : ℤ) := by
    calc s * 2 ^ k ≤ 3 * 1 := mul_le_mul hs2.le hK1 hK0.le (by norm_num)
      _ < _ := by norm_num
  have t1 := Mathri.Expm1.truncOK_scaleZ t0 hc hck hsv
    (lt_trans hs2 (by norm_num : (3 : ℝ) < 2 ^ (1024 : ℤ)))
  rw [hss] at t1
  -- the word
  have ho := Mathri.Atan.arcOutZ_lt hV1' (lt_trans hV2 (by norm_num)) false
  have hto : ExecFloat.Binary.toNatBits c = arcOutZ V false := toNatBits_ofNatBits_lt _ ho
  have hK : (1023 - E) * 2 ^ 52 ≤ arcOutZ V false := by
    by_contra hn
    have := (word_cmp t0.1 (c := 1022 * 2 ^ 52) (by norm_num)).1 (by rw [hto]; omega)
    rw [show wordAbs (1022 * 2 ^ 52) = 1 / 2 by unfold wordAbs; norm_num, abs_of_pos hc0] at this
    linarith only [this, hc2]
  refine ⟨hK, ?_⟩
  have hk' : k * 2 ^ 52 = -((1023 - E : ℕ) : ℤ) * 2 ^ 52 := by rw [hkd]; push_cast [hE2]; ring
  rw [hto, hk', word_add_negK ho hK] at t1
  exact t1

/-- **The scaled truncating output**: as `tOutZ_pos`, of either sign. -/
theorem tOutZ_trunc {V E : ℕ} {s : Bool} {y : ℝ} (hV1 : 2 ^ 189 ≤ V) (hV2 : V < 2 ^ 191)
    (hE1 : 2 ≤ E) (hE2 : E ≤ 1023) (hs : (if s then -1 else 1) * y = |y|) (hy0 : y ≠ 0)
    (hfar : ∀ w : Binary64, Fin64 w → |y| / 2 ^ 118 < |val w - y|)
    (hv : abs ((V : ℝ) / 2 ^ 190 * 2 ^ ((E : ℤ) - 1023) - |y|) ≤ |y| / 2 ^ 118) :
    (1023 - E) * 2 ^ 52 ≤ arcOutZ V s ∧
      TruncOK (ExecFloat.Binary.ofNatBits (arcOutZ V s - (1023 - E) * 2 ^ 52) : Binary64) y := by
  have hya : 0 < |y| := abs_pos.2 hy0
  obtain ⟨hK, t⟩ := tOutZ_pos hV1 hV2 hE1 hE2 hya (far_abs hfar) hv
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hs
    rw [← hs] at t
    exact ⟨hK, t⟩
  · simp only [↓reduceIte, neg_one_mul] at hs
    have hV1' : 2 ^ 134 ≤ V := le_trans (by norm_num) hV1
    have hlt := Mathri.Atan.arcOutZ_lt hV1' (lt_trans hV2 (by norm_num)) true
    rw [Mathri.Expm1.arcOutZ_true] at hlt ⊢
    refine ⟨by omega, ?_⟩
    have e : arcOutZ V false + 2 ^ 63 - (1023 - E) * 2 ^ 52 =
        (arcOutZ V false - (1023 - E) * 2 ^ 52) + 2 ^ 63 := by omega
    rw [e]
    obtain ⟨n1, n2⟩ := neg_word (w := arcOutZ V false - (1023 - E) * 2 ^ 52 + 2 ^ 63) (by omega)
      (by omega)
    rw [Nat.add_sub_cancel] at n1 n2
    have f := n1.2 t.1
    have := truncOK_neg t
    rw [← hs, neg_neg] at this
    exact truncOK_congr this f (by rw [n2 f, val_neg t.1])

/-! ## The grid of `2^-1074` -/

set_option maxRecDepth 10000 in
/-- **A truncation on the grid of `2^-1074`**: `c = ±Q·2^-1074`, `1 ≤ Q < 2^53`, the integer part of
`z/2^-1074` for a `z` within `B` of `|Y|`, `c` of the sign of `Y`, and no binary64 within `B` of
`|Y|`. -/
theorem truncOK_sub {c : Binary64} {Q : ℕ} {s : Bool} {z Y B : ℝ} (fc : Fin64 c)
    (hv : val c = (if s then -1 else 1) * (Q * 2 ^ (-1074 : ℤ))) (hQ : 1 ≤ Q) (hQ2 : Q < 2 ^ 53)
    (hz1 : (Q : ℝ) * 2 ^ (-1074 : ℤ) ≤ z) (hz2 : z < ((Q : ℝ) + 1) * 2 ^ (-1074 : ℤ))
    (hzB : abs (z - |Y|) ≤ B) (hsg : s = true ↔ Y < 0)
    (hfar : ∀ w : Binary64, Fin64 w → B < abs (val w - |Y|)) : TruncOK c Y := by
  have hg := two_zpow_pos (-1074)
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hT0 : 0 < (Q : ℝ) * 2 ^ (-1074 : ℤ) := by positivity
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hzB
  have hzB' := abs_le.1 hzB
  have hcabs : |val c| = (Q : ℝ) * 2 ^ (-1074 : ℤ) := by
    rw [hv, abs_mul, abs_of_pos hT0]; split_ifs <;> simp
  -- `Q·2^-1074` lies below `|Y|`
  have hlt : |val c| < |Y| := by
    by_contra hc; rw [not_lt] at hc
    have := hfar _ (abs_fin fc)
    rw [val_abs fc, abs_of_nonneg (by linarith only [hc])] at this
    rw [hcabs] at this hc
    linarith only [this, hz1, hzB'.2]
  -- `(Q + 1)·2^-1074`, a binary64, lies above `|Y|`
  have hwq : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (Q + 1) : Binary64) = Q + 1 :=
    toNatBits_ofNatBits_lt _ (by omega)
  obtain ⟨fq, vq⟩ := small_word (ExecFloat.Binary.ofNatBits (Q + 1) : Binary64) (by rw [hwq]; omega)
  rw [hwq, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)] at vq
  push_cast at vq
  have hup : |Y| < ((Q : ℝ) + 1) * 2 ^ (-1074 : ℤ) := by
    by_contra hc; rw [not_lt] at hc
    have := hfar _ fq
    rw [vq, abs_of_nonpos (by linarith only [hc])] at this
    linarith only [this, hz2, hzB'.1]
  have hY0 : 0 < |Y| := lt_of_le_of_lt (abs_nonneg _) hlt
  refine ⟨fc, ?_, hlt, fun w hw hcw => ?_, fun w hw e => ?_⟩
  · rcases Bool.eq_false_or_eq_true s with hs | hs
    · have hY : Y < 0 := hsg.1 hs
      rw [hv, hs]; simp only [↓reduceIte]; nlinarith only [hT0, hY]
    · have hY : 0 < Y := by
        rcases lt_trichotomy Y 0 with h | h | h
        · simp [hsg.2 h] at hs
        · rw [h, abs_zero] at hY0; exact absurd hY0 (lt_irrefl 0)
        · exact h
      rw [hv, hs]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; positivity
  · -- `|w|` is a multiple of `2^-1074` above `Q·2^-1074`
    obtain ⟨n, hn⟩ := Mathri.Exp2.roundAt_mul_of_step (y := val (ExecFloat.Binary.abs w))
      (e := -1074) le_rfl (Or.inl rfl)
    rw [roundAt_of_onGrid (onGrid_val (abs_fin hw)), val_abs hw] at hn
    rw [hcabs, hn] at hcw
    have hnQ : (Q : ℝ) < n := lt_of_mul_lt_mul_right hcw hg.le
    have hnQ' : (Q : ℤ) + 1 ≤ n := by
      have : (Q : ℤ) < n := by exact_mod_cast hnQ
      omega
    have hnQ'' : ((Q : ℝ) + 1) ≤ n := by exact_mod_cast hnQ'
    rw [hn]
    nlinarith only [hup, hnQ'', hg]
  · have := hfar _ (abs_fin hw)
    rw [val_abs hw, e, sub_self, abs_zero] at this
    exact absurd this (not_lt.2 hB0)

/-! ## Around zero -/

set_option maxRecDepth 10000 in
/-- **`[+0, 2^-1074]`** encloses strictly what lies strictly between its ends. -/
theorem enclX_zero_pos {v : ℝ} (h0 : 0 < v) (h1 : v < 2 ^ (-1074 : ℤ)) :
    EnclX (ExecFloat.Binary.ofNatBits 0) (ExecFloat.Binary.ofNatBits 1) v := by
  obtain ⟨f0, v0⟩ := val_sub_word (n := 0) (by norm_num)
  obtain ⟨f1, v1⟩ := val_sub_word (n := 1) (by norm_num)
  simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul] at v0 v1
  refine enclX_tiny ⟨.inr ⟨f0, by rw [v0]; exact h0.le⟩, .inr ⟨f1, by rw [v1]; exact h1.le⟩,
    fun z hz l g => ?_⟩ h0 h1 (by decide)
  rcases l with l | ⟨-, l⟩
  · exact absurd l (by decide)
  rcases g with g | ⟨-, g⟩
  · exact absurd g (by decide)
  rw [v0] at l
  rw [v1] at g
  have := abs_ge_of_grid (onGrid_val hz) l.ne'
  rw [abs_of_pos l] at this
  linarith only [this, g]

set_option maxRecDepth 10000 in
/-- **`[-2^-1074, -0]`** encloses strictly what lies strictly between its ends. -/
theorem enclX_zero_neg {v : ℝ} (h0 : v < 0) (h1 : -2 ^ (-1074 : ℤ) < v) :
    EnclX (ExecFloat.Binary.ofNatBits (1 + 2 ^ 63))
      (ExecFloat.Binary.ofNatBits (0 + 2 ^ 63)) v := by
  have hE := (enclX_zero_pos (v := -v) (by linarith only [h0]) (by linarith only [h1])).1
  have h := encl_neg_word (a := 0) (b := 1) (by norm_num) (by norm_num) hE
  refine enclX_of h (fun z hz e => ?_) (fun hv => absurd hv (not_lt.2 h0.le))
    (fun _ _ _ => by decide)
  have := abs_ge_of_grid (onGrid_val hz) (by rw [e]; exact h0.ne)
  rw [e, abs_of_neg h0] at this
  linarith only [this, h1]

/-! ## The ends of the range -/

/-- **The largest finite binary64** truncates strictly what lies above it. -/
theorem maxZ_truncOK {v : ℝ} (hv : 9007199254740991 * 2 ^ 971 < v) :
    TruncOK (ExecFloat.Binary.ofNatBits Mathri.F64.wMaxF : Binary64) v := by
  rcases le_or_gt (2 ^ 1024) v with h | h
  · exact Mathri.Sinh.maxF_truncOK h
  · obtain ⟨fc, -, -, habove, -⟩ := Mathri.Sinh.maxF_truncOK (v := 2 ^ 1024) le_rfl
    have o := of_decodes (w := Mathri.F64.wMaxF) (q := 9007199254740991 * 2 ^ 971)
      (by decide +kernel)
    have vc : val (ExecFloat.Binary.ofNatBits Mathri.F64.wMaxF : Binary64) =
        9007199254740991 * 2 ^ 971 := by rw [o.2]; norm_num
    have hv0 : 0 < v := lt_trans (by positivity) hv
    have h2 : (0 : ℝ) < 2 ^ 1024 := by positivity
    refine ⟨fc, by rw [vc]; positivity, by
      rw [vc, abs_of_pos (by positivity), abs_of_pos hv0]; exact hv, fun w hw hcw => ?_,
      fun w hw e => ?_⟩
    · have := habove w hw hcw
      rw [abs_of_pos h2] at this
      rw [abs_of_pos hv0]
      linarith only [this, h]
    · have := habove w hw (by rw [e, vc, abs_of_pos (by positivity), abs_of_pos hv0]; exact hv)
      rw [e, abs_of_pos hv0, abs_of_pos h2] at this
      linarith only [this, h]

set_option maxRecDepth 10000 in
/-- **`-1 + 2^-53`** truncates strictly what lies strictly between `-1` and it. -/
theorem m1Z_truncOK {v : ℝ} (h1 : -1 < v) (h2 : v < -1 + 1 / 2 ^ 53) :
    TruncOK (ExecFloat.Binary.ofNatBits Mathri.Expm1.wM1Z : Binary64) v := by
  have hadj : adjW 0xbff0000000000000 0xbfefffffffffffff = true := by decide
  have o1 := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  have o2 := of_decodes (w := 0xbfefffffffffffff) (q := -(1 - 1 / 2 ^ 53)) (by decide +kernel)
  exact truncOK_of_adjW hadj (v := v) (by rw [o1.2]; push_cast; exact h1)
    (by rw [o2.2]; push_cast; linarith only [h2])

end Mathri.Exp2m1
