/-
**The small accurate path of the binary64 `log2p1_cr` rounds right** (`lpAccS_spec`, axiom
`Mathri.TMD.log2p1_tmd`), for `0 < |x| < 2^-8`:

* subnormal `x` (`lpSub_spec`): `m·Cs/2^128·2^-1074` is within `2^-124·|y|` below `|y|`,
  `y = log2(1 + x)`, so rounding it half up on the subnormal grid gives `RN(|y|)`
  (`Mathri.Exp2.rn_of_halfUp`);
* normal `x` (`lpH_err`): `2^129·x·H` is within `2^133·|x|` of `2^256·y`: by log2's `l64M_spec`
  on `w = x` when `a = |x|·2^128` is exact (`|x| ≥ 2^-76`), and below on `w = ±a/2^128`, which
  moves `log2(1 + w)/w` by at most `2^-128`; then `c64Bits` with the exponent raised by `E - 979`
  (`c64BitsSh_spec`) rounds a value within `2^-123·|x|` of `y`.
-/
module

public import Mathri.Log2p1.F64.CR.Acc
public import Mathri.Log2p1.F64.CR.TMD
public import Mathri.Log2.F64.CR.AccKernel
public import Mathri.F64.FixOut
import Mathri.Exp2.F64.CR.AccOut
import Mathri.Log2p1.F64.Consts
import Mathri.Log2p1.Real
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

/-! ## The output with a shifted exponent -/

/-- `c64Bits` with the exponent field raised by `E - 979`: the word of
`±RN(N/2^224·2^(E - 979))`. -/
theorem c64BitsSh_spec {N E : ℕ} (hlo : 2 ^ 180 ≤ N) (hhi : N < 2 ^ 225) (hE : 1 ≤ E)
    (hE2 : E ≤ 1014) (s : Bool) :
    Fin64 (ExecFloat.Binary.ofNatBits (c64Bits N s + E * 2 ^ 52 - 979 * 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (c64Bits N s + E * 2 ^ 52 - 979 * 2 ^ 52) : Binary64) =
        (if s then -1 else 1) * Model.roundAt fmt ((N : ℝ) / 2 ^ 224 * 2 ^ ((E : ℤ) - 979)) := by
  have hN0 : N ≠ 0 := by positivity
  set L := N.log2 with hL
  have hL1 : 180 ≤ L := (Nat.le_log2 hN0).2 hlo
  have hL2 : L < 225 := (Nat.log2_lt hN0).2 hhi
  have hH : roundShiftRightEven (shiftRightJam N (L - 63)) 11 =
      Model.roundMantissaToLeadingBitEven N 52 := by
    rw [show 11 = (L - 52) - (L - 63) by omega, roundShiftRightEven_shiftRightJam _ _ _ (by omega),
      Model.roundMantissaToLeadingBitEven]
    simp only [show (52 ≤ N.log2) = True from eq_true (by omega), ite_true]
    rfl
  set H := Model.roundMantissaToLeadingBitEven N 52 with hHdef
  have hH1 : 2 ^ 52 ≤ H := by
    have := Model.pow2_le_roundMantissaToLeadingBitEven N 52 hN0; simpa [Model.pow2] using this
  have hH2 : H ≤ 2 ^ 53 := by
    have := Model.roundMantissaToLeadingBitEven_le_pow2_succ N 52; simpa [Model.pow2] using this
  have hsc : Model.roundAt fmt ((N : ℝ) / 2 ^ 224 * 2 ^ ((E : ℤ) - 979)) =
      Model.roundAt fmt ((N : ℝ) / 2 ^ 224) * 2 ^ ((E : ℤ) - 979) := by
    have hN : (2 : ℝ) ^ 180 ≤ N := by exact_mod_cast hlo
    have hv : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(N : ℝ) / 2 ^ 224| := by
      rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
      have : (2 : ℝ) ^ (-1022 : ℤ) * 2 ^ 224 ≤ 2 ^ 180 := by norm_num
      linarith only [this, hN]
    refine roundAt_mul_two_zpow _ hv ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((E : ℤ) - 979)),
      abs_of_nonneg (by positivity)]
    have hE' : (2 : ℝ) ^ (-978 : ℤ) ≤ 2 ^ ((E : ℤ) - 979) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 180 / 2 ^ 224 * 2 ^ (-978 : ℤ) := by norm_num
    rw [h1]
    exact mul_le_mul (div_le_div_of_nonneg_right hN (by positivity)) hE' (by positivity)
      (by positivity)
  rw [hsc, c64_round_fixed, ← hL]
  unfold c64Bits
  rw [← hL, hH]
  rcases Nat.lt_or_ge H (2 ^ 53) with h | h
  · obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 799 + E - 979) (H - 2 ^ 52) (by omega)
      (by omega) (by omega)
    rw [show (if s then 2 ^ 63 else 0) + (L + 798) * 2 ^ 52 + H + E * 2 ^ 52 - 979 * 2 ^ 52 =
      (if s then 2 ^ 63 else 0) + (L + 799 + E - 979) * 2 ^ 52 + (H - 2 ^ 52) by split <;> omega]
    refine ⟨hf, ?_⟩
    have he : ((L + 799 + E - 979 : ℕ) : ℤ) - 1075 = ((L : ℤ) - 276) + ((E : ℤ) - 979) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hv, show 2 ^ 52 + (H - 2 ^ 52) = H by omega, mul_assoc, he, zpow_add₀ (by norm_num)]
    ring
  · have hH53 : H = 2 ^ 53 := by omega
    obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 800 + E - 979) 0 (by omega) (by omega)
      (by norm_num)
    rw [show (if s then 2 ^ 63 else 0) + (L + 798) * 2 ^ 52 + H + E * 2 ^ 52 - 979 * 2 ^ 52 =
      (if s then 2 ^ 63 else 0) + (L + 800 + E - 979) * 2 ^ 52 + 0 by split <;> omega]
    refine ⟨hf, ?_⟩
    have he : ((L + 800 + E - 979 : ℕ) : ℤ) - 1075 = ((L : ℤ) - 276) + 1 + ((E : ℤ) - 979) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hv, ← hHdef, hH53, mul_assoc, he, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
    rw [show ((2 ^ 52 + 0 : ℕ) : ℝ) = 2 ^ 52 by norm_num, show ((2 ^ 53 : ℕ) : ℝ) = 2 ^ 53 by norm_num]
    ring

/-! ## Facts about `log(1 + x)` -/

/-- `|log2(1 + x)|` against `|x|`, for `|x| ≤ 2^-8`. -/
theorem lp_abs_bounds {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 8) :
    |x| * (1442 / 1000) * (1 - |x|) ≤ |log2p1R x| ∧ |log2p1R x| ≤ |x| * (1443 / 1000) * (1 + 2 * |x|) := by
  obtain ⟨-, -, -, -, -, -, -, -, k1, k2⟩ := kConsts
  have ha := abs_nonneg x
  have hx1 : -1 < x := by have := abs_le.1 hx; linarith only [this.1]
  have h1 := abs_log_one_add_ge hx1
  have h2 := abs_log_one_add_le (w := x) (by linarith only [hx])
  rw [lp_eq, abs_mul, abs_of_pos (by linarith only [k1] : (0 : ℝ) < iL2)]
  have l1 : |x| * (1 - |x|) ≤ |x| / (1 + |x|) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [ha, sq_nonneg x, pow_nonneg ha 3]
  have l2 : |x| / (1 - |x|) ≤ |x| * (1 + 2 * |x|) := by
    rw [div_le_iff₀ (by linarith only [hx])]; nlinarith only [ha, hx, mul_nonneg ha ha]
  have hL0 : 0 ≤ |Real.log (1 + x)| := abs_nonneg _
  constructor
  · have := mul_le_mul (l1.trans h1) k1 (by positivity) hL0
    linarith only [this]
  · have := mul_le_mul (h2.trans l2) k2 (by linarith only [k1]) (by positivity)
    linarith only [this]

/-! ## The subnormal inputs -/

/-- `RN(-v) = -RN(v)`, from the axiom's form at `-v`. -/
private theorem tmd_abs {y B : ℝ} (h : Model.roundAt fmt (y - B) = Model.roundAt fmt (y + B)) :
    Model.roundAt fmt (|y| - B) = Model.roundAt fmt (|y| + B) := by
  rcases abs_cases y with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e]; exact h
  · rw [e, show -y - B = -(y + B) by ring, show -y + B = -(y - B) by ring,
      Model.roundAt_neg_nearest, Model.roundAt_neg_nearest, h]

/-- **The subnormal inputs.** -/
theorem lpSub_spec {C1 : ℕ} (hC : |(C1 : ℝ) - 2 ^ 127 / (((1 : ℕ) : ℝ) * Real.log 2)| ≤ 1) {x : Binary64}
    (hx : Fin64 x) (hE : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 0)
    (h0 : val x ≠ 0) :
    Fin64 (ExecFloat.Binary.ofNatBits (lpSub C1 (ExecFloat.Binary.toNatBits x % 2 ^ 52)
        (ExecFloat.Binary.toNatBits x / 2 ^ 63)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (lpSub C1 (ExecFloat.Binary.toNatBits x % 2 ^ 52)
        (ExecFloat.Binary.toNatBits x / 2 ^ 63)) : Binary64) =
        Model.roundAt fmt (log2p1R (val x)) := by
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
  -- the rounding
  have htmd := tmd_abs (Mathri.TMD.log2p1_tmd x hx hx1')
  unfold Mathri.TMD.log2p1B at htmd
  rw [← hyd, ← hsy, show sy / 2 ^ 118 = sy / 2 ^ 118 from rfl] at htmd
  set Q := (N + 2 ^ (128 - 1)) / 2 ^ 128 with hQd
  have hQ53 : Q ≤ 2 ^ 53 := by
    rw [hQd, Nat.div_le_iff_le_mul_add_pred (by positivity)]
    have hCs' : Cs ≤ 2 ^ 129 := by
      have : (Cs : ℝ) ≤ 2 ^ 129 := by
        have := hcs1; rw [div_le_iff₀ (by positivity)] at this; nlinarith only [this, k2]
      exact_mod_cast this
    have : N ≤ 2 ^ 52 * 2 ^ 129 := Nat.mul_le_mul hm52.le hCs'
    omega
  have hrn := rn_of_halfUp (s := sy) (N := N) (k := 128) (Q := Q) (e := -1074) hy0 (by norm_num)
    hz1 hz2 rfl hQ53 le_rfl (Or.inl rfl) (by
      have : sy < 1 / 2 ^ 1020 := by nlinarith only [u2, haS, k2, hsmall, ha0]
      calc sy < 1 / 2 ^ 1020 := this
        _ = 2 ^ ((-1074 : ℤ) + 54) := by norm_num) (by
      rw [show sy - sy / 2 ^ 118 = sy - sy / 2 ^ 118 from rfl]; exact htmd)
  -- the word
  have hsb : w / 2 ^ 63 = 0 ∨ w / 2 ^ 63 = 1 := by omega
  have hword : lpSub C1 m (w / 2 ^ 63) = (if w / 2 ^ 63 = 1 then 2 ^ 63 else 0) + 0 * 2 ^ 52 + Q := by
    have e : lpSub C1 m (w / 2 ^ 63) = Q + w / 2 ^ 63 * 2 ^ 63 := rfl
    rw [e]; rcases hsb with h | h <;> rw [h] <;> norm_num; ring
  rw [hword]
  obtain ⟨hf, hval⟩ := val_ofNatBits_grid (decide (w / 2 ^ 63 = 1)) 0 Q hQ53 (by norm_num)
    (Or.inl rfl)
  simp only [decide_eq_true_eq] at hf hval
  refine ⟨hf, ?_⟩
  rw [hval]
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
  rcases hsb with h | h
  · have hyp : 0 ≤ y := by by_contra hc; exact absurd (hyx.1 (not_le.1 hc)) (by omega)
    rw [hsy, abs_of_nonneg hyp] at hrn
    rw [ite_eq_right (by omega), hrn, show ((0 : ℕ) : ℤ) - 1074 = -1074 by norm_num]; ring
  · have hyn : y < 0 := hyx.2 h
    rw [hsy, abs_of_neg hyn, Model.roundAt_neg_nearest] at hrn
    rw [ite_eq_left h, show ((0 : ℕ) : ℤ) - 1074 = -1074 by norm_num]; linarith only [hrn]

/-! ## The normal inputs -/

/-- Horner at `a = 0` is the first coefficient. -/
theorem l64Hor_zero (neg : Bool) : ∀ (c : ℕ) (cs : List ℕ), l64Hor neg 0 (c :: cs) = c
  | _, [] => rfl
  | c, c' :: cs => by cases neg <;> simp [l64Hor, a64Mul]

/-- `log(1 + v) - v` for `|v| ≤ 2^-76`: within `v²`. -/
private theorem log_sub_self {v : ℝ} (hv : |v| ≤ 1 / 2 ^ 76) :
    |Real.log (1 + v) - (v - v ^ 2 / 2)| ≤ |v| ^ 3 / 2 := by
  have h0 := abs_nonneg v
  refine (log_one_add_taylor2 (by linarith only [hv])).trans ?_
  have hd : (1 : ℝ) / 2 ≤ 1 - |v| := by linarith only [hv]
  have h4 : |v| ^ 4 / (1 - |v|) ≤ 2 * |v| ^ 4 := by
    rw [div_le_iff₀ (by linarith only [hd])]; nlinarith only [hd, pow_nonneg h0 4]
  have h5 : |v| ^ 4 ≤ |v| ^ 3 * (1 / 2 ^ 76) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hv (pow_nonneg h0 3)
  nlinarith only [h4, h5, pow_nonneg h0 3]

set_option maxHeartbeats 1000000 in
/-- **Horner on `a = ⌊|x|·2^128⌋`**: `2^129·x·H` within `2^133·|x|` of `2^256·log2(1 + x)`. -/
theorem lpH_err {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true) {x : ℝ}
    (hx : |x| ≤ 1 / 2 ^ 8) {a : ℕ} (ha1 : (a : ℝ) ≤ |x| * 2 ^ 128) (ha2 : |x| * 2 ^ 128 < a + 1)
    (hex : 1 / 2 ^ 76 ≤ |x| → (a : ℝ) = |x| * 2 ^ 128) (neg : Bool) (hneg : neg = true ↔ x < 0) :
    |2 ^ 129 * x * (l64Hor neg a D.C : ℝ) - 2 ^ 256 * log2p1R x| ≤ |x| * 2 ^ 133 := by
  obtain ⟨-, -, -, -, -, -, -, -, k1, k2⟩ := kConsts
  have hx0 := abs_nonneg x
  set H := l64Hor neg a D.C with hHd
  have hsgn : ∀ v : ℝ, (neg = true ↔ v < 0) → (a : ℝ) = |v| * 2 ^ 128 →
      (if neg then -((2 * (a * H) : ℕ) : ℝ) else ((2 * (a * H) : ℕ) : ℝ)) = 2 ^ 129 * v * H := by
    intro v hv ha
    push_cast; rw [ha]
    cases neg
    · have : 0 ≤ v := not_lt.1 (fun h => absurd (hv.2 h) (by simp))
      simp only [Bool.false_eq_true, ite_false]; rw [abs_of_nonneg this]; ring
    · have : v < 0 := hv.1 rfl
      simp only [ite_true]; rw [abs_of_neg this]; ring
  by_cases hbig : 1 / 2 ^ 76 ≤ |x|
  · have hM := l64M_spec hD (w := x) (by linarith only [hx]) (hex hbig) neg hneg
    rw [hsgn x hneg (hex hbig)] at hM
    unfold log2p1R
    linarith only [hM, show |x| * 2 ^ 132 ≤ |x| * 2 ^ 133 from
      mul_le_mul_of_nonneg_left (by norm_num) hx0]
  push Not at hbig
  have hT := log_sub_self (v := x) hbig.le
  have hY : 2 ^ 256 * log2p1R x = 2 ^ 256 * iL2 * Real.log (1 + x) := by rw [lp_eq]; ring
  rw [hY]
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · -- `a = 0`: `H = C₁`
    obtain ⟨-, -, -, hCl, -, hC, -⟩ := L64AccOK_spec hD
    have hC1 := l64CoefOK_spec (by norm_num) (hC 0 (by norm_num))
    obtain ⟨c, cs, hcs⟩ : ∃ c cs, D.C = c :: cs := by
      cases h : D.C with
      | nil => rw [h] at hCl; simp at hCl
      | cons c cs => exact ⟨c, cs, rfl⟩
    rw [hcs, List.getD_cons_zero] at hC1
    rw [ha0, hcs, l64Hor_zero] at hHd
    rw [hHd]
    have hiL : 2 ^ 127 / (((0 + 1 : ℕ) : ℝ) * Real.log 2) = 2 ^ 127 * iL2 := by
      unfold iL2; push_cast; ring
    rw [hiL] at hC1
    have hxs : |x| < 1 / 2 ^ 128 := by
      rw [ha0, Nat.cast_zero, zero_add] at ha2
      rw [lt_div_iff₀ (by positivity)]; linarith only [ha2]
    have e : 2 ^ 129 * x * (c : ℝ) - 2 ^ 256 * iL2 * Real.log (1 + x) =
        2 ^ 129 * x * ((c : ℝ) - 2 ^ 127 * iL2) -
          2 ^ 256 * iL2 * (Real.log (1 + x) - (x - x ^ 2 / 2)) + 2 ^ 255 * iL2 * x ^ 2 := by ring
    rw [e]
    have t1 : |2 ^ 129 * x * ((c : ℝ) - 2 ^ 127 * iL2)| ≤ |x| * 2 ^ 129 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 129)]
      nlinarith only [hC1, hx0]
    have hx2 : x ^ 2 ≤ |x| * (1 / 2 ^ 128) := by
      rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_left hxs.le hx0
    have hx3 : |x| ^ 3 ≤ |x| * (1 / 2 ^ 128) := by
      have : |x| ^ 2 ≤ 1 := by nlinarith only [hxs, hx0]
      nlinarith only [this, hx0, hxs]
    have t2 : |2 ^ 256 * iL2 * (Real.log (1 + x) - (x - x ^ 2 / 2))| ≤ 2 ^ 256 * iL2 * (|x| ^ 3 / 2) := by
      rw [abs_mul, abs_of_pos (by nlinarith only [k1] : (0 : ℝ) < 2 ^ 256 * iL2)]
      exact mul_le_mul_of_nonneg_left hT (by nlinarith only [k1])
    have t3 : |2 ^ 255 * iL2 * x ^ 2| ≤ 2 ^ 255 * iL2 * (|x| * (1 / 2 ^ 128)) := by
      rw [abs_mul, abs_of_pos (by nlinarith only [k1] : (0 : ℝ) < 2 ^ 255 * iL2),
        abs_of_nonneg (sq_nonneg x)]
      exact mul_le_mul_of_nonneg_left hx2 (by nlinarith only [k1])
    have s1 := abs_add_le (2 ^ 129 * x * ((c : ℝ) - 2 ^ 127 * iL2) -
      2 ^ 256 * iL2 * (Real.log (1 + x) - (x - x ^ 2 / 2))) (2 ^ 255 * iL2 * x ^ 2)
    have s2 := abs_sub (2 ^ 129 * x * ((c : ℝ) - 2 ^ 127 * iL2))
      (2 ^ 256 * iL2 * (Real.log (1 + x) - (x - x ^ 2 / 2)))
    have hP : (0 : ℝ) ≤ 2 ^ 255 * iL2 := by nlinarith only [k1]
    have s3 := mul_le_mul_of_nonneg_left hx3 hP
    have s6 := mul_le_mul_of_nonneg_right k2 hx0
    calc _ ≤ |2 ^ 129 * x * ((c : ℝ) - 2 ^ 127 * iL2)| +
          |2 ^ 256 * iL2 * (Real.log (1 + x) - (x - x ^ 2 / 2))| + |2 ^ 255 * iL2 * x ^ 2| := by
          linarith only [s1, s2]
      _ ≤ |x| * 2 ^ 129 + 2 ^ 255 * iL2 * |x| ^ 3 + 2 ^ 255 * iL2 * (|x| * (1 / 2 ^ 128)) := by
          have e2 : 2 ^ 256 * iL2 * (|x| ^ 3 / 2) = 2 ^ 255 * iL2 * |x| ^ 3 := by ring
          exact add_le_add (add_le_add t1 (t2.trans_eq e2)) t3
      _ ≤ |x| * 2 ^ 129 + 2 ^ 127 * (iL2 * |x|) + 2 ^ 127 * (iL2 * |x|) := by
          have e3 : 2 ^ 255 * iL2 * (|x| * (1 / 2 ^ 128)) = 2 ^ 127 * (iL2 * |x|) := by ring
          linarith only [s3, e3]
      _ ≤ |x| * 2 ^ 133 := by linarith only [s6, hx0]
  · -- `a ≥ 1`: log2's polynomial at `v = ±a/2^128`
    set v : ℝ := (if neg then -1 else 1) * ((a : ℝ) / 2 ^ 128) with hvd
    have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha0
    have hva : |v| = (a : ℝ) / 2 ^ 128 := by
      rw [hvd, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) / 2 ^ 128)]
      split_ifs <;> simp
    have hvneg : neg = true ↔ v < 0 := by
      rw [hvd]; cases neg
      · simp only [Bool.false_eq_true, ite_false, one_mul, false_iff, not_lt]; positivity
      · simp only [ite_true, neg_one_mul, true_iff, neg_lt_zero]; positivity
    have hvx : |v| ≤ |x| := by rw [hva, div_le_iff₀ (by positivity)]; exact ha1
    have hvx2 : |x| - |v| < 1 / 2 ^ 128 := by
      rw [hva]; rw [lt_div_iff₀ (by positivity)] at *
      have : (|x| - (a : ℝ) / 2 ^ 128) * 2 ^ 128 = |x| * 2 ^ 128 - a := by field_simp
      rw [this]; linarith only [ha2]
    have hv0 : v ≠ 0 := by
      intro h; rw [h, abs_zero] at hva
      have : (a : ℝ) / 2 ^ 128 > 0 := by positivity
      linarith only [this, hva]
    -- `x - v`: same sign, `|x - v| < 2^-128`
    have hxv : |x - v| ≤ 1 / 2 ^ 128 := by
      cases neg
      · have hv1 : v = |v| := by
          rw [abs_of_nonneg]; rw [hvd]; simp only [Bool.false_eq_true, ite_false, one_mul]; positivity
        have hxp : 0 ≤ x := not_lt.1 (fun h => absurd (hneg.2 h) (by simp))
        rw [abs_of_nonneg hxp] at hvx hvx2
        rw [hv1, abs_le]; constructor <;> linarith only [hvx, hvx2, abs_nonneg v]
      · have hv1 : v = -|v| := by
          rw [abs_of_nonpos, neg_neg]; rw [hvd]; simp only [ite_true, neg_one_mul, neg_nonpos]; positivity
        have hxn : x < 0 := hneg.1 rfl
        rw [abs_of_neg hxn] at hvx hvx2
        rw [hv1, abs_le]; constructor <;> linarith only [hvx, hvx2, abs_nonneg v]
    have hv76 : |v| ≤ 1 / 2 ^ 76 := hvx.trans hbig.le
    have hM := l64M_spec hD (w := v) (by linarith only [hv76]) (by rw [hva]; field_simp) neg hvneg
    rw [hsgn v hvneg (by rw [hva]; field_simp), Mathri.Real.logb2_eq] at hM
    have hTv := log_sub_self (v := v) hv76
    set r1 := Real.log (1 + v) - (v - v ^ 2 / 2) with hr1
    set r2 := Real.log (1 + x) - (x - x ^ 2 / 2) with hr2
    have e : 2 ^ 129 * x * (H : ℝ) - 2 ^ 256 * iL2 * Real.log (1 + x) =
        x / v * (2 ^ 129 * v * H - 2 ^ 256 * (Real.log (1 + v) / Real.log 2)) +
          2 ^ 256 * iL2 * (x * (x - v) / 2 + x * (r1 / v) - r2) := by
      rw [hr1, hr2]; unfold iL2; field_simp; ring
    rw [e]
    have hxv1 : |x / v| ≤ |x| / |v| := by rw [abs_div]
    have hvp : 0 < |v| := abs_pos.2 hv0
    have t1 : |x / v * (2 ^ 129 * v * H - 2 ^ 256 * (Real.log (1 + v) / Real.log 2))| ≤ |x| * 2 ^ 132 := by
      rw [abs_mul, abs_div]
      calc |x| / |v| * |2 ^ 129 * v * H - 2 ^ 256 * (Real.log (1 + v) / Real.log 2)|
          ≤ |x| / |v| * (|v| * 2 ^ 132) := mul_le_mul_of_nonneg_left hM (by positivity)
        _ = |x| * 2 ^ 132 := by field_simp
    have hr1v : |r1 / v| ≤ |v| ^ 2 / 2 := by
      rw [abs_div, div_le_iff₀ hvp]; nlinarith only [hTv, hvp]
    have hv2 : |v| ^ 2 ≤ 1 / 2 ^ 152 := by
      have := pow_le_pow_left₀ (abs_nonneg v) hv76 2; linarith only [this]
    have hx2 : |x| ^ 2 ≤ 1 / 2 ^ 152 := by
      have := pow_le_pow_left₀ hx0 hbig.le 2; linarith only [this]
    have u1 : |x * (x - v) / 2| ≤ |x| * (1 / 2 ^ 129) := by
      rw [abs_div, abs_mul, abs_two]; nlinarith only [hxv, hx0]
    have u2 : |x * (r1 / v)| ≤ |x| * (1 / 2 ^ 153) := by
      rw [abs_mul]; nlinarith only [hr1v, hv2, hx0, abs_nonneg (r1 / v)]
    have u3 : |r2| ≤ |x| * (1 / 2 ^ 153) := by
      have : |x| ^ 3 = |x| * |x| ^ 2 := by ring
      nlinarith only [hT, hx2, hx0, this]
    have u4 : |x * (x - v) / 2 + x * (r1 / v) - r2| ≤ |x| * (1 / 2 ^ 129 + 1 / 2 ^ 152) := by
      have s1 := abs_add_le (x * (x - v) / 2) (x * (r1 / v))
      have s2 := abs_sub (x * (x - v) / 2 + x * (r1 / v)) r2
      have s3 : |x| * (1 / 2 ^ 153) + |x| * (1 / 2 ^ 153) = |x| * (1 / 2 ^ 152) := by ring
      linarith only [u1, u2, u3, s1, s2, s3]
    have t2 : |2 ^ 256 * iL2 * (x * (x - v) / 2 + x * (r1 / v) - r2)| ≤
        2 ^ 256 * iL2 * (|x| * (1 / 2 ^ 129 + 1 / 2 ^ 152)) := by
      rw [abs_mul, abs_of_pos (by nlinarith only [k1] : (0 : ℝ) < 2 ^ 256 * iL2)]
      exact mul_le_mul_of_nonneg_left u4 (by nlinarith only [k1])
    have := abs_add_le (x / v * (2 ^ 129 * v * H - 2 ^ 256 * (Real.log (1 + v) / Real.log 2)))
      (2 ^ 256 * iL2 * (x * (x - v) / 2 + x * (r1 / v) - r2))
    nlinarith only [t1, t2, this, k2, hx0]

/-- `±RN(u) = RN(±u)`. -/
theorem roundAt_sgn' (s : Bool) (u : ℝ) :
    (if s then -1 else 1) * Model.roundAt fmt u = Model.roundAt fmt ((if s then -1 else 1) * u) := by
  cases s
  · simp
  · simp only [ite_true, neg_one_mul, Model.roundAt_neg_nearest]

set_option maxHeartbeats 1000000 in
/-- **The normal inputs**, `2^-1022 ≤ |x| < 2^-8`. -/
theorem lpNorm_full {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true) {x : Binary64}
    (hx : Fin64 x) (hE : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≠ 0)
    (h8 : |val x| < 1 / 2 ^ 8) :
    (ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≤ 1014 ∧
      lpA (2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52) (ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048)
        ≤ 2 ^ 120 ∧
      2 ^ 180 ≤ 2 * ((2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52) *
        l64Hor (decide (ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1))
          (lpA (2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52) (ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048))
          D.C) ∧
      2 * ((2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52) *
        l64Hor (decide (ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1))
          (lpA (2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52) (ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048))
          D.C) < 2 ^ 225) ∧
    Fin64 (ExecFloat.Binary.ofNatBits (lpAccS D.C (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (lpAccS D.C (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (log2p1R (val x)) := by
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
    · rw [ite_eq_left h, decide_eq_false (by omega)]; simp
    · rw [ite_eq_right h, decide_eq_true (by omega)]; simp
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
        rw [had, lpA, ite_eq_left hb]; push_cast
        rw [show ((E : ℤ) - 947) = ((E - 947 : ℕ) : ℤ) by omega, zpow_natCast]
      exact ⟨e.le, by rw [e]; linarith only, fun _ => e⟩
    · have hd : (a : ℝ) = ((mx / 2 ^ (947 - E) : ℕ) : ℝ) := by rw [had, lpA, ite_eq_right hb]
      have e : (mx : ℝ) * 2 ^ ((E : ℤ) - 947) = (mx : ℝ) / 2 ^ (947 - E) := by
        rw [show ((E : ℤ) - 947) = -((947 - E : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]; ring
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
  -- the word
  have hword : lpAccS D.C w = c64Bits N sg + E * 2 ^ 52 - 979 * 2 ^ 52 := by
    unfold lpAccS; rw [ite_eq_right hE]
  rw [hword]
  have ha120 : a ≤ 2 ^ 120 := by
    have : (a : ℝ) ≤ 2 ^ 120 := by
      have := mul_lt_mul_of_pos_right h8 (by positivity : (0 : ℝ) < 2 ^ 128)
      have e : (1 : ℝ) / 2 ^ 8 * 2 ^ 128 = 2 ^ 120 := by norm_num
      linarith only [ha1, this, e]
    exact_mod_cast this
  obtain ⟨hf, hval⟩ := c64BitsSh_spec hN1 hN2 hE1 hE2 sg
  refine ⟨⟨hE2, ha120, hN1, hN2⟩, hf, ?_⟩
  rw [hval, roundAt_sgn', ← hVd]
  refine round_eq_of_tmd64 (by unfold Mathri.TMD.log2p1B; positivity)
    (Mathri.TMD.log2p1_tmd x hx (by have := abs_lt.1 h8; linarith only [this.1])) ?_
  unfold Mathri.TMD.log2p1B
  rw [← hyd]
  have : |val x| / 2 ^ 123 ≤ |y| / 2 ^ 118 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hy1, hx0]
  exact hVy.trans this

/-- **The small accurate path rounds right** on every finite nonzero `x` with `|x| < 2^-8`. -/
theorem lpAccS_spec {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true) {x : Binary64}
    (hx : Fin64 x) (h0 : val x ≠ 0) (h8 : |val x| < 1 / 2 ^ 8) :
    Fin64 (ExecFloat.Binary.ofNatBits (lpAccS D.C (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (lpAccS D.C (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (log2p1R (val x)) := by
  by_cases hE : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 0
  · obtain ⟨-, -, -, -, -, hC, -⟩ := L64AccOK_spec hD
    have hC1 := l64CoefOK_spec (by norm_num) (hC 0 (by norm_num))
    have e : lpAccS D.C (ExecFloat.Binary.toNatBits x) = lpSub (D.C.getD 0 0)
        (ExecFloat.Binary.toNatBits x % 2 ^ 52) (ExecFloat.Binary.toNatBits x / 2 ^ 63) := by
      unfold lpAccS; rw [ite_eq_left hE]
    rw [e]
    exact lpSub_spec (by simpa using hC1) hx hE h0
  · exact (lpNorm_full hD hx hE h8).2

end Mathri.Log2p1
