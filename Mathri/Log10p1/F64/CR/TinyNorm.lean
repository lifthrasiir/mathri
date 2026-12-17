/-
**The accurate path of the binary64 `log10p1_cr` for `3·2^-1022 ≤ |x| < 2^-53` rounds right**
(`lgpTNorm_spec`, axiom `Mathri.TMD.log10p1_tmd`): with `a = |x| = M·2^(E-1075)` and
`Y = |log10p1 x|·2^(1205-E) = c·M·2^130·(1 ∓ a/2 + a²/3 + O(a³))`, the integer `N = P + D2 ∓ D1`
is within `2^60` of `Y ≥ 2^180` (`lgpT_err`), and `c64Bits` with the exponent raised by `E - 981`
(`c64BitsSh981_spec`, after log2p1's `c64BitsSh_spec`) rounds `N·2^(E-1205)`.
-/
module

public import Mathri.Log10p1.F64.CR.Tiny
public import Mathri.Log10p1.F64.CR.TMD
import Mathri.Log10p1.F64.CR.TinySub
import Mathri.Log1p.Real
import Mathri.Log10p1.Real
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The output with a shifted exponent -/

/-- `c64Bits` with the exponent field raised by `E - 981`: the word of
`±RN(N/2^224·2^(E - 981))`. -/
theorem c64BitsSh981_spec {N E : ℕ} (hlo : 2 ^ 180 ≤ N) (hhi : N < 2 ^ 225) (hE : 3 ≤ E)
    (hE2 : E ≤ 1014) (s : Bool) :
    Fin64 (ExecFloat.Binary.ofNatBits (c64Bits N s + E * 2 ^ 52 - 981 * 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (c64Bits N s + E * 2 ^ 52 - 981 * 2 ^ 52) : Binary64) =
        (if s then -1 else 1) * Model.roundAt fmt ((N : ℝ) / 2 ^ 224 * 2 ^ ((E : ℤ) - 981)) := by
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
  have hsc : Model.roundAt fmt ((N : ℝ) / 2 ^ 224 * 2 ^ ((E : ℤ) - 981)) =
      Model.roundAt fmt ((N : ℝ) / 2 ^ 224) * 2 ^ ((E : ℤ) - 981) := by
    have hN : (2 : ℝ) ^ 180 ≤ N := by exact_mod_cast hlo
    have hv : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(N : ℝ) / 2 ^ 224| := by
      rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
      have : (2 : ℝ) ^ (-1022 : ℤ) * 2 ^ 224 ≤ 2 ^ 180 := by norm_num
      linarith only [this, hN]
    refine roundAt_mul_two_zpow _ hv ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((E : ℤ) - 981)),
      abs_of_nonneg (by positivity)]
    have hE' : (2 : ℝ) ^ (-978 : ℤ) ≤ 2 ^ ((E : ℤ) - 981) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 180 / 2 ^ 224 * 2 ^ (-978 : ℤ) := by norm_num
    rw [h1]
    exact mul_le_mul (div_le_div_of_nonneg_right hN (by positivity)) hE' (by positivity)
      (by positivity)
  rw [hsc, c64_round_fixed, ← hL]
  unfold c64Bits
  rw [← hL, hH]
  rcases Nat.lt_or_ge H (2 ^ 53) with h | h
  · obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 799 + E - 981) (H - 2 ^ 52) (by omega)
      (by omega) (by omega)
    rw [show (if s then 2 ^ 63 else 0) + (L + 798) * 2 ^ 52 + H + E * 2 ^ 52 - 981 * 2 ^ 52 =
      (if s then 2 ^ 63 else 0) + (L + 799 + E - 981) * 2 ^ 52 + (H - 2 ^ 52) by split <;> omega]
    refine ⟨hf, ?_⟩
    have he : ((L + 799 + E - 981 : ℕ) : ℤ) - 1075 = ((L : ℤ) - 276) + ((E : ℤ) - 981) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hv, show 2 ^ 52 + (H - 2 ^ 52) = H by omega, mul_assoc, he, zpow_add₀ (by norm_num)]
    ring
  · have hH53 : H = 2 ^ 53 := by omega
    obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 800 + E - 981) 0 (by omega) (by omega)
      (by norm_num)
    rw [show (if s then 2 ^ 63 else 0) + (L + 798) * 2 ^ 52 + H + E * 2 ^ 52 - 981 * 2 ^ 52 =
      (if s then 2 ^ 63 else 0) + (L + 800 + E - 981) * 2 ^ 52 + 0 by split <;> omega]
    refine ⟨hf, ?_⟩
    have he : ((L + 800 + E - 981 : ℕ) : ℤ) - 1075 = ((L : ℤ) - 276) + 1 + ((E : ℤ) - 981) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hv, ← hHdef, hH53, mul_assoc, he, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
    rw [show ((2 ^ 52 + 0 : ℕ) : ℝ) = 2 ^ 52 by norm_num, show ((2 ^ 53 : ℕ) : ℝ) = 2 ^ 53 by norm_num]
    ring


/-! ## The error -/

/-- `⌊X/2^k⌋` within one of `X/2^k`. -/
private theorem nat_div_near (X k : ℕ) : |((X / 2 ^ k : ℕ) : ℝ) - X / 2 ^ k| ≤ 1 := by
  have h1 : X / 2 ^ k * 2 ^ k ≤ X := Nat.div_mul_le_self _ _
  have h2 : X < X / 2 ^ k * 2 ^ k + 2 ^ k := Nat.lt_div_mul_add (by positivity)
  have h1' : ((X / 2 ^ k : ℕ) : ℝ) * 2 ^ k ≤ X := by exact_mod_cast h1
  have h2' : (X : ℝ) < ((X / 2 ^ k : ℕ) : ℝ) * 2 ^ k + 2 ^ k := by exact_mod_cast h2
  have a : ((X / 2 ^ k : ℕ) : ℝ) ≤ X / 2 ^ k := (le_div_iff₀ (by positivity)).2 h1'
  have b : (X : ℝ) / 2 ^ k < ((X / 2 ^ k : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (by positivity)]; linarith only [h2']
  rw [abs_le]; constructor <;> linarith only [a, b]

/-- **The error of `N`**, on reals: `N = M·Cp + D2 - σ·D1` within `2^60` of
`Y = c·(M·2^130·(1 - σa/2 + a²/3) + σe)`, and `Y ∈ [2^180 + 2^61, 2^184]`. -/
theorem lgpT_err {σ a c M Cp D1 D2 e : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha0 : 0 < a) (ha : a ≤ 1 / 2 ^ 53)
    (hc1 : 4342944819 / 10 ^ 10 < c) (hc2 : c < 4342944820 / 10 ^ 10) (hM1 : 2 ^ 52 ≤ M)
    (hM2 : M ≤ 2 ^ 53) (hC : |Cp - c * 2 ^ 130| ≤ 1) (hD1 : |D1 - M * Cp * a / 2| ≤ 2 ^ 58)
    (hD2 : |D2 - M * Cp * a ^ 2 / 3| ≤ 4) (he : |e| ≤ 2 * a ^ 3 * (M * 2 ^ 130)) :
    |(M * Cp + D2 - σ * D1) - c * (M * 2 ^ 130 * (1 - σ * a / 2 + a ^ 2 / 3) + σ * e)| ≤ 2 ^ 60 ∧
      2 ^ 180 + 2 ^ 61 ≤ c * (M * 2 ^ 130 * (1 - σ * a / 2 + a ^ 2 / 3) + σ * e) ∧
      c * (M * 2 ^ 130 * (1 - σ * a / 2 + a ^ 2 / 3) + σ * e) ≤ 2 ^ 184 := by
  set G := c * (M * 2 ^ 130) with hG
  have hM0 : 0 ≤ M := by linarith only [hM1]
  have hc0 : 0 < c := by linarith only [hc1]
  have hPG : |M * Cp - G| ≤ 2 ^ 53 := by
    rw [hG, show M * Cp - c * (M * 2 ^ 130) = M * (Cp - c * 2 ^ 130) by ring, abs_mul, abs_of_nonneg hM0]
    calc M * |Cp - c * 2 ^ 130| ≤ 2 ^ 53 * 1 := mul_le_mul hM2 hC (abs_nonneg _) (by norm_num)
      _ = 2 ^ 53 := by ring
  have ha1 : a / 2 ≤ 1 := by linarith only [ha]
  have ha2 : a ^ 2 / 3 ≤ 1 := by nlinarith only [ha, ha0]
  have q1 : |(M * Cp - G) * (a / 2)| ≤ 2 ^ 53 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < a / 2)]
    nlinarith only [hPG, ha1, abs_nonneg (M * Cp - G), ha0]
  have q2 : |(M * Cp - G) * (a ^ 2 / 3)| ≤ 2 ^ 53 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < a ^ 2 / 3)]
    nlinarith only [hPG, ha2, abs_nonneg (M * Cp - G), sq_nonneg a]
  have ha3 : a ^ 3 ≤ 1 / 2 ^ 159 := by
    have := pow_le_pow_left₀ ha0.le ha 3
    rw [div_pow, one_pow] at this; norm_num at this ⊢; linarith only [this]
  have q3 : |c * e| ≤ 2 ^ 25 := by
    rw [abs_mul, abs_of_pos hc0]
    have k1 : |e| ≤ 2 * (1 / 2 ^ 159) * (2 ^ 53 * 2 ^ 130) := by
      refine he.trans ?_
      have := mul_le_mul ha3 (mul_le_mul_of_nonneg_right hM2 (by norm_num : (0 : ℝ) ≤ 2 ^ 130))
        (by positivity) (by norm_num)
      linarith only [this]
    have k2 : c ≤ 1 := by linarith only [hc2]
    nlinarith only [k1, k2, abs_nonneg e, hc0]
  have hid : (M * Cp + D2 - σ * D1) - c * (M * 2 ^ 130 * (1 - σ * a / 2 + a ^ 2 / 3) + σ * e) =
      (M * Cp - G) + ((D2 - M * Cp * a ^ 2 / 3) + (M * Cp - G) * (a ^ 2 / 3)) -
        σ * ((D1 - M * Cp * a / 2) + (M * Cp - G) * (a / 2)) - σ * (c * e) := by
    rw [hG]; ring
  have hG1 : 2 ^ 180 + 2 ^ 130 ≤ G := by
    rw [hG]
    have : (4342944819 / 10 ^ 10 : ℝ) * (2 ^ 52 * 2 ^ 130) ≤ c * (M * 2 ^ 130) :=
      mul_le_mul hc1.le (mul_le_mul_of_nonneg_right hM1 (by norm_num)) (by positivity) hc0.le
    have e : (2 : ℝ) ^ 180 + 2 ^ 130 ≤ 4342944819 / 10 ^ 10 * (2 ^ 52 * 2 ^ 130) := by norm_num
    linarith only [this, e]
  have hG2 : G ≤ 2 ^ 182 := by
    rw [hG]
    have : c * (M * 2 ^ 130) ≤ 1 / 2 * (2 ^ 53 * 2 ^ 130) :=
      mul_le_mul (by linarith only [hc2]) (mul_le_mul_of_nonneg_right hM2 (by norm_num))
        (by positivity) (by norm_num)
    linarith only [this]
  have hY : c * (M * 2 ^ 130 * (1 - σ * a / 2 + a ^ 2 / 3) + σ * e) =
      G - σ * (G * (a / 2)) + G * (a ^ 2 / 3) + σ * (c * e) := by rw [hG]; ring
  have g1 : G * (a / 2) ≤ 2 ^ 182 * (1 / 2 ^ 54) :=
    mul_le_mul hG2 (by linarith only [ha]) (by positivity) (by positivity)
  have g0 : 0 ≤ G * (a / 2) := by positivity
  have g2 : 0 ≤ G * (a ^ 2 / 3) := by positivity
  have g3 : G * (a ^ 2 / 3) ≤ 2 ^ 182 := by nlinarith only [hG2, ha2, g2, hG1]
  rw [hid, hY]
  clear_value G
  obtain ⟨d1, d2⟩ := abs_le.1 hD1
  obtain ⟨d3, d4⟩ := abs_le.1 hD2
  obtain ⟨p1, p2⟩ := abs_le.1 hPG
  obtain ⟨r1, r2⟩ := abs_le.1 q1
  obtain ⟨r3, r4⟩ := abs_le.1 q2
  obtain ⟨r5, r6⟩ := abs_le.1 q3
  rcases hσ with rfl | rfl
  · refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith only [d1, d2, d3, d4, p1, p2, r1, r2, r3, r4, r5, r6, g0, g1, g2, g3, hG1, hG2]
  · refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith only [d1, d2, d3, d4, p1, p2, r1, r2, r3, r4, r5, r6, g0, g1, g2, g3, hG1, hG2]

/-- The fields of `x` for `3·2^-1022 ≤ |x| < 2^-53`. -/
private theorem lgpT_word {x : Binary64} (hx : Fin64 x)
    (h3 : 3 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h970 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52) :
    3 ≤ arcE (ExecFloat.Binary.toNatBits x) ∧ arcE (ExecFloat.Binary.toNatBits x) ≤ 969 ∧
      |val x| = (arcM (ExecFloat.Binary.toNatBits x) : ℝ) *
        2 ^ ((arcE (ExecFloat.Binary.toNatBits x) : ℤ) - 1075) := by
  set w := ExecFloat.Binary.toNatBits x with hw
  have hv := val_word hx (by rw [← hw]; omega)
  rw [← hw] at hv
  refine ⟨by unfold arcE; omega, by unfold arcE; omega, ?_⟩
  rw [hv, abs_mul, abs_of_pos (wordAbs_pos _)]
  have e1 : |(if w < 2 ^ 63 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
  rw [e1, one_mul]
  unfold wordAbs arcM arcE
  rw [Nat.mod_mod_of_dvd _ (by norm_num)]

/-- **`N` for `3·2^-1022 ≤ |x| < 2^-53`**: `N ∈ [2^180, 2^185)`, and `±N/2^224·2^(E - 981)` is within
`2^-120·|log10p1 x|` of `log10p1 x`. -/
theorem lgpTN_near {x : Binary64} (hx : Fin64 x)
    (h3 : 3 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h970 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52) :
    (2 ^ 180 ≤ lgpTN (ExecFloat.Binary.toNatBits x) ∧ lgpTN (ExecFloat.Binary.toNatBits x) < 2 ^ 185) ∧
      3 ≤ arcE (ExecFloat.Binary.toNatBits x) ∧ arcE (ExecFloat.Binary.toNatBits x) ≤ 969 ∧
      |(if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) *
          ((lgpTN (ExecFloat.Binary.toNatBits x) : ℝ) / 2 ^ 224 *
            2 ^ ((arcE (ExecFloat.Binary.toNatBits x) : ℤ) - 981)) - l10p1 (val x)| ≤
        |l10p1 (val x)| / 2 ^ 120 := by
  obtain ⟨hE3, hE969, hav⟩ := lgpT_word hx h3 h970
  have hsg := lgp_sgn hx
  set w := ExecFloat.Binary.toNatBits x with hwd
  set E := arcE w with hEd
  set M := arcM w with hMd
  have hM1 : 2 ^ 52 ≤ M := by rw [hMd]; unfold arcM; omega
  have hM2 : M < 2 ^ 53 := by
    have := Nat.mod_lt w (show 0 < 2 ^ 52 by norm_num); rw [hMd]; unfold arcM; omega
  have hM1r : (2 : ℝ) ^ 52 ≤ M := by exact_mod_cast hM1
  have hM2r : (M : ℝ) < 2 ^ 53 := by exact_mod_cast hM2
  set a := |val x| with had
  have ha0 : 0 < a := by rw [hav]; positivity
  have ha : a ≤ 1 / 2 ^ 53 := by
    rw [hav]
    have : (2 : ℝ) ^ ((E : ℤ) - 1075) ≤ 2 ^ (-106 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := mul_le_mul hM2r.le this (by positivity) (by norm_num)
    norm_num at this ⊢; linarith only [this]
  set σ : ℝ := if arcS w then -1 else 1 with hσ
  have hσ' : σ = 1 ∨ σ = -1 := by rw [hσ]; split_ifs <;> simp
  have hσ2 : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  -- scale
  set k : ℝ := 2 ^ ((E : ℤ) - 1205) with hkd
  have hk0 : 0 < k := by positivity
  have hak : a = M * 2 ^ 130 * k := by
    rw [hav, hkd, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 2; push_cast; ring
  -- the series
  have hc := c_mem
  set c := 1 / Real.log 10 with hcd
  have hl := Mathri.Log1p.log1p_ser (x := val x) (by rw [← had]; linarith only [ha])
  rw [← had] at hl
  set e := (Real.log (1 + val x) - (val x - val x ^ 2 / 2 + val x ^ 3 / 3)) / k with hed
  have he : |e| ≤ 2 * a ^ 3 * (M * 2 ^ 130) := by
    rw [hed, abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
    calc _ ≤ 2 * a ^ 4 := hl
      _ = 2 * a ^ 3 * (M * 2 ^ 130) * k := by rw [hak]; ring
  have hvx : val x = σ * a := hsg
  have hY : σ * l10p1 (val x) = c * (M * 2 ^ 130 * (1 - σ * a / 2 + a ^ 2 / 3) + σ * e) * k := by
    rw [l10p1_eq, ← hcd]
    have hL : Real.log (1 + val x) = (val x - val x ^ 2 / 2 + val x ^ 3 / 3) + e * k := by
      rw [hed, div_mul_cancel₀ _ hk0.ne']; ring
    rw [hL, hvx]
    have hmk : M * 2 ^ 130 * k = a := hak.symm
    have e3 : σ * (σ * a - (σ * a) ^ 2 / 2 + (σ * a) ^ 3 / 3) = a - σ * a ^ 2 / 2 + a ^ 3 / 3 := by
      linear_combination (a - σ * a ^ 2 / 2 + (σ * σ + 1) * a ^ 3 / 3) * hσ2
    linear_combination c * e3 - c * (1 - σ * a / 2 + a ^ 2 / 3) * hmk
  -- `Cp`
  have hC := iC130_near
  rw [← hcd] at hC
  have hCp : |(iC130 : ℝ) - c * 2 ^ 130| ≤ 1 := by
    rw [show (iC130 : ℝ) - c * 2 ^ 130 = -((c - iC130 / 2 ^ 130) * 2 ^ 130) by ring, abs_neg, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 130)]
    calc _ ≤ 1 / 2 ^ 130 * 2 ^ 130 := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = 1 := by norm_num
  have hCp0 : (0 : ℝ) ≤ iC130 := Nat.cast_nonneg _
  have hCp129 : (iC130 : ℝ) < 2 ^ 129 := by unfold iC130; norm_num
  have hPM : (M : ℝ) * iC130 ≤ 2 ^ 182 := by
    have := mul_le_mul hM2r.le hCp129.le hCp0 (by norm_num); norm_num at this ⊢; linarith only [this]
  have hPM0 : (0 : ℝ) ≤ M * iC130 := by positivity
  have hP : (lgpTP w : ℝ) = M * iC130 := by simp only [lgpTP, hMd, Nat.cast_mul]
  -- `D1`, `D2`
  have hDs : |(lgpTD1 w : ℝ) - M * iC130 * a / 2| ≤ 2 ^ 58 ∧
      |(lgpTD2 w : ℝ) - M * iC130 * a ^ 2 / 3| ≤ 4 ∧ lgpTD1 w ≤ lgpTP w := by
    by_cases hE : E < 899
    · have hu : lgpTu w = 0 := by unfold lgpTu; rw [← hEd]; simp [hE]
      have hD1 : lgpTD1 w = 0 := by unfold lgpTD1; rw [hu]; simp
      have hD2 : lgpTD2 w = 0 := by unfold lgpTD2; rw [hu]; simp
      rw [hD1, hD2]
      have ha124 : a ≤ 1 / 2 ^ 124 := by
        rw [hav]
        have : (2 : ℝ) ^ ((E : ℤ) - 1075) ≤ 2 ^ (-177 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have := mul_le_mul hM2r.le this (by positivity) (by norm_num)
        norm_num at this ⊢; linarith only [this]
      have q1 : M * iC130 * a / 2 ≤ 2 ^ 58 := by
        have := mul_le_mul hPM ha124 ha0.le (by norm_num); norm_num at this ⊢; linarith only [this]
      have q2 : M * iC130 * a ^ 2 / 3 ≤ 4 := by
        have h2 : a ^ 2 ≤ 1 / 2 ^ 248 := by
          have := pow_le_pow_left₀ ha0.le ha124 2; norm_num at this ⊢; linarith only [this]
        have := mul_le_mul hPM h2 (sq_nonneg a) (by norm_num); norm_num at this ⊢; linarith only [this]
      have q0 : 0 ≤ M * iC130 * a / 2 := by positivity
      have q0' : 0 ≤ M * iC130 * a ^ 2 / 3 := by positivity
      refine ⟨?_, ?_, Nat.zero_le _⟩ <;> push_cast <;> rw [abs_le] <;> constructor <;>
        linarith only [q1, q2, q0, q0']
    · have hu : (lgpTu w : ℝ) = a * 2 ^ 176 := by
        unfold lgpTu; rw [← hEd, ← hMd, ite_eq_right_of_eq_false _ _ (eq_false hE), hav]
        push_cast
        rw [← zpow_natCast, Nat.cast_sub (by omega), mul_assoc,
          show (2 : ℝ) ^ (176 : ℕ) = 2 ^ (176 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
        congr 2; push_cast; ring
      have hu123 : lgpTu w ≤ 2 ^ 177 := by
        unfold lgpTu; rw [← hEd, ← hMd, ite_eq_right_of_eq_false _ _ (eq_false hE)]
        calc M * 2 ^ (E - 899) ≤ 2 ^ 53 * 2 ^ 70 :=
              Nat.mul_le_mul hM2.le (Nat.pow_le_pow_right (by norm_num) (by omega))
          _ ≤ 2 ^ 177 := by norm_num
      refine ⟨?_, ?_, ?_⟩
      · have h := nat_div_near (lgpTP w * lgpTu w) 177
        unfold lgpTD1
        push_cast at h ⊢
        rw [hP, hu] at h
        rw [show (M : ℝ) * iC130 * (a * 2 ^ 176) / 2 ^ 177 = M * iC130 * a / 2 by ring] at h
        exact h.trans (by norm_num)
      · have h := nat_div_near (lgpTP w * (lgpTu w * lgpTu w) * iK3) 480
        unfold lgpTD2
        push_cast at h ⊢
        rw [hP, hu, show (iK3 : ℝ) = (2 ^ 128 - 1) / 3 by unfold iK3; norm_num] at h
        rw [show (M : ℝ) * iC130 * (a * 2 ^ 176 * (a * 2 ^ 176)) * ((2 ^ 128 - 1) / 3) / 2 ^ 480 =
          M * iC130 * a ^ 2 / 3 - M * iC130 * a ^ 2 / 3 / 2 ^ 128 by ring] at h
        have h2 : M * iC130 * a ^ 2 / 3 / 2 ^ 128 ≤ 1 := by
          have : a ^ 2 ≤ 1 / 2 ^ 106 := by
            have := pow_le_pow_left₀ ha0.le ha 2; norm_num at this ⊢; linarith only [this]
          have := mul_le_mul hPM this (sq_nonneg a) (by norm_num)
          rw [div_div, div_le_one (by norm_num)]; norm_num at this ⊢; linarith only [this]
        have h3 : 0 ≤ M * iC130 * a ^ 2 / 3 / 2 ^ 128 := by positivity
        rw [abs_le] at h ⊢; constructor <;> linarith only [h.1, h.2, h2, h3]
      · unfold lgpTD1
        exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hu123)
  obtain ⟨hD1, hD2, hD1P⟩ := hDs
  -- `N`
  have hN : (lgpTN w : ℝ) = M * iC130 + lgpTD2 w - σ * lgpTD1 w := by
    have e1 : lgpTN w = lgpTP w + lgpTD2 w + (if arcS w then lgpTD1 w else 0) -
        (if arcS w then 0 else lgpTD1 w) := rfl
    rw [e1, hσ, ← hP]
    clear_value σ a c k e
    generalize lgpTP w = P at *
    generalize lgpTD1 w = d1 at *
    generalize lgpTD2 w = d2 at *
    by_cases hs : arcS w
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true hs),
        ite_eq_left_of_eq_true _ _ (eq_true hs), Nat.sub_zero, Nat.cast_add, Nat.cast_add]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hs),
        ite_eq_right_of_eq_false _ _ (eq_false hs), Nat.add_zero,
        Nat.cast_sub (Nat.le_add_right_of_le hD1P), Nat.cast_add]
      ring
  obtain ⟨hNY, hY1, hY2⟩ := lgpT_err (σ := σ) (a := a) (c := c) (M := (M : ℝ)) (Cp := (iC130 : ℝ))
    (D1 := (lgpTD1 w : ℝ)) (D2 := (lgpTD2 w : ℝ)) (e := e) hσ' ha0 ha hc.1 hc.2 hM1r hM2r.le hCp hD1 hD2 he
  rw [← hN] at hNY
  set Y := c * (M * 2 ^ 130 * (1 - σ * a / 2 + a ^ 2 / 3) + σ * e) with hYd
  obtain ⟨n1, n2⟩ := abs_le.1 hNY
  have hNlo : 2 ^ 180 ≤ lgpTN w := by
    have : (2 : ℝ) ^ 180 ≤ lgpTN w := by linarith only [n1, hY1]
    exact_mod_cast this
  have hNhi' : lgpTN w < 2 ^ 185 := by
    have : (lgpTN w : ℝ) < 2 ^ 185 := by linarith only [n2, hY2]
    exact_mod_cast this
  refine ⟨⟨hNlo, hNhi'⟩, hE3, hE969, ?_⟩
  have hNk : (lgpTN w : ℝ) / 2 ^ 224 * 2 ^ ((E : ℤ) - 981) = lgpTN w * k := by
    rw [hkd, show ((E : ℤ) - 1205) = ((E : ℤ) - 981) + (-224) by ring, zpow_add₀ (by norm_num)]
    norm_num; ring
  rw [hNk]
  have hFa : |l10p1 (val x)| = Y * k := by
    rw [← one_mul |l10p1 (val x)|, ← hσ1, ← abs_mul, hY, abs_of_pos (by positivity)]
  have hF : l10p1 (val x) = σ * (Y * k) := by
    rw [← hY, ← mul_assoc, hσ2, one_mul]
  rw [hFa, hF, show σ * (lgpTN w * k) - σ * (Y * k) = σ * ((lgpTN w - Y) * k) by ring, abs_mul, hσ1,
    one_mul, abs_mul, abs_of_pos hk0]
  have : (2 : ℝ) ^ 60 ≤ Y / 2 ^ 120 := by
    rw [le_div_iff₀ (by norm_num)]; norm_num at hY1 ⊢; linarith only [hY1]
  calc |(lgpTN w : ℝ) - Y| * k ≤ Y / 2 ^ 120 * k := mul_le_mul_of_nonneg_right (hNY.trans this) hk0.le
    _ = Y * k / 2 ^ 120 := by ring

/-- **The accurate path for `3·2^-1022 ≤ |x| < 2^-53` is `RN(log10p1 x)`**, and `N ∈ [2^180, 2^185)`. -/
theorem lgpTNorm_full {x : Binary64} (hx : Fin64 x)
    (h3 : 3 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h970 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52) :
    (2 ^ 180 ≤ lgpTN (ExecFloat.Binary.toNatBits x) ∧ lgpTN (ExecFloat.Binary.toNatBits x) < 2 ^ 185) ∧
    Fin64 (ExecFloat.Binary.ofNatBits (lgpTNorm (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (lgpTNorm (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (l10p1 (val x)) := by
  obtain ⟨⟨hNlo, hNhi'⟩, hE3, hE969, hcl⟩ := lgpTN_near hx h3 h970
  set w := ExecFloat.Binary.toNatBits x with hwd
  obtain ⟨hf, hv⟩ := c64BitsSh981_spec hNlo (hNhi'.trans (by norm_num)) hE3 (by omega) (arcS w)
  refine ⟨⟨hNlo, hNhi'⟩, hf, ?_⟩
  unfold lgpTNorm
  rw [hv]
  have ha : |val x| ≤ 1 / 2 ^ 53 := by
    obtain ⟨-, -, hav⟩ := lgpT_word hx h3 h970
    rw [hav]
    have hM2 : (arcM w : ℝ) < 2 ^ 53 := by
      have := Nat.mod_lt w (show 0 < 2 ^ 52 by norm_num)
      exact_mod_cast (show arcM w < 2 ^ 53 by unfold arcM; omega)
    have : (2 : ℝ) ^ ((arcE w : ℤ) - 1075) ≤ 2 ^ (-106 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := mul_le_mul hM2.le this (by positivity) (by norm_num)
    norm_num at this ⊢; linarith only [this]
  have h1 : -1 < val x := by
    have := neg_abs_le (val x); linarith only [this, ha]
  have hne : ExecFloat.Binary.toNatBits x ≠ Mathri.TMD.log10p1HardX := by
    intro e; rw [← hwd] at e; rw [e] at h970; unfold Mathri.TMD.log10p1HardX at h970; norm_num at h970
  have hr := round_eq_of_tmd64 (by unfold Mathri.TMD.log10p1B; positivity)
    (Mathri.TMD.log10p1_tmd.1 x hx h1 hne) (hcl.trans (by
      unfold Mathri.TMD.log10p1B
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)))
  rw [← lgp_roundAt_sgn, hr]

/-- **The accurate path for `3·2^-1022 ≤ |x| < 2^-53` is `RN(log10p1 x)`.** -/
theorem lgpTNorm_spec {x : Binary64} (hx : Fin64 x)
    (h3 : 3 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h970 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits (lgpTNorm (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (lgpTNorm (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (l10p1 (val x)) :=
  (lgpTNorm_full hx h3 h970).2

end Mathri.Log10p1
