/-
The binary64 `sinh`'s `p0` (`Mathri.Sinh.sinhF64`) is faithful (`sinhF64_spec`, `sinhFn64_spec`).

`sinh a = 2^X/2 - 2^-X/2` with `X = a/log 2` for `a ≥ 0` (`sinh_two`). The shell reads `a = |x|` off
the word of `x` (`sinhG_eq`) and puts the sign of `x` back (`sinh_odd`): below `2^-26` it returns
`x`, within `2^-54` of `sinh x` relatively (`sinh_tiny`); below `1/8` the polynomial
(`Mathri.Sinh.shPoly64_spec`); below `26` the middle path (`Mathri.Sinh.shMid_spec`, with
`4^X = e^(2a) ≥ 5/4`); below the word `wHiCh64` `cosh`'s big path (`Mathri.Sinh.shBig_spec`), and
from it up `±∞`: there `X ≥ 1025 + 2^-46`, so `sinh a ≥ 2^1024` (`sinh_ge_of_word`).
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.SinhPoly
public import Mathri.Sinh.F64.SinhKernel
public import Mathri.Sinh.F64.Spec
import Mathri.F64.Sign
public import Mathri.Exp.F64.Spec
import Mathri.F64.Abs
import Mathri.F64.Word
import Mathri.Real.Sinh

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Real facts -/

/-- `sinh y = 2^X/2 - 2^-X/2` with `X = y/log 2`. -/
theorem sinh_two (y : ℝ) :
    Real.sinh y = (2 : ℝ) ^ (y / Real.log 2) / 2 - (2 : ℝ) ^ (-(y / Real.log 2)) / 2 := by
  rw [Real.sinh_eq, Mathri.Real.exp_eq_two_rpow, Mathri.Real.exp_eq_two_rpow, neg_div]
  ring

private theorem shUlpNeg (v : ℝ) : ulp (-v) = ulp v :=
  le_antisymm (Model.ulpAt_mono fmt (by rw [abs_neg])) (Model.ulpAt_mono fmt (by rw [abs_neg]))

/-- An odd function's bound at `|v|` gives it at `v`, with the sign put back. -/
private theorem sinh_odd {v r : ℝ} (h : |r - Real.sinh (|v|)| ≤ ulp (Real.sinh (|v|))) :
    (0 ≤ v → |r - Real.sinh v| ≤ ulp (Real.sinh v)) ∧
      (v ≤ 0 → |-r - Real.sinh v| ≤ ulp (Real.sinh v)) := by
  refine ⟨fun hv => by rwa [abs_of_nonneg hv] at h, fun hv => ?_⟩
  rw [abs_of_nonpos hv, Real.sinh_neg] at h
  rw [shUlpNeg] at h
  rwa [show -r - Real.sinh v = -(r - -Real.sinh v) by ring, abs_neg]

/-- Below `2^-26`, `a` is within an ulp of `sinh a`. -/
private theorem sinh_tiny {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2 ^ 26) :
    |a - Real.sinh a| ≤ ulp (Real.sinh a) := by
  have hs := Real.self_le_sinh_iff.2 h0
  have ht := abs_le.1 (Mathri.Real.sinh_taylor9 h0 (h1.trans (by norm_num)))
  have h2 : a ^ 2 ≤ 1 / 2 ^ 52 := by
    have := pow_le_pow_left₀ h0 h1 2; norm_num at this ⊢; linarith only [this]
  have h20 : 0 ≤ a ^ 2 := by positivity
  have h3 : a ^ 3 ≤ a / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_left h2 h0
    rw [show a ^ 3 = a * a ^ 2 by ring]; linarith only [this]
  have h30 : 0 ≤ a ^ 3 := by positivity
  have h5 : a ^ 5 ≤ a ^ 3 := by
    have := mul_le_mul_of_nonneg_left (h2.trans (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1)) h30
    rw [show a ^ 5 = a ^ 3 * a ^ 2 by ring]; linarith only [this]
  have h50 : 0 ≤ a ^ 5 := by positivity
  have h7 : a ^ 7 ≤ a ^ 5 := by
    have := mul_le_mul_of_nonneg_left (h2.trans (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1)) h50
    rw [show a ^ 7 = a ^ 5 * a ^ 2 by ring]; linarith only [this]
  have h70 : 0 ≤ a ^ 7 := by positivity
  have h9 : a ^ 9 ≤ a ^ 7 := by
    have := mul_le_mul_of_nonneg_left (h2.trans (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1)) h70
    rw [show a ^ 9 = a ^ 7 * a ^ 2 by ring]; linarith only [this]
  have h90 : 0 ≤ a ^ 9 := by positivity
  have h11 : a ^ 11 ≤ a ^ 9 := by
    have := mul_le_mul_of_nonneg_left (h2.trans (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1)) h90
    rw [show a ^ 11 = a ^ 9 * a ^ 2 by ring]; linarith only [this]
  have hu := ulp_ge (Real.sinh a)
  rw [abs_of_nonneg (h0.trans hs), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rw [abs_of_nonpos (by linarith only [hs])]
  linarith only [ht.2, h3, h5, h7, h9, h11, hu, hs]

theorem wordAbs_tinyS : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
private theorem wordAbs_polyS : wordAbs 0x3fc0000000000000 = 1 / 8 := by unfold wordAbs; norm_num

/-- `1025 + 2^-46` times `log 2` is below the word `wHiCh64`. -/
private theorem hiS_ge : (1025 + 1 / 2 ^ 46) * Real.log 2 ≤ (3124705877621823 : ℝ) / 2 ^ 42 := by
  have h : ((1025 + 1 / 2 ^ 46) * Mathri.Real.ln2Hi : ℚ) ≤ 3124705877621823 / 2 ^ 42 := by
    unfold Mathri.Real.ln2Hi; norm_num
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this
  have h2 := ln2_hi_ge
  nlinarith only [this, h2]

/-- From the word `wHiCh64` up, `sinh |x| ≥ 2^1024`. -/
theorem sinh_ge_of_word {x : Binary64} (hx : Fin64 x)
    (hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e) :
    2 ^ 1024 ≤ Real.sinh (|val x|) := by
  have hL1 := chLog2_gt
  have hL0 : 0 < Real.log 2 := by linarith only [hL1]
  have ha := word_ge hx (c := 0x408633ce8fb9f87e) (by norm_num) hw
  rw [wordAbs_hiC] at ha
  rw [sinh_two]
  set X := |val x| / Real.log 2
  have hX : 1025 + 1 / 2 ^ 46 ≤ X := by rw [le_div_iff₀ hL0]; linarith only [ha, hiS_ge]
  have h1 : (2 : ℝ) ^ ((1025 : ℤ) : ℝ) * 2 ^ (1 / 2 ^ 46 : ℝ) ≤ 2 ^ X := by
    rw [← Mathri.Real.two_rpow_add]; exact Mathri.Real.two_rpow_le (by push_cast; linarith only [hX])
  rw [Mathri.Real.two_rpow_int] at h1
  have h2 : 1 + 1 / 2 ^ 47 ≤ (2 : ℝ) ^ (1 / 2 ^ 46 : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have := Real.add_one_le_exp (Real.log 2 * (1 / 2 ^ 46))
    linarith only [this, hL1]
  have h3 : (2 : ℝ) ^ (-X) ≤ 2 ^ (0 : ℤ) :=
    two_rpow_zpow (by push_cast; linarith only [hX])
  rw [zpow_zero] at h3
  have e : (2 : ℝ) ^ (1025 : ℤ) = 2 * 2 ^ 1024 := by norm_num
  rw [e] at h1
  have hK : (2 : ℝ) ^ 60 ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * 2 ^ 1024)
  generalize (2 : ℝ) ^ (1 / 2 ^ 46 : ℝ) = D at h1 h4
  generalize (2 : ℝ) ^ 1024 = K at h1 h4 hK ⊢
  linarith only [h1, h3, h4, hK]

/-! ## The shell -/

theorem c_tinyS : wTinySh64.toNat = 0x3e50000000000000 := rfl
private theorem c_polyS : wPolySh64.toNat = 0x3fc0000000000000 := rfl
theorem c_sign64 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl

/-- The sign of `x` on `r`. -/
def sgnF (x r : Binary64) : Binary64 := if ExecFloat.Binary.toNatBits x < 2 ^ 63 then r else -r

/-- What the shell returns from the word `w` of `|x|` up. -/
def shPaths (poly mid big : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000 then poly (ExecFloat.Binary.abs x)
  else if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000 then
    mid (ExecFloat.Binary.abs x)
  else if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e then
    big (ExecFloat.Binary.abs x)
  else if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 + 1 then inf64
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

set_option maxRecDepth 100000 in
private theorem sinhG_eq (poly mid big : Binary64 → Binary64) (x : Binary64) :
    sinhG poly mid big x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000 then x
      else sgnF x (shPaths poly mid big x) := by
  unfold sinhG sgnF shPaths
  simp only [word64_abs_toNat, ← abs_eq_word, word64_toNat, c_sign64, c_tinyS, c_polyS, c_midC,
    c_hiC, c_inf1]
  rfl

/-- The sign put back on a path within an ulp of `sinh |x|`. -/
private theorem sgnF_spec {x r : Binary64} (hx : Fin64 x) (hr : Fin64 r)
    (h : |val r - Real.sinh (|val x|)| ≤ ulp (Real.sinh (|val x|))) :
    Fin64 (sgnF x r) ∧ |val (sgnF x r) - Real.sinh (val x)| ≤ ulp (Real.sinh (val x)) := by
  obtain ⟨hs0, hs1, -, -⟩ := val_word_sign x hx
  obtain ⟨o1, o2⟩ := sinh_odd h
  unfold sgnF
  split_ifs with hw
  · exact ⟨hr, o1 (hs0 hw)⟩
  · exact ⟨neg_fin hr, by rw [val_neg hr]; exact o2 (hs1 (by omega))⟩

/-! ## The paths on `|x|` -/

private theorem sinhF64_poly {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000) :
    Fin64 (shPoly64F (ExecFloat.Binary.abs x)) ∧
      |val (shPoly64F (ExecFloat.Binary.abs x)) - Real.sinh (|val x|)| ≤
        ulp (Real.sinh (|val x|)) := by
  have ha1 := word_ge hx (c := 0x3e50000000000000) (by norm_num) hw1
  rw [wordAbs_tinyS] at ha1
  have ha2 := (word_cmp hx (c := 0x3fc0000000000000) (by norm_num)).1 hw2
  rw [wordAbs_polyS] at ha2
  have fa := abs_fin hx
  have va := val_abs hx
  have := shPoly64_spec fa (by rw [va]; norm_num; linarith only [ha1])
    (by rw [va]; linarith only [ha2])
  rwa [va] at this

/-- The middle path on `1/8 ≤ |x| < 26`, around any kernel. -/
private theorem sinhF64K_mid {ker : Ker64} (hK : ChKerGood ker) {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000) :
    Fin64 (shMidK ker (ExecFloat.Binary.abs x)) ∧
      |val (shMidK ker (ExecFloat.Binary.abs x)) - Real.sinh (|val x|)| ≤
        ulp (Real.sinh (|val x|)) := by
  have hL1 := chLog2_gt
  have hL0 : 0 < Real.log 2 := by linarith only [hL1]
  have ha1 := word_ge hx (c := 0x3fc0000000000000) (by norm_num) hw1
  rw [wordAbs_polyS] at ha1
  have ha := (word_cmp hx (c := 0x403a000000000000) (by norm_num)).1 hw2
  rw [wordAbs_mid] at ha
  have fa := abs_fin hx
  have va := val_abs hx
  have h0 := abs_nonneg (val x)
  have kp := hK _ fa (by rw [va]; nlinarith only [h0, hL0]) (by rw [va]; nlinarith only [ha, hL1])
  have kn := hK _ (neg_fin fa) (by rw [val_neg fa, va]; nlinarith only [ha, hL1])
    (by rw [val_neg fa, va]; nlinarith only [h0, hL0])
  rw [va] at kp
  rw [val_neg fa, va, neg_div] at kn
  rw [sinh_two]
  refine shMidK_spec kp kn (div_nonneg h0 hL0.le) ?_ ?_
  · rw [div_le_iff₀ hL0]; linarith only [ha, hL1]
  · rw [← Mathri.Real.exp_eq_two_rpow, ← Real.exp_add]
    have := Real.add_one_le_exp (|val x| + |val x|)
    linarith only [this, ha1]

/-- The middle path on `1/8 ≤ |x| < 26`. -/
private theorem sinhF64_mid {E : E64eWords} (hK : ChKerGood (efKer64F E)) {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000) :
    Fin64 (shMidF E (ExecFloat.Binary.abs x)) ∧
      |val (shMidF E (ExecFloat.Binary.abs x)) - Real.sinh (|val x|)| ≤
        ulp (Real.sinh (|val x|)) :=
  sinhF64K_mid hK hx hw1 hw2

set_option maxRecDepth 10000 in
/-- The big path on `26 ≤ |x|` up to the word below `wHiCh64`, around any kernel and `sq`. -/
private theorem sinhF64K_big {ker : Ker64} {sq : Binary64 → Binary64} (hK : ChKerGood ker)
    (hsq : SqGood sq) {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e) :
    Fin64 (chBigK ker sq (ExecFloat.Binary.abs x)) ∧
      |val (chBigK ker sq (ExecFloat.Binary.abs x)) - Real.sinh (|val x|)| ≤
        ulp (Real.sinh (|val x|)) := by
  have hL1 := chLog2_gt
  have hL2 := chLog2_lt
  have hL0 : 0 < Real.log 2 := by linarith only [hL1]
  have ha1 := word_ge hx (c := 0x403a000000000000) (by norm_num) hw1
  rw [wordAbs_mid] at ha1
  have ha2 := word_le hx (c := 0x408633ce8fb9f87d) (by norm_num) (by omega)
  rw [wordAbs_hiC'] at ha2
  have fa := abs_fin hx
  have va := val_abs hx
  obtain ⟨fh2, vh2⟩ := half64_spec
  -- `h = |x|·0.5`, exactly
  have hb1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val (ExecFloat.Binary.abs x)| := by
    rw [va, abs_abs]; exact le_trans m1022_le (by linarith only [ha1])
  have hb2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val (ExecFloat.Binary.abs x) * 2 ^ (-1 : ℤ)| := by
    rw [va, abs_mul, abs_abs, abs_of_pos (two_zpow_pos _)]
    exact le_trans m1022_le (by norm_num; linarith only [ha1])
  have hmax : |val x| ≤ 711 := by linarith only [ha2]
  have fh : Fin64 (ExecFloat.Binary.abs x * d64 wHalf64) := mul_fin fa fh2 (by
    rw [vh2, va, abs_mul, abs_abs]
    refine le_trans ?_ (show (2 : ℝ) ^ 10 ≤ 2 ^ (1023 : ℤ) from le_of_eq_of_le (by norm_num)
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (10 : ℤ) ≤ 1023)))
    norm_num; linarith only [hmax])
  have vh : val (ExecFloat.Binary.abs x * d64 wHalf64) = |val x| / 2 := by
    rw [mul_val fh, vh2, show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num,
      roundAt_mul_two_zpow (-1) hb1 hb2, roundAt_of_onGrid (onGrid_val fa), va]
    norm_num; ring
  have h0 := abs_nonneg (val x)
  have kp := hK _ fh (by rw [vh]; nlinarith only [h0, hL0]) (by rw [vh]; nlinarith only [hmax, hL1])
  rw [vh, div_right_comm] at kp
  rw [sinh_two]
  refine shBigK_spec hsq kp ?_ ?_
  · rw [le_div_iff₀ hL0]; nlinarith only [ha1, hL2]
  · rw [div_le_iff₀ hL0]; linarith only [ha2, hiC_le]

set_option maxRecDepth 10000 in
/-- The big path on `26 ≤ |x|` up to the word below `wHiCh64`. -/
private theorem sinhF64_big {E : E64eWords} (hK : ChKerGood (efKer64F E)) {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e) :
    Fin64 (chBigF E (ExecFloat.Binary.abs x)) ∧
      |val (chBigF E (ExecFloat.Binary.abs x)) - Real.sinh (|val x|)| ≤
        ulp (Real.sinh (|val x|)) :=
  sinhF64K_big hK fmaSq_good hx hw1 hw2

/-! ## `p0` -/

/-- The paths, with the sign put back, below the word `wHiCh64`. -/
private theorem sinhF64K_main {ker : Ker64} {sq : Binary64 → Binary64} (hK : ChKerGood ker)
    (hsq : SqGood sq) {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e) :
    Fin64 (sgnF x (shPaths shPoly64F (shMidK ker) (chBigK ker sq) x)) ∧
      |val (sgnF x (shPaths shPoly64F (shMidK ker) (chBigK ker sq) x)) - Real.sinh (val x)| ≤
        ulp (Real.sinh (val x)) := by
  unfold shPaths
  split_ifs with h1 h2
  · obtain ⟨f, e⟩ := sinhF64_poly hx hw1 h1; exact sgnF_spec hx f e
  · obtain ⟨f, e⟩ := sinhF64K_mid hK hx h1 h2; exact sgnF_spec hx f e
  · obtain ⟨f, e⟩ := sinhF64K_big hK hsq hx h2 hw2; exact sgnF_spec hx f e

theorem fin_lt_inf1 {x : Binary64} (hx : Fin64 x) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 + 1 := by
  have := sp64_fin_lt hx; omega


/-- The paths, with the sign put back, below the word `wHiCh64`. -/
private theorem sinhF64_main {E : E64eWords} (hK : ChKerGood (efKer64F E)) {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e) :
    Fin64 (sgnF x (shPaths shPoly64F (shMidF E) (chBigF E) x)) ∧
      |val (sgnF x (shPaths shPoly64F (shMidF E) (chBigF E) x)) - Real.sinh (val x)| ≤
        ulp (Real.sinh (val x)) :=
  sinhF64K_main hK fmaSq_good hx hw1 hw2
/-- From the word `wHiCh64` up, the shell returns `±∞` by the sign of `x`. -/
private theorem sinhG_ovf (poly mid big : Binary64 → Binary64) {x : Binary64} (hx : Fin64 x)
    (hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e) :
    sinhG poly mid big x = sgnF x inf64 := by
  rw [sinhG_eq]
  unfold shPaths
  have := fin_lt_inf1 hx
  simp only [show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000 by omega,
    show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000 by omega,
    show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000 by omega, hw, this,
    ite_true, ite_false]

set_option maxRecDepth 100000 in
/-- **`p0` is faithful**, around a kernel that keeps `E64KerOK` and any exact square
error `sq`. -/
theorem sinhK_spec {ker : Ker64} {sq : Binary64 → Binary64} (hK : ChKerGood ker) (hsq : SqGood sq) :
    SinhSpec64 (sinhG shPoly64F (shMidK ker) (chBigK ker sq)) 0 := by
  have ev : ∀ x, sinhG shPoly64F (shMidK ker) (chBigK ker sq) x =
      sinhG shPoly64F (shMidK ker) (chBigK ker sq) x := fun _ => rfl
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, fun x hx hle => ?_, ?_, ?_, fun x hx => ?_,
    fun x hx h0 => ?_⟩
  · rw [zpow_zero, one_mul, ev, sinhG_eq]
    by_cases hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e
    · split_ifs with hw1
      · have ha := (word_cmp hx (c := 0x3e50000000000000) (by norm_num)).1 hw1
        rw [wordAbs_tinyS] at ha
        obtain ⟨hs0, hs1, -, -⟩ := val_word_sign x hx
        obtain ⟨o1, o2⟩ := sinh_odd (sinh_tiny (abs_nonneg (val x)) ha.le)
        refine ⟨hx, ?_⟩
        by_cases hv : 0 ≤ val x
        · have := o1 hv
          rwa [show |val x| = val x from abs_of_nonneg hv] at this
        · have := o2 (by linarith only [hv])
          rwa [show |val x| = -val x from abs_of_neg (by linarith only [hv]), neg_neg] at this
      · exact sinhF64K_main hK hsq hx hw1 hw2
    · have := sinh_ge_of_word hx hw2
      rw [← Real.abs_sinh] at this
      linarith only [this, hlt]
  · have hp : 0 < val x := Real.sinh_pos_iff.1 (by linarith only [hge])
    have hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e := by
      intro hw
      have h1 := cosh_lt_of_word hx hw
      have h2 := Real.sinh_lt_cosh (val x)
      linarith only [h1, h2, hge]
    have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra hc
      have := (val_word_sign x hx).2.1 (by omega); linarith only [this, hp]
    rw [ev, sinhG_ovf _ _ _ hx hw]
    unfold sgnF; simp only [hs, ite_true]
  · have hn : val x < 0 := Real.sinh_neg_iff.1 (by linarith only [hle])
    have hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e := by
      intro hw
      have h1 := cosh_lt_of_word hx hw
      have h2 := Real.sinh_lt_cosh (-val x)
      rw [Real.sinh_neg, Real.cosh_neg] at h2
      linarith only [h1, h2, hle]
    have hs : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      intro hc
      have := (val_word_sign x hx).1 hc; linarith only [this, hn]
    rw [ev, sinhG_ovf _ _ _ hx hw]
    unfold sgnF; simp only [hs, ite_false]; decide
  · unfold sinhG inf64; simp +decide only [ite_true, ite_false]
  · unfold sinhG ninf64; simp +decide only [ite_true, ite_false]
  · have hnf : ¬ Fin64 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hw := toNatBits_lt64 x
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      intro h
      exact hnf ((fin_iff_word64 x).2 (by omega))
    have hne : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 2047 * 2 ^ 52 := by
      intro h
      have h' : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨
          ExecFloat.Binary.toNatBits x = 0xfff0000000000000 := by omega
      have e := ExecFloat.Binary.ofNatBits_toNatBits x
      rcases h' with h' | h' <;> rw [h'] at e <;> rw [← e] at hx <;> revert hx <;> decide
    rw [ev, sinhG_eq]
    unfold shPaths sgnF
    simp only [show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000 by omega,
      show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000 by omega,
      show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000 by omega,
      show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e by omega,
      show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 + 1 by omega, ite_false]
    split_ifs <;> decide
  · obtain ⟨-, -, h3, -⟩ := val_word_sign x hx
    have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      by_contra hc; exact h3 hc h0
    rw [ev, sinhG_eq]
    simp only [hw, show 0 < 0x3e50000000000000 by norm_num, ite_true]

/-- **`p0` is faithful**, around a kernel that keeps `E64KerOK`. -/
private theorem sinhF64_spec' {E : E64eWords} (hK : ChKerGood (efKer64F E)) :
    SinhSpec64 (sinhF64 E) 0 := by
  show SinhSpec64 (sinhG shPoly64F (shMidF E) (chBigF E)) 0
  rw [shMidF_eq, chBigF_eq]
  exact sinhK_spec hK fmaSq_good

/-- **`p0` is faithful.** -/
private theorem sinhF64_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) : SinhSpec64 (sinhF64 E) 0 :=
  sinhF64_spec' fun _ hx hl hhi => efKer64F_spec hI hx hl hhi

/-- **`p0` as a program is faithful.** -/
theorem sinhFn64_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) (name : String) : SinhSpec64 (sinhFn64 E name).run 0 := by
  rw [show (sinhFn64 E name).run = sinhF64 E from funext (sinhFn64_run E name)]
  exact sinhF64_spec hI

end Mathri.Sinh
