/-
The error of `powf`'s core (`Mathri.Pow.pwMag`) before its tail.

With `X = |x|` and `Y` the exponent, `ℓ = log2 X`, the kernel of `log2f` gives `L` within
`7·2^-53·|ℓ| + 8η` of `ℓ` (`Mathri.Log2.l2Ker_spec`), and `t = RN(Y·L)`. For `|Y| ≤ 2^128`
(`pw_t_real`):

* `-151 ≤ t < 128`: `|t - Y·ℓ| ≤ 2^-42` (`|Y·L| ≤ 152`, so `|Y·ℓ| ≤ 153`);
* `t < -151`: `Y·ℓ < -150.9`, so `X^Y < 2^-150`, which rounds to `+0`;
* `t ≥ 128`: `Y·ℓ ≥ 128 - 2^-42`, so `X^Y` is beyond the overflow threshold.

On the middle range the exponential `E` of `exp2f`'s core is within `3·2^-53·2^t` of `2^t`
(`Mathri.Pow.pwE_spec`), so within `2^-41·X^Y` of `X^Y = 2^(Y·ℓ)` (`pwCore_spec`).
-/
module

public import Mathri.Pow.F32.Red
public import Mathri.Pow.Spec
public import Mathri.Log2.F32.Spec
import Mathri.Real.Exp2
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The real part of the bound on `t`. -/
private theorem pw_t_real {u η Y ℓ L tv : ℝ} (hu : u = 1 / 2 ^ 53) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2 ^ 200)
    (hL : |L - ℓ| ≤ 7 * u * |ℓ| + 8 * η) (hY : |Y| ≤ 2 ^ 128)
    (ht : |tv - Y * L| ≤ u * |Y * L| + η) :
    (-151 ≤ tv → tv < 128 → |tv - Y * ℓ| ≤ 1 / 2 ^ 42) ∧
      (tv < -151 → Y * ℓ < -150.9) ∧ (128 ≤ tv → 128 - 1 / 2 ^ 42 ≤ Y * ℓ) := by
  -- `|Y·L - Y·ℓ| ≤ 7u·|Y·ℓ| + ε0`
  have hε0 : |Y| * (8 * η) ≤ 1 / 2 ^ 60 := by
    have h1 : |Y| * (8 * η) ≤ 2 ^ 128 * (8 * (1 / 2 ^ 200)) :=
      mul_le_mul hY (by linarith) (by positivity) (by positivity)
    have h2 : (2 : ℝ) ^ 128 * (8 * (1 / 2 ^ 200)) ≤ 1 / 2 ^ 60 := by norm_num
    linarith
  have hd : |Y * L - Y * ℓ| ≤ 7 * u * |Y * ℓ| + 1 / 2 ^ 60 := by
    rw [← mul_sub, abs_mul]
    have := mul_le_mul_of_nonneg_left hL (abs_nonneg Y)
    rw [mul_add] at this
    have e : |Y| * (7 * u * |ℓ|) = 7 * u * |Y * ℓ| := by rw [abs_mul]; ring
    linarith
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  have hu0 : 0 ≤ u := by positivity
  refine ⟨fun h1 h2 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · -- `|Y·L| ≤ 152`, then `|Y·ℓ| ≤ 153`
    have hYL : |Y * L| ≤ 152 := by
      by_contra hc
      push Not at hc
      rcases le_or_gt 0 (Y * L) with h0 | h0
      · rw [abs_of_nonneg h0] at ht1 hc
        rw [hu] at ht1; nlinarith
      · rw [abs_of_neg h0] at ht2 hc
        rw [hu] at ht2; nlinarith
    have hYl : |Y * ℓ| ≤ 153 := by
      have := abs_sub_abs_le_abs_sub (Y * ℓ) (Y * L)
      rw [abs_sub_comm] at this
      have : |Y * ℓ| * (1 - 7 * u) ≤ 152 + 1 / 2 ^ 60 := by nlinarith
      rw [hu] at this; nlinarith
    rw [abs_le]
    rw [hu] at ht1 ht2 hd1 hd2
    have h3 : 0 ≤ |Y * L| := abs_nonneg _
    have h4 : 0 ≤ |Y * ℓ| := abs_nonneg _
    constructor <;> nlinarith
  · by_contra hc
    push Not at hc
    rcases le_or_gt 0 (Y * ℓ) with h0 | h0
    · rw [abs_of_nonneg h0] at hd1
      rcases le_or_gt 0 (Y * L) with h5 | h5
      · rw [abs_of_nonneg h5] at ht1; rw [hu] at ht1; nlinarith
      · rw [abs_of_neg h5] at ht1; rw [hu] at ht1 hd1; nlinarith
    · rw [abs_of_neg h0] at hd1
      rcases le_or_gt 0 (Y * L) with h5 | h5
      · rw [abs_of_nonneg h5] at ht1; rw [hu] at ht1; nlinarith
      · rw [abs_of_neg h5] at ht1; rw [hu] at ht1 hd1; nlinarith
  · by_contra hc
    push Not at hc
    rcases le_or_gt 0 (Y * ℓ) with h0 | h0
    · rw [abs_of_nonneg h0] at hd2
      rcases le_or_gt 0 (Y * L) with h5 | h5
      · rw [abs_of_nonneg h5] at ht2; rw [hu] at ht2 hd2; nlinarith
      · rw [abs_of_neg h5] at ht2; rw [hu] at ht2; nlinarith
    · rw [abs_of_neg h0] at hd2
      rcases le_or_gt 0 (Y * L) with h5 | h5
      · rw [abs_of_nonneg h5] at ht2; rw [hu] at ht2 hd2; nlinarith
      · rw [abs_of_neg h5] at ht2; rw [hu] at ht2; nlinarith

/-- `X^Y = 2^(Y·log2 X)` for `X > 0`. -/
theorem rpow_eq_two_rpow {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    X ^ Y = (2 : ℝ) ^ (Y * Real.logb 2 X) := by
  rw [Real.rpow_def_of_pos hX, Mathri.Real.two_rpow_eq, Real.logb]
  congr 1
  field_simp [(Mathri.Real.log2_pos).ne']

/-- `|2^d - 1| ≤ 2^-42·1.4` for `|d| ≤ 2^-42`. -/
private theorem two_rpow_sub_one_42 {d : ℝ} (hd : |d| ≤ 1 / 2 ^ 42) :
    |(2 : ℝ) ^ d - 1| ≤ 14 / 10 / 2 ^ 42 := by
  obtain ⟨-, l2⟩ := Mathri.Real.ln2_mem
  have hL0 := Mathri.Real.log2_pos
  have hL : Real.log 2 ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have hdL : |d * Real.log 2| ≤ 7 / 10 / 2 ^ 42 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |d| * Real.log 2 ≤ 1 / 2 ^ 42 * (7 / 10) :=
          mul_le_mul hd hL hL0.le (by positivity)
      _ = 7 / 10 / 2 ^ 42 := by ring
  rw [Mathri.Real.two_rpow_eq]
  have := Real.abs_exp_sub_one_le (hdL.trans (by norm_num))
  linarith

/-- `t = Y·L` against `Y·log2 X`, on `X = |x| > 0` and an exponent `|Y| ≤ 2^128`, for the kernel
of `log2f`. -/
theorem pwT_spec {W : Mathri.Log2.L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ}
    (hL : Mathri.Log2.L2Inst W a1 a2 a3 a4 a5 a6 a7) {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax))
    (hx0 : 0 < F32.val (ofW32 ax)) {yd : Binary64} (hyf : Fin64 yd)
    (hy : |val yd| ≤ 2 ^ (128 : ℤ)) :
    let X := F32.val (ofW32 ax)
    let t := pwT (Mathri.Log2.l2KerF W) ax yd
    let Yℓ := val yd * Real.logb 2 X
    Fin64 t ∧ (-151 ≤ val t → val t < 128 → |val t - Yℓ| ≤ 1 / 2 ^ 42) ∧
      (val t < -151 → Yℓ < -150.9) ∧ (128 ≤ val t → 128 - 1 / 2 ^ 42 ≤ Yℓ) := by
  intro X t
  set ℓ := Real.logb 2 X with hℓd
  set Y := val yd with hYd
  obtain ⟨hLf, hLb⟩ := Mathri.Log2.l2Ker_spec hL hxf hx0
  set L := val (Mathri.Log2.l2KerF W (ofW32 ax)) with hLd
  have hℓ := Mathri.Log2.abs_logb2_le hxf hx0
  have hLb' : |L - ℓ| ≤ 7 * u * |ℓ| + 8 * η := by
    refine hLb.trans ?_
    have : (if |X - 1| < 1 / 32 then (7 : ℝ) else 7 / 4) ≤ 7 := by split_ifs <;> norm_num
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ u))
      (abs_nonneg ℓ)
    linarith
  have hLa : |L| ≤ 151 := by
    have := abs_sub_abs_le_abs_sub L ℓ
    have : 7 * u * |ℓ| + 8 * η ≤ 1 := by
      have : 7 * u * |ℓ| ≤ 7 * u * 150 := mul_le_mul_of_nonneg_left hℓ (by positivity)
      have h2 : 7 * u * 150 + 8 * η ≤ 1 := by norm_num
      linarith
    linarith
  -- t
  have htf : Fin64 t := mul_fin hyf hLf (by
    rw [abs_mul]
    calc |Y| * |L| ≤ 2 ^ (128 : ℤ) * 151 := mul_le_mul hy hLa (abs_nonneg _) (by positivity)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num)
  have htv : |val t - Y * L| ≤ u * |Y * L| + η := by
    show |val (yd * Mathri.Log2.l2KerF W (ofW32 ax)) - Y * L| ≤ _
    rw [mul_val htf]; exact roundAt_err _
  have hu' : u = 1 / 2 ^ 53 := by norm_num
  have hη' : η ≤ 1 / 2 ^ 200 := by norm_num
  have hy' : |Y| ≤ 2 ^ 128 := by rw [show (2 : ℝ) ^ 128 = 2 ^ (128 : ℤ) by norm_num]; exact hy
  exact ⟨htf, pw_t_real hu' (by positivity) hη' hLb' hy' htv⟩

/-- The three cases of the core on `X = |x| > 0` and an exponent `|Y| ≤ 2^128`, for the kernel of
`log2f` and the core of `exp2f`. -/
theorem pwCore_spec {W : Mathri.Log2.L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ}
    (hL : Mathri.Log2.L2Inst W a1 a2 a3 a4 a5 a6 a7) {E : E2Words} {c1 c2 c3 c4 c5 : ℚ}
    (hE : E2Inst E c1 c2 c3 c4 c5) {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax))
    (hx0 : 0 < F32.val (ofW32 ax)) {yd : Binary64} (hyf : Fin64 yd)
    (hy : |val yd| ≤ 2 ^ (128 : ℤ)) :
    let X := F32.val (ofW32 ax)
    let t := pwT (Mathri.Log2.l2KerF W) ax yd
    Fin64 t ∧ (val t < -151 → X ^ val yd < 2 ^ (-150 : ℤ)) ∧
      (128 ≤ val t → ovf32 ≤ X ^ val yd) ∧
      (-151 ≤ val t → val t < 128 →
        Fin64 (pwE E t) ∧ |val (pwE E t) - X ^ val yd| ≤ 1 / 2 ^ 41 * X ^ val yd) := by
  intro X t
  set ℓ := Real.logb 2 X with hℓd
  set Y := val yd with hYd
  obtain ⟨htf, hmid, hlo, hhi⟩ := pwT_spec hL hxf hx0 hyf hy
  have hXY : X ^ Y = (2 : ℝ) ^ (Y * ℓ) := rpow_eq_two_rpow hx0 Y
  refine ⟨htf, fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · rw [hXY]
    have := hlo h
    calc (2 : ℝ) ^ (Y * ℓ) < 2 ^ ((-150 : ℤ) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith)
      _ = 2 ^ (-150 : ℤ) := Mathri.Real.two_rpow_int _
  · rw [hXY]
    have := hhi h
    have h1 : (2 : ℝ) ^ ((128 : ℤ) : ℝ) * 2 ^ (-(1 / 2 ^ 42 : ℝ)) ≤ 2 ^ (Y * ℓ) := by
      rw [← Mathri.Real.two_rpow_add]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have h2 := two_rpow_sub_one_42 (d := -(1 / 2 ^ 42 : ℝ)) (by rw [abs_neg, abs_of_pos (by norm_num)])
    rw [Mathri.Real.two_rpow_int] at h1
    -- keep `norm_num` away from the power: it would take a `2^42`-th root
    generalize (2 : ℝ) ^ (-(1 / 2 ^ 42 : ℝ)) = q at h1 h2
    generalize (2 : ℝ) ^ (Y * ℓ) = P at h1 ⊢
    have h3 : 1 - 14 / 10 / 2 ^ 42 ≤ q := by
      have := (abs_le.1 h2).1; linarith
    have h4 : ovf32 ≤ (2 : ℝ) ^ (128 : ℤ) * (1 - 14 / 10 / 2 ^ 42) := by
      rw [ovf32_def]; norm_num
    have h5 : (2 : ℝ) ^ (128 : ℤ) * (1 - 14 / 10 / 2 ^ 42) ≤ (2 : ℝ) ^ (128 : ℤ) * q :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  · obtain ⟨hEf, hEb⟩ := pwE_spec hE htf h1 h2
    refine ⟨hEf, ?_⟩
    have hd := hmid h1 h2
    set d := val t - Y * ℓ with hdd
    have h2t : (2 : ℝ) ^ val t = 2 ^ (Y * ℓ) * 2 ^ d := by
      rw [← Mathri.Real.two_rpow_add]; congr 1; ring
    have hs := two_rpow_sub_one_42 hd
    rw [hXY]
    set P := (2 : ℝ) ^ (Y * ℓ) with hPd
    have hP0 : 0 < P := Mathri.Real.two_rpow_pos _
    rw [h2t] at hEb
    have hq1 : |P * 2 ^ d - P| ≤ P * (14 / 10 / 2 ^ 42) := by
      rw [show P * 2 ^ d - P = P * (2 ^ d - 1) by ring, abs_mul, abs_of_pos hP0]
      exact mul_le_mul_of_nonneg_left hs hP0.le
    have hq2 : P * 2 ^ d ≤ P * (1 + 14 / 10 / 2 ^ 42) := by
      have := (abs_le.1 hs).2
      exact mul_le_mul_of_nonneg_left (by linarith) hP0.le
    have e : val (pwE E t) - P = (val (pwE E t) - P * 2 ^ d) + (P * 2 ^ d - P) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h3 : 3 / 2 ^ 53 * (P * 2 ^ d) ≤ 3 / 2 ^ 53 * (P * (1 + 14 / 10 / 2 ^ 42)) :=
      mul_le_mul_of_nonneg_left hq2 (by positivity)
    nlinarith

/-- The thresholds of the core, `-151` and `128`, as binary64. -/
theorem wM151_spec : Fin64 (f64w wM151) ∧ val (f64w wM151) = -151 := by
  refine ⟨by decide, ?_⟩
  rw [show f64w wM151 = (ExecFloat.Binary.ofNatBits 0xc062e00000000000 : Binary64) from rfl,
    val_of_word _ (by decide) (by decide)]
  have : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0xc062e00000000000 : Binary64) =
    0xc062e00000000000 := by decide
  rw [this]; norm_num

theorem w128_spec : Fin64 (f64w w128) ∧ val (f64w w128) = 128 := by
  refine ⟨by decide, ?_⟩
  rw [show f64w w128 = (ExecFloat.Binary.ofNatBits 0x4060000000000000 : Binary64) from rfl,
    val_of_word _ (by decide) (by decide)]
  have : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x4060000000000000 : Binary64) =
    0x4060000000000000 := by decide
  rw [this]; norm_num

end Mathri.Pow
