/-
The faithful core of `rootnf`: `pqMag` (`Mathri.Pow.pqMag`, the core of `powf_p0`) on the
exponent `yd = 1/(double)n` is within an ulp of `|x|^(1/n)`, with no axiom.

For `|n| = 1`, `yd = ±1` exactly and `Mathri.Pow.pqMag_p0` applies. For `|n| ≥ 2`, `yd` is within
`2^-51` of `1/n` (`ydOf_spec`), so `|yd·log2 X| < 77`: the core takes its middle path, where `E`
is within `2^-26·X^yd` of `X^yd` (`Mathri.Pow.pqCore_spec2`), and `X^yd = X^(1/n)·2^d` with
`|d| ≤ 150·2^-51`: `E` is within `2^-25·X^(1/n)` of `X^(1/n)`, which faithful rounding needs.
-/
module

public import Mathri.Pow.F32.P0.Mag
public import Mathri.Rootn.F32.Fn
import Mathri.Pow.F32.P0.Spec
import Mathri.Pow.F32.PownBig
import Mathri.Log2.F32.Spec
import Mathri.F64.Cvt
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Rootn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-! ## `yd = 1/(double)n` -/

private theorem toInt_ne {n : BitVec 64} (hn : n ≠ 0) : n.toInt ≠ 0 := by
  intro h; apply hn; exact BitVec.eq_of_toInt_eq (by rw [h]; rfl)

/-- `1/(double)n` is finite, within `2^-51` of `1/n`, and exact for `|n| = 1`. -/
theorem ydOf_spec {n : BitVec 64} (hn : n ≠ 0) :
    Fin64 (ydOf n) ∧ |val (ydOf n) - 1 / (n.toInt : ℝ)| ≤ 1 / 2 ^ 51 ∧
      (|n.toInt| = 1 → val (ydOf n) = 1 / (n.toInt : ℝ)) := by
  obtain ⟨hcf, hcv⟩ := cvt64_spec n
  obtain ⟨h1f, h1v⟩ := wOne64_spec
  have hm0 := toInt_ne hn
  have hm1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
  have hmp : 0 < |(n.toInt : ℝ)| := by linarith
  -- `N = (double)n`, at least `1` in magnitude
  have hNbig : 1 ≤ |val (cvt64F n)| := by
    by_cases hs : |n.toInt| < 2 ^ 53
    · rw [hcv, roundAt_of_onGrid (onGrid_int _ hs)]; exact hm1
    · obtain ⟨b1, b2, -⟩ := cvt_big n
      have hs' : (2 : ℝ) ^ 53 ≤ |(n.toInt : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast (not_lt.1 hs)
      rcases le_or_gt 0 (n.toInt : ℝ) with h | h
      · rw [abs_of_nonneg h] at hs'
        have := b1 hs'
        rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg h] at hs'
        have := b2 (by linarith)
        rw [abs_of_neg (by linarith)]; linarith
  have hN0 : val (cvt64F n) ≠ 0 := fun h => by rw [h, abs_zero] at hNbig; linarith
  have hq : |val (d64 wOne64) / val (cvt64F n)| ≤ 1 := by
    rw [h1v, abs_div, abs_one, div_le_one (by linarith)]; exact hNbig
  have hdf : Fin64 (ydOf n) := div_fin h1f hcf hN0 (hq.trans (by norm_num))
  have hdv : val (ydOf n) = Model.roundAt fmt (1 / val (cvt64F n)) := by
    have := div_val (a := d64 wOne64) hcf hdf
    rw [h1v] at this; exact this
  refine ⟨hdf, ?_, fun h1 => ?_⟩
  · rw [hdv]
    by_cases hs : |n.toInt| < 2 ^ 53
    · rw [hcv, roundAt_of_onGrid (onGrid_int _ hs)]
      have e := rn_err (1 / (n.toInt : ℝ))
      have : |1 / (n.toInt : ℝ)| ≤ 1 := by
        rw [abs_div, abs_one, div_le_one hmp]; exact hm1
      have : |1 / (n.toInt : ℝ)| / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 51 := by
        have := div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
        linarith
      linarith
    · have hs' : (2 : ℝ) ^ 53 ≤ |(n.toInt : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast (not_lt.1 hs)
      -- `|N| ≥ 2^53` as well
      obtain ⟨b1, b2, -⟩ := cvt_big n
      have hN53 : (2 : ℝ) ^ 53 ≤ |val (cvt64F n)| := by
        rcases le_or_gt 0 (n.toInt : ℝ) with h | h
        · rw [abs_of_nonneg h] at hs'
          have := b1 hs'
          rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_neg h] at hs'
          have := b2 (by linarith)
          rw [abs_of_neg (by linarith)]; linarith
      have hiN : |1 / val (cvt64F n)| ≤ 1 / 2 ^ 53 := by
        rw [abs_div, abs_one]; exact one_div_le_one_div_of_le (by norm_num) hN53
      have him : |1 / (n.toInt : ℝ)| ≤ 1 / 2 ^ 53 := by
        rw [abs_div, abs_one]; exact one_div_le_one_div_of_le (by norm_num) hs'
      have hr := rn_abs (1 / val (cvt64F n))
      have h3 : |1 / val (cvt64F n)| / 2 ^ 53 ≤ 1 / 2 ^ 53 := by
        have := div_le_div_of_nonneg_right hiN (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
        linarith
      calc |Model.roundAt fmt (1 / val (cvt64F n)) - 1 / (n.toInt : ℝ)|
          ≤ |Model.roundAt fmt (1 / val (cvt64F n))| + |1 / (n.toInt : ℝ)| := abs_sub _ _
        _ ≤ 1 / 2 ^ 51 := by linarith
  · have hs : |n.toInt| < 2 ^ 53 := by rw [h1]; norm_num
    have hNm : val (cvt64F n) = (n.toInt : ℝ) := by rw [hcv]; exact roundAt_of_onGrid (onGrid_int _ hs)
    have hi : 1 / (n.toInt : ℝ) = (n.toInt : ℝ) := by
      rcases abs_eq (zero_le_one' ℤ) |>.1 h1 with h | h <;> rw [h] <;> norm_num
    rw [hdv, hNm, hi]
    exact roundAt_of_onGrid (onGrid_int _ (by rw [h1]; norm_num))

/-! ## The core -/

/-- `|2^d - 1| ≤ 1/2^42` for `|d| ≤ 1/2^43`. -/
private theorem two_rpow_sub_one_43 {d : ℝ} (hd : |d| ≤ 1 / 2 ^ 43) :
    |(2 : ℝ) ^ d - 1| ≤ 1 / 2 ^ 42 := by
  obtain ⟨-, l2⟩ := Mathri.Real.ln2_mem
  have hL0 := Mathri.Real.log2_pos
  have hL : Real.log 2 ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have hdL : |d * Real.log 2| ≤ 7 / 10 / 2 ^ 43 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |d| * Real.log 2 ≤ 1 / 2 ^ 43 * (7 / 10) := mul_le_mul hd hL hL0.le (by positivity)
      _ = 7 / 10 / 2 ^ 43 := by ring
  rw [Mathri.Real.two_rpow_eq]
  have := Real.abs_exp_sub_one_le (hdL.trans (by norm_num))
  linarith

private theorem max32_eq' : max32 = 340282346638528859811704183484516925440 := by
  rw [max32_def]; norm_num

/-- The word the faithful cores return, from `t` and `E(t)`. -/
def magWord (t : Binary64) (e : Binary64 → Binary64) : BitVec 32 :=
  if decide (t < f64w wM151) then 0#32
  else if decide (t < f64w w128) then wordOf (rndF (e t))
  else 0x7f800000#32

set_option maxRecDepth 8000 in
/-- **The faithful word**, for a target `R > 0`: `+0` below `-151` where `R ≤ 2^-149`, `+∞` from
`128` up where `R` is within an ulp of the largest finite value or above, `RN32(E)` in between
where `E` is within `2^-25·R` of `R`. -/
theorem magWord_close {t : Binary64} {e : Binary64 → Binary64} {R : ℝ} (hR0 : 0 < R)
    (htf : Fin64 t) (hlo : val t < -151 → R ≤ 2 ^ (-149 : ℤ))
    (hhi : 128 ≤ val t → max32 < R + F32.ulp R)
    (hmid : -151 ≤ val t → val t < 128 → Fin64 (e t) ∧ |val (e t) - R| ≤ 1 / 2 ^ 25 * R) :
    (magWord t e).toNat < 2 ^ 31 ∧ Close32 (ofW32 (magWord t e)) R 0 := by
  have hu := F32.ulp_ge R
  rw [abs_of_pos hR0] at hu
  obtain ⟨c, hc, huc, -, -⟩ := F32.ulp_spec R
  have hinf : infOf32 R = ofW32 0x7f800000#32 := by
    unfold infOf32; rw [ite_eq_right (not_lt.2 hR0.le)]; rfl
  obtain ⟨hM151f, hM151⟩ := wM151_spec
  obtain ⟨h128f, h128⟩ := w128_spec
  unfold magWord
  by_cases h1 : t < f64w wM151
  · rw [lt_iff htf hM151f, hM151] at h1
    simp only [decide_eq_true (show t < f64w wM151 from (lt_iff htf hM151f).2 (by
      rw [hM151]; exact h1)), ite_true, BitVec.toNat_ofNat]
    refine ⟨by norm_num, Or.inl ⟨zero_w32.1, ?_⟩⟩
    rw [zero_w32.2, zero_sub, abs_neg, abs_of_pos hR0, zpow_zero, one_mul, huc]
    exact (hlo h1).trans (zpow_le_zpow_right₀ (by norm_num) hc)
  · have h1' : -151 ≤ val t := by
      rw [lt_iff htf hM151f, hM151] at h1; exact not_lt.1 h1
    simp only [decide_eq_false h1, Bool.false_eq_true, ite_false]
    by_cases h2 : t < f64w w128
    · have h2' : val t < 128 := by rw [lt_iff htf h128f, h128] at h2; exact h2
      simp only [decide_eq_true h2, ite_true]
      obtain ⟨hEf, hEb⟩ := hmid h1' h2'
      generalize e t = e' at hEf hEb
      have hEb' := abs_le.1 hEb
      have hε : 1 / 2 ^ 25 * R ≤ F32.ulp R / 2 := by
        have := F32.half_ulp_rel R
        rw [abs_of_pos hR0] at this
        have h25 : (1 / 2 ^ 25 : ℝ) = 2 ^ (-25 : ℤ) := by norm_num
        rw [h25]; exact this
      have he0 : 0 < val e' := by
        have : 1 / 2 ^ 25 * R < R := by nlinarith only [hR0]
        linarith only [hEb'.1, this]
      have hw : (wordOf (rndF e')).toNat = ExecFloat.Binary.toNatBits (rndF e') := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (F32.bits32_lt _)
      have hofw : ofW32 (wordOf (rndF e')) = rndF e' := by
        show ExecFloat.Binary.ofNatBits (wordOf (rndF e')).toNat = _
        rw [hw]; exact ExecFloat.Binary.ofNatBits_toNatBits _
      rw [hofw, hw]
      refine ⟨rnd_bits_pos hEf he0, ?_⟩
      by_cases hzl : val e' < 340282356779733661637539395458142568448
      · obtain ⟨f1, v1⟩ := rnd_spec_ovf hEf he0.le hzl
        refine Or.inl ⟨f1, ?_⟩
        rw [v1, zpow_zero, one_mul]
        exact F32.faithful (hEb.trans hε)
      · right
        refine ⟨by rw [rnd_inf hEf (not_lt.1 hzl), hinf]; rfl, ?_⟩
        rw [abs_of_pos hR0, max32_eq', zpow_zero, one_mul]
        have hul : 0 ≤ F32.ulp R := le_trans (by positivity) hu
        have : (1 + 1 / 2 ^ 25) * R ≥ 340282356779733661637539395458142568448 := by
          linarith only [hEb'.2, not_lt.1 hzl]
        nlinarith only [this, hul, hR0]
    · have h2' : 128 ≤ val t := by rw [lt_iff htf h128f, h128] at h2; exact not_lt.1 h2
      simp only [decide_eq_false h2, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
      refine ⟨by norm_num, Or.inr ⟨hinf.symm, ?_⟩⟩
      rw [abs_of_pos hR0, zpow_zero, one_mul]
      exact hhi h2'

/-- The three cases of a core on `X = |x| > 0` and an exponent `Y`, with `E` within `2^-26·X^Y`
(`Mathri.Pow.pqCore_spec2`, `Mathri.Pow.pwCore_specG`). -/
def CoreSpec (X Y : ℝ) (t : Binary64) (e : Binary64 → Binary64) : Prop :=
  Fin64 t ∧ (val t < -151 → X ^ Y < 2 ^ (-150 : ℤ)) ∧ (128 ≤ val t → ovf32 ≤ X ^ Y) ∧
    (-151 ≤ val t → val t < 128 → Fin64 (e t) ∧ |val (e t) - X ^ Y| ≤ 1 / 2 ^ 26 * X ^ Y)

set_option maxRecDepth 8000 in
/-- **The faithful root.** A core with `CoreSpec` on the exponent `1/(double)n` gives a word below
`2^31` within an ulp of `X^(1/n)`, or `+∞` past the largest finite value. -/
theorem rootWord_p0 {X : ℝ} (hx0 : 0 < X) (hℓ : |Real.logb 2 X| ≤ 150) {n : BitVec 64}
    (hn : n ≠ 0) {t : Binary64} {e : Binary64 → Binary64}
    (hc : CoreSpec X (val (ydOf n)) t e) :
    (magWord t e).toNat < 2 ^ 31 ∧ Close32 (ofW32 (magWord t e)) (X ^ ((1 : ℝ) / n.toInt)) 0 := by
  obtain ⟨-, hyb, hy1⟩ := ydOf_spec hn
  obtain ⟨htf, hlo, hhi, hmid⟩ := hc
  set R := X ^ ((1 : ℝ) / n.toInt) with hRd
  have hR0 : 0 < R := Real.rpow_pos_of_pos hx0 _
  by_cases h1 : |n.toInt| = 1
  · have hv := hy1 h1
    rw [hv] at hlo hhi hmid
    refine magWord_close hR0 htf (fun h => (hlo h).le.trans
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) (fun h => ?_) (fun a b => ?_)
    · have := hhi h
      have hu : 0 ≤ F32.ulp R := le_trans (by positivity) (F32.ulp_ge R)
      have : max32 < ovf32 := by rw [max32_def, ovf32_def]; norm_num
      linarith
    · obtain ⟨f, b⟩ := hmid a b
      exact ⟨f, b.trans (mul_le_mul_of_nonneg_right (by norm_num) hR0.le)⟩
  -- `|n| ≥ 2`: the middle path
  have hm2 : (2 : ℝ) ≤ |(n.toInt : ℝ)| := by
    have h0 := toInt_ne hn
    have : (2 : ℤ) ≤ |n.toInt| := by
      have := Int.one_le_abs h0; omega
    rw [← Int.cast_abs]; exact_mod_cast this
  have him : |1 / (n.toInt : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_one]; exact one_div_le_one_div_of_le (by norm_num) hm2
  set Y := val (ydOf n) with hYd
  have hya : |Y| ≤ 51 / 100 := by
    have := abs_sub_abs_le_abs_sub Y (1 / (n.toInt : ℝ))
    have : (1 : ℝ) / 2 ^ 51 ≤ 1 / 100 := by norm_num
    linarith
  set ℓ := Real.logb 2 X with hℓd
  have hXY : X ^ Y = (2 : ℝ) ^ (Y * ℓ) := rpow_eq_two_rpow hx0 Y
  have hYl : |Y * ℓ| ≤ 77 := by
    rw [abs_mul]
    calc |Y| * |ℓ| ≤ 51 / 100 * 150 := mul_le_mul hya hℓ (abs_nonneg _) (by norm_num)
      _ ≤ 77 := by norm_num
  have hlow : (2 : ℝ) ^ (-77 : ℤ) ≤ X ^ Y := by
    rw [hXY, ← Mathri.Real.two_rpow_int]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith [(abs_le.1 hYl).1])
  have hhigh : X ^ Y ≤ 2 ^ (77 : ℤ) := by
    rw [hXY, ← Mathri.Real.two_rpow_int]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith [(abs_le.1 hYl).2])
  have hRY : X ^ Y = R * 2 ^ ((Y - 1 / (n.toInt : ℝ)) * ℓ) := by
    rw [hXY, hRd, rpow_eq_two_rpow hx0, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have hd : |(Y - 1 / (n.toInt : ℝ)) * ℓ| ≤ 1 / 2 ^ 43 := by
    rw [abs_mul]
    calc |Y - 1 / (n.toInt : ℝ)| * |ℓ| ≤ 1 / 2 ^ 51 * 150 := mul_le_mul hyb hℓ (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 2 ^ 43 := by norm_num
  have hs := two_rpow_sub_one_43 hd
  generalize (2 : ℝ) ^ ((Y - 1 / (n.toInt : ℝ)) * ℓ) = q at hRY hs
  have hq := abs_le.1 hs
  have hq1 : R * q ≤ R * (1 + 1 / 2 ^ 42) := mul_le_mul_of_nonneg_left (by linarith) hR0.le
  have hq2 : R * (1 - 1 / 2 ^ 42) ≤ R * q := mul_le_mul_of_nonneg_left (by linarith) hR0.le
  refine magWord_close hR0 htf (fun h => ?_) (fun h => ?_) (fun a b => ?_)
  · have := hlo h
    have : (2 : ℝ) ^ (-150 : ℤ) < 2 ^ (-77 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  · have := hhi h
    have : (2 : ℝ) ^ (77 : ℤ) < ovf32 := by rw [ovf32_def]; norm_num
    linarith
  · obtain ⟨hEf, hEb⟩ := hmid a b
    refine ⟨hEf, ?_⟩
    have hEb' := abs_le.1 hEb
    rw [hRY] at hEb'
    have h3 : 1 / 2 ^ 26 * (R * q) ≤ 1 / 2 ^ 26 * (R * (1 + 1 / 2 ^ 42)) :=
      mul_le_mul_of_nonneg_left hq1 (by norm_num)
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith only [hEb'.1, hEb'.2, hq1, hq2, h3, hR0]

/-- **The faithful core of `rootnf` with FMA** (`Mathri.Pow.pqMag`). -/
theorem rootMag_p0 {c1 c2 c3 c4 e1 e2 e3 : ℚ} (hL : PqLInst c1 c2 c3 c4) (hE : PqEInst e1 e2 e3)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax)) {n : BitVec 64}
    (hn : n ≠ 0) :
    (pqMag ax (ydOf n)).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (pqMag ax (ydOf n))) (F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)) 0 := by
  obtain ⟨hyf, hyb, -⟩ := ydOf_spec hn
  have hy : |val (ydOf n)| ≤ 2 ^ (128 : ℤ) := by
    have : |1 / (n.toInt : ℝ)| ≤ 1 := by
      have h1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (toInt_ne hn)
      rw [abs_div, abs_one, div_le_one (by linarith)]; exact h1
    have := abs_sub_abs_le_abs_sub (val (ydOf n)) (1 / (n.toInt : ℝ))
    have h2 : (1 : ℝ) + 1 / 2 ^ 51 ≤ 2 ^ (128 : ℤ) := by norm_num
    linarith
  exact rootWord_p0 hx0 (Mathri.Log2.abs_logb2_le hxf hx0) hn
    (t := ydOf n * pqLog (ofW32 ax)) (e := pqE) (pqCore_spec2 hL hE hxf hx0 hyf hy)

end Mathri.Rootn
