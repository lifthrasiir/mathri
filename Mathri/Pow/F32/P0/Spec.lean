/-
The faithful binary32 powers: the core with the tail `RN32(E)` gives a magnitude word within an
ulp of `|x|^y` (`pwMag_p0`), below `2^31` so that the shells can set the sign.
-/
module

public import Mathri.Pow.F32.Kernel
public import Mathri.Pow.F32.ShellN
public import Mathri.Pow.F32.ShellR
public import Mathri.Pow.F32.PownBig
public import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.Exp2 (E2Words E2Inst)

set_option exponentiation.threshold 2000

theorem zero_w32 : F32.Fin32 (ofW32 0#32) ∧ F32.val (ofW32 0#32) = 0 := by
  have := of_toRat32' (v := ofW32 0#32) (q := 0) (by decide +kernel)
  simpa using this

theorem ovf32_eq : ovf32 = 340282356779733661637539395458142568448 := by rw [ovf32_def]; norm_num

private theorem max32_eq : max32 = 340282346638528859811704183484516925440 := by rw [max32_def]; norm_num

set_option maxRecDepth 8000 in
/-- **The faithful magnitude.** On finite `X = |x| > 0` and `|Y| ≤ 2^128`, the core with the tail
`RN32(E)` returns a word below `2^31` within an ulp of `X^Y`, or `+∞` past the largest finite
value. -/
private theorem pwMag_p0 {W : Mathri.Log2.L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ}
    (hL : Mathri.Log2.L2Inst W a1 a2 a3 a4 a5 a6 a7) {E : E2Words} {c1 c2 c3 c4 c5 : ℚ}
    (hE : E2Inst E c1 c2 c3 c4 c5) {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax))
    (hx0 : 0 < F32.val (ofW32 ax)) {yd : Binary64} (hyf : Fin64 yd)
    (hy : |val yd| ≤ 2 ^ (128 : ℤ)) :
    (pwMag (Mathri.Log2.l2KerF W) E pwTailP0 ax yd).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (pwMag (Mathri.Log2.l2KerF W) E pwTailP0 ax yd))
        (F32.val (ofW32 ax) ^ val yd) 0 := by
  obtain ⟨htf, hlo, hhi, hmid⟩ := pwCore_spec hL hE hxf hx0 hyf hy
  have hR0 : 0 < F32.val (ofW32 ax) ^ val yd := Real.rpow_pos_of_pos hx0 _
  generalize F32.val (ofW32 ax) ^ val yd = R at hlo hhi hmid hR0 ⊢
  have hu := F32.ulp_ge R
  rw [abs_of_pos hR0] at hu
  obtain ⟨c, hc, huc, -, -⟩ := F32.ulp_spec R
  have hinf : infOf32 R = ofW32 0x7f800000#32 := by
    unfold infOf32; rw [ite_eq_right (not_lt.2 hR0.le)]; rfl
  obtain ⟨hM151f, hM151⟩ := wM151_spec
  obtain ⟨h128f, h128⟩ := w128_spec
  unfold pwMag
  simp only []
  generalize pwT (Mathri.Log2.l2KerF W) ax yd = t at htf hlo hhi hmid ⊢
  by_cases h1 : t < f64w wM151
  · -- `+0`
    rw [lt_iff htf hM151f, hM151] at h1
    simp only [decide_eq_true (show t < f64w wM151 from (lt_iff htf hM151f).2 (by
      rw [hM151]; exact h1)), ite_true, BitVec.toNat_ofNat]
    refine ⟨by norm_num, Or.inl ⟨zero_w32.1, ?_⟩⟩
    rw [zero_w32.2, zero_sub, abs_neg, abs_of_pos hR0, zpow_zero, one_mul, huc]
    have := hlo h1
    calc R ≤ 2 ^ (-150 : ℤ) := this.le
      _ ≤ 2 ^ (-149 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
  · have h1' : -151 ≤ val t := by
      rw [lt_iff htf hM151f, hM151] at h1; exact not_lt.1 h1
    simp only [decide_eq_false h1, Bool.false_eq_true, ite_false]
    by_cases h2 : t < f64w w128
    · have h2' : val t < 128 := by rw [lt_iff htf h128f, h128] at h2; exact h2
      simp only [decide_eq_true h2, ite_true, pwTailP0]
      obtain ⟨hEf, hEb⟩ := hmid h1' h2'
      generalize pwE E t = e at hEf hEb
      have hEb' := abs_le.1 hEb
      have hε : 1 / 2 ^ 41 * R ≤ F32.ulp R / 2 := by
        have := F32.half_ulp_rel R
        rw [abs_of_pos hR0] at this
        have h25 : (1 / 2 ^ 41 : ℝ) ≤ 2 ^ (-25 : ℤ) := by norm_num
        nlinarith only [this, h25, hR0]
      have he0 : 0 < val e := by
        have : 1 / 2 ^ 41 * R < R := by nlinarith only [hR0]
        linarith only [hEb'.1, this]
      have hw : (wordOf (rndF e)).toNat = ExecFloat.Binary.toNatBits (rndF e) := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (F32.bits32_lt _)
      have hofw : ofW32 (wordOf (rndF e)) = rndF e := by
        show ExecFloat.Binary.ofNatBits (wordOf (rndF e)).toNat = _
        rw [hw]; exact ExecFloat.Binary.ofNatBits_toNatBits _
      rw [hofw, hw]
      refine ⟨rnd_bits_pos hEf he0, ?_⟩
      by_cases hzl : val e < 340282356779733661637539395458142568448
      · obtain ⟨f1, v1⟩ := rnd_spec_ovf hEf he0.le hzl
        refine Or.inl ⟨f1, ?_⟩
        rw [v1, zpow_zero, one_mul]
        exact F32.faithful (hEb.trans hε)
      · right
        refine ⟨by rw [rnd_inf hEf (not_lt.1 hzl), hinf]; rfl, ?_⟩
        rw [abs_of_pos hR0, max32_eq, zpow_zero, one_mul]
        have hul : 0 ≤ F32.ulp R := le_trans (by positivity) hu
        have : (1 + 1 / 2 ^ 41) * R ≥ 340282356779733661637539395458142568448 := by
          linarith only [hEb'.2, not_lt.1 hzl]
        nlinarith only [this, hul, hR0]
    · -- `+∞`
      have h2' : 128 ≤ val t := by rw [lt_iff htf h128f, h128] at h2; exact not_lt.1 h2
      simp only [decide_eq_false h2, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
      refine ⟨by norm_num, Or.inr ⟨hinf.symm, ?_⟩⟩
      have := hhi h2'
      rw [abs_of_pos hR0, max32_eq, zpow_zero, one_mul]
      rw [ovf32_eq] at this
      have hul : 0 ≤ F32.ulp R := le_trans (by positivity) hu
      linarith only [this, hul]

/-! ## Signs and the exact `1` -/

theorem toNatBits_ofW32 (m : BitVec 32) : ExecFloat.Binary.toNatBits (ofW32 m) = m.toNat :=
  ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 32; exact m.isLt)

/-- Setting the sign bit of a word below `2^31` negates. -/
theorem ofW32_or_sign {m : BitVec 32} (hm : m.toNat < 2 ^ 31) :
    ofW32 (m ||| 0x80000000#32) = -ofW32 m := by
  rw [← F32.ofNatBits_xor_sign, toNatBits_ofW32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  show ExecFloat.Binary.ofNatBits (m ||| 0x80000000#32).toNat = _
  congr 2
  rw [F32.xor_sign_eq_add m hm, BitVec.add_eq_or_of_and_eq_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow,
    Nat.testBit_lt_two_pow hm]
  rfl

private theorem ulp32_neg (v : ℝ) : F32.ulp (-v) = F32.ulp v := by
  unfold F32.ulp Model.ulpAt
  rw [← FloatLib.Floats.Formats.Flocq.ulp_abs, abs_neg, FloatLib.Floats.Formats.Flocq.ulp_abs]

private theorem close32_one : Close32 (ExecFloat.Binary.ofNatBits 0x3f800000) 1 0 := by
  have h := of_toRat32' (v := (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32)) (q := 1)
    (by decide +kernel)
  refine Or.inl ⟨h.1, ?_⟩
  rw [h.2, Rat.cast_one, sub_self, abs_zero]
  have := F32.ulp_ge 1
  positivity

private theorem close32_neg {m : BitVec 32} {r : ℝ} {p : ℤ} (hm : m.toNat < 2 ^ 31) (hr0 : r ≠ 0)
    (h : Close32 (ofW32 m) r p) : Close32 (ofW32 (m ||| 0x80000000#32)) (-r) p := by
  rw [ofW32_or_sign hm]
  rcases h with ⟨hf, hb⟩ | ⟨hi, hb⟩
  · refine Or.inl ⟨F32.neg_fin hf, ?_⟩
    rw [F32.val_neg hf, ulp32_neg, show -F32.val (ofW32 m) - -r = -(F32.val (ofW32 m) - r) by ring,
      abs_neg]
    exact hb
  · have hr : 0 < r := by
      rcases lt_or_gt_of_ne hr0 with h | h
      · exfalso
        have := congrArg ExecFloat.Binary.toNatBits hi
        rw [toNatBits_ofW32] at this
        unfold infOf32 at this
        rw [ite_eq_left h] at this
        have : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0xff800000 : Binary32) = 0xff800000 :=
          by decide
        omega
      · exact h
    refine Or.inr ⟨?_, by rw [abs_neg, ulp32_neg]; exact hb⟩
    rw [hi]
    unfold infOf32
    rw [ite_eq_right (not_lt.2 hr.le), ite_eq_left (by linarith)]
    decide

/-- **`powf` within an ulp**, with no axiom. -/
theorem powf_p0 {W : Mathri.Log2.L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ}
    (hL : Mathri.Log2.L2Inst W a1 a2 a3 a4 a5 a6 a7) {E : E2Words} {c1 c2 c3 c4 c5 : ℚ}
    (hE : E2Inst E c1 c2 c3 c4 c5) :
    PowSpec32 (powfG (pwMag (Mathri.Log2.l2KerF W) E pwTailP0)) 0 := by
  refine ⟨fun x y hd => ?_, powfG_ends _⟩
  refine (powfG_dom _ (fun z r => r ≠ 0 ∧ Close32 z r 0) ⟨one_ne_zero, close32_one⟩
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, close32_neg hm h.1 h.2⟩)
    (fun ax y h1 h2 h3 _ => ?_) hd).2
  obtain ⟨hyd, hydv⟩ := ext_spec h3
  obtain ⟨hm, hc⟩ := pwMag_p0 hL hE h1 h2 hyd (by rw [hydv]; exact abs_le_128 h3)
  rw [hydv] at hc
  exact ⟨hm, (Real.rpow_pos_of_pos h2 _).ne', hc⟩

/-! ## `pownf` -/

set_option maxRecDepth 8000 in
private theorem close32_zero {R : ℝ} (h0 : 0 < R) (h : R < 2 ^ (-150 : ℤ)) : Close32 (ofW32 0#32) R 0 := by
  refine Or.inl ⟨zero_w32.1, ?_⟩
  obtain ⟨c, hc, huc, -, -⟩ := F32.ulp_spec R
  rw [zero_w32.2, zero_sub, abs_neg, abs_of_pos h0, zpow_zero, one_mul, huc]
  calc R ≤ 2 ^ (-150 : ℤ) := h.le
    _ ≤ 2 ^ (-149 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    _ ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc

set_option maxRecDepth 8000 in
private theorem close32_inf {R : ℝ} (h : 2 ^ (128 : ℤ) ≤ R) : Close32 (ofW32 0x7f800000#32) R 0 := by
  have h0 : 0 < R := lt_of_lt_of_le (by positivity) h
  refine Or.inr ⟨by unfold infOf32; rw [ite_eq_right (not_lt.2 h0.le)]; rfl, ?_⟩
  have hu := F32.ulp_ge R
  rw [abs_of_pos h0, max32_eq, zpow_zero, one_mul]
  have : (0 : ℝ) ≤ F32.ulp R := le_trans (by positivity) hu
  have h2 : (2 : ℝ) ^ (128 : ℤ) = 340282366920938463463374607431768211456 := by norm_num
  rw [h2] at h
  linarith

set_option maxRecDepth 8000 in
/-- The faithful core on the exponent `(double)n`, against `|x|^n`. -/
private theorem pwnMag_p0 {W : Mathri.Log2.L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ}
    (hL : Mathri.Log2.L2Inst W a1 a2 a3 a4 a5 a6 a7) {E : E2Words} {c1 c2 c3 c4 c5 : ℚ}
    (hE : E2Inst E c1 c2 c3 c4 c5) {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax))
    (hx0 : 0 < F32.val (ofW32 ax)) (n : BitVec 64) :
    (pwMag (Mathri.Log2.l2KerF W) E pwTailP0 ax (cvt64F n)).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (pwMag (Mathri.Log2.l2KerF W) E pwTailP0 ax (cvt64F n)))
        (F32.val (ofW32 ax) ^ n.toInt) 0 := by
  obtain ⟨hcf, hcv⟩ := cvt64_spec n
  obtain ⟨-, -, hY63⟩ := cvt_big n
  have hy : |val (cvt64F n)| ≤ 2 ^ (128 : ℤ) := hY63.trans (by norm_num)
  by_cases hs : |n.toInt| < 2 ^ 53
  · have hY : val (cvt64F n) = (n.toInt : ℝ) := by rw [hcv]; exact roundAt_of_onGrid (onGrid_int _ hs)
    have := pwMag_p0 hL hE hxf hx0 hcf hy
    rwa [hY, Real.rpow_intCast] at this
  · by_cases hx1 : F32.val (ofW32 ax) = 1
    · have := pwMag_p0 hL hE hxf hx0 hcf hy
      rwa [hx1, Real.one_rpow, ← one_zpow (α := ℝ) n.toInt, ← hx1] at this
    · have hn : 2 ^ 53 ≤ |(n.toInt : ℝ)| := by
        have : (2 : ℤ) ^ 53 ≤ |n.toInt| := not_lt.1 hs
        exact_mod_cast this
      rcases pwMag_big hL E pwTailP0 hxf hx0 hx1 hn with ⟨hm, hr⟩ | ⟨hm, hr⟩
      · rw [hm]
        exact ⟨by norm_num, close32_zero (zpow_pos hx0 _) hr⟩
      · rw [hm]
        exact ⟨by norm_num, close32_inf hr⟩

/-- **`pownf` within an ulp**, with no axiom. -/
theorem pownf_p0 {W : Mathri.Log2.L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ}
    (hL : Mathri.Log2.L2Inst W a1 a2 a3 a4 a5 a6 a7) {E : E2Words} {c1 c2 c3 c4 c5 : ℚ}
    (hE : E2Inst E c1 c2 c3 c4 c5) :
    PownSpec32 (pownfG (pwMag (Mathri.Log2.l2KerF W) E pwTailP0)) 0 := by
  refine ⟨fun x n hxf hx0 => ?_, pownfG_ends _⟩
  refine (pownfG_dom _ (fun z r => r ≠ 0 ∧ Close32 z r 0) ⟨one_ne_zero, close32_one⟩
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, close32_neg hm h.1 h.2⟩)
    (fun _ ax h1 h2 => ?_) hxf hx0).2
  obtain ⟨hm, hc⟩ := pwnMag_p0 hL hE h1 h2 n
  exact ⟨hm, (zpow_pos h2 _).ne', hc⟩

/-- **`powrf` within an ulp**, with no axiom. -/
theorem powrf_p0 {W : Mathri.Log2.L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ}
    (hL : Mathri.Log2.L2Inst W a1 a2 a3 a4 a5 a6 a7) {E : E2Words} {c1 c2 c3 c4 c5 : ℚ}
    (hE : E2Inst E c1 c2 c3 c4 c5) :
    PowrSpec32 (powrfG (pwMag (Mathri.Log2.l2KerF W) E pwTailP0)) 0 :=
  ⟨fun _ _ hd => powrfG_dom _ (fun z r => Close32 z r 0) close32_one
    (fun _ y h1 h2 h3 _ => by
      obtain ⟨hyd, hydv⟩ := ext_spec h3
      have := (pwMag_p0 hL hE h1 h2 hyd (by rw [hydv]; exact abs_le_128 h3)).2
      rwa [hydv] at this) hd, powrfG_ends _⟩

end Mathri.Pow
