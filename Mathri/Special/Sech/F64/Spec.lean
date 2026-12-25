/-
The binary64 `sech`, `csch` and `coth` of `Mathri.Special.Sech.F64.Fn` are faithful, with no axiom, on any
kernel of `exp` that keeps its promise (`Mathri.Sinh.ChKerGood`): `sechK64_spec`, `cschK64_spec`,
`cothK64_spec`.

The shell reads `a = |x|` off the word and puts the sign of `x` on the results of `csch` and `coth`.

* `a < 26`: the pairs of `Mathri.Special.Sech.chPairK_spec`, `shPairK_spec` and their quotient
  (`Mathri.Special.Sech.pair_quot`); from `26` to `1075·log 2` `sech a` and `csch a` are `2·e^-a` within
  `2^-70` relatively (`Mathri.Special.Sech.bigK_spec`), from there below `2^-1074`; `coth a` is within
  `2^-60` of `1`.
* `csch` and `coth` below `1/8`: `Mathri.Special.Sech.polF_spec`; below `2^-28`, `RN(1/x)`, where they are
  within `2^-56/a` of `1/a` (`tiny_spec`); `a ≤ 2^-1024` is the overflow (`Pole64`).
-/
module

public import Mathri.Special.Sech.F64.Pair
public import Mathri.Special.Sech.F64.Poly
public import Mathri.Special.Sech.F64.Big
public import Mathri.Special.Sech.Spec
public import Mathri.Sinh.F64.Spec
import Mathri.Sinh.F64.SinhSpec
import Mathri.Special.Sech.F32.Real
import Mathri.Exp.F64.Spec
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Abs
import Mathri.Real.HypTiny

@[expose] public section

namespace Mathri.Special.Sech

open Mathri.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The functions past `26` -/

private theorem exp_small {a : ℝ} (h : 26 ≤ a) : Real.exp (-a) * Real.exp (-a) ≤ 1 / 2 ^ 73 := by
  have h1 : (2.7182818283 : ℝ) ^ 26 ≤ Real.exp a := by
    have h2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 26
    rw [← Real.exp_nat_mul] at h2
    exact h2.trans (Real.exp_le_exp.2 (by push_cast; linarith only [h]))
  have h3 : Real.exp (-a) ≤ 1 / 2 ^ 37 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) h1)
  calc _ ≤ 1 / 2 ^ 37 * (1 / 2 ^ 37) :=
        mul_le_mul h3 h3 (Real.exp_pos _).le (by norm_num)
    _ ≤ _ := by norm_num

/-- `sech a`, `csch a` and `coth a` for `a ≥ 26`. -/
theorem past26 {a : ℝ} (h : 26 ≤ a) :
    |sechR a - 2 * Real.exp (-a)| ≤ 2 * Real.exp (-a) / 2 ^ 70 ∧
      |cschR a - 2 * Real.exp (-a)| ≤ 2 * Real.exp (-a) / 2 ^ 70 ∧
      1 < cothR a ∧ cothR a ≤ 1 + 1 / 2 ^ 60 := by
  have hs := exp_small h
  have hE := Real.exp_pos (-a)
  have hm : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  set e := Real.exp (-a) with he
  have hea : Real.exp a = e⁻¹ := eq_inv_of_mul_eq_one_left hm
  have hq0 : 0 < e * e := mul_pos hE hE
  have hc : sechR a = 2 * e / (1 + e * e) := by
    unfold sechR; rw [Real.cosh_eq, ← he, hea]; field_simp
  have hn : 1 - e * e ≠ 0 := by norm_num at hs; linarith only [hs]
  have hsh : cschR a = 2 * e / (1 - e * e) := by
    unfold cschR
    rw [Real.sinh_eq, ← he, hea, show (e⁻¹ - e) / 2 = (1 - e * e) / (2 * e) by field_simp, inv_div]
  have hct : cothR a = (1 + e * e) / (1 - e * e) := by
    have : cothR a = Real.cosh a * cschR a := by
      unfold cothR cschR; rw [Real.tanh_eq_sinh_div_cosh, inv_div, div_eq_mul_inv]
    rw [this, hsh, Real.cosh_eq, ← he, hea]; field_simp
  generalize e * e = s at *
  have h1 : 0 < 1 - s := by norm_num at hs; linarith only [hs]
  have h2 : 0 < 1 + s := by linarith only [hq0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc, show 2 * e / (1 + s) - 2 * e = -(2 * e * (s / (1 + s))) by field_simp; ring, abs_neg,
      abs_of_pos (by positivity), div_eq_mul_inv _ ((2 : ℝ) ^ 70)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ h2]; norm_num at *; linarith only [hs, hq0]
  · rw [hsh, show 2 * e / (1 - s) - 2 * e = 2 * e * (s / (1 - s)) by field_simp; ring,
      abs_of_pos (by positivity), div_eq_mul_inv _ ((2 : ℝ) ^ 70)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ h1]; norm_num at *; linarith only [hs, hq0]
  · rw [hct, one_lt_div h1]; linarith only [hq0]
  · rw [hct, div_le_iff₀ h1]; norm_num at *; linarith only [hs, hq0]

/-! ## Words -/

private theorem w26 : wordAbs 0x403a000000000000 = 26 := by unfold wordAbs; norm_num
private theorem w8 : wordAbs 0x3fc0000000000000 = 1 / 8 := by unfold wordAbs; norm_num
private theorem w28 : wordAbs 0x3e30000000000000 = 1 / 2 ^ 28 := by unfold wordAbs; norm_num

private theorem loE_lt' : (6554261109157969 : ℝ) / 2 ^ 43 < 1075 * Real.log 2 := by
  have h : (6554261109157969 / 2 ^ 43 : ℚ) < 1075 * Mathri.Real.ln2Lo := by
    unfold Mathri.Real.ln2Lo; norm_num
  have := (Rat.cast_lt (K := ℝ)).2 h; push_cast at this
  linarith only [this, Mathri.Real.ln2_mem.1]

/-- `|x|` as the program reads it. -/
theorem absW_eq (x : Binary64) : d64 (absW x).toNat = ExecFloat.Binary.abs x := by
  rw [sp64_absW, abs_eq_word]

/-- The word `wZeroS` against `1075·log 2`. -/
private theorem zero_word {x : Binary64} (hx : Fin64 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x40874910d52d3052 → |val x| < 1075 * Real.log 2) ∧
      (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x40874910d52d3052 →
        1075 * Real.log 2 ≤ |val x|) := by
  constructor
  · intro h
    have := Mathri.Exp.word_le hx (c := 0x40874910d52d3051) (by norm_num) (by omega)
    rw [Mathri.Exp.wordAbs_loE'] at this
    exact this.trans_lt loE_lt'
  · intro h
    have := word_ge hx (c := 0x40874910d52d3052) (by norm_num) h
    rw [Mathri.Exp.wordAbs_loE] at this
    exact Mathri.Exp.loE_ge.trans this

private theorem exp_1075 {a : ℝ} (h : 1075 * Real.log 2 ≤ a) :
    2 * Real.exp (-a) ≤ 2 ^ (-1074 : ℤ) := by
  have h1 : Real.exp (-a) ≤ 2 ^ (-1075 : ℤ) := by
    refine (Real.exp_le_exp.2 (show -a ≤ -(1075 * Real.log 2) by linarith only [h])).trans_eq ?_
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf
  have e : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
    rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  rw [e]; linarith only [h1]

/-- `+0` for a value in `(0, 2^-1074]`, up to `2^-70`. -/
private theorem zero_ok {T a : ℝ} (h0 : 0 < T) (ha : 1075 * Real.log 2 ≤ a)
    (hT : |T - 2 * Real.exp (-a)| ≤ 2 * Real.exp (-a) / 2 ^ 70) (hs : T ≤ 2 * Real.exp (-a) ∨
      1075 * Real.log 2 + 1 / 2 ^ 60 ≤ a) : |val (d64 0) - T| ≤ ulp T := by
  obtain ⟨-, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at v0
  rw [v0, zero_sub, abs_neg, abs_of_pos h0]
  refine le_trans ?_ (ulp64_ge_min T)
  rcases hs with hs | hs
  · exact hs.trans (exp_1075 ha)
  · have h1 := exp_1075 (a := a - 1 / 2 ^ 60) (by linarith only [hs])
    have h2 : Real.exp (-a) * (1 + 1 / 2 ^ 60) ≤ Real.exp (-(a - 1 / 2 ^ 60)) := by
      rw [show -(a - 1 / 2 ^ 60) = -a + 1 / 2 ^ 60 by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp ((1 : ℝ) / 2 ^ 60)])
        (Real.exp_pos _).le
    have := (abs_le.1 hT).2
    have h3 := Real.exp_pos (-a)
    generalize (2 : ℝ) ^ (-1074 : ℤ) = c at *
    norm_num at *; linarith only [this, h1, h2, h3]

/-! ## The middle path -/

/-- The kernel on `a` and `-a`, `0 ≤ a < 26`. -/
private theorem ker_mid {ker : Ker64} (hK : ChKerGood ker) {a : Binary64} (fa : Fin64 a)
    (h0 : 0 ≤ val a) (h1 : val a < 26) :
    E64KerOK (val a / Real.log 2) (ker a) ∧ E64KerOK (-(val a / Real.log 2)) (ker (-a)) ∧
      0 ≤ val a / Real.log 2 ∧ val a / Real.log 2 ≤ 38 := by
  have hL1 := chLog2_gt
  have hL0 : 0 < Real.log 2 := by linarith only [hL1]
  have kp := hK _ fa (by nlinarith only [h0, hL0]) (by nlinarith only [h1, hL1])
  have kn := hK _ (neg_fin fa) (by rw [val_neg fa]; nlinarith only [h1, hL1])
    (by rw [val_neg fa]; nlinarith only [h0, hL0])
  rw [val_neg fa, neg_div] at kn
  exact ⟨kp, kn, div_nonneg h0 hL0.le, by rw [div_le_iff₀ hL0]; linarith only [h1, hL1]⟩

private theorem ch_pair {ker : Ker64} (hK : ChKerGood ker) {a : Binary64} (fa : Fin64 a)
    (h0 : 0 ≤ val a) (h1 : val a < 26) :
    PairOK (chPairK ker a) (Real.cosh (val a)) (1 / 2 ^ 59) := by
  obtain ⟨kp, kn, x0, x1⟩ := ker_mid hK fa h0 h1
  rw [cosh_two, abs_of_nonneg h0]
  exact chPairK_spec kp kn x0 x1

private theorem sh_pair {ker : Ker64} (hK : ChKerGood ker) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 8 ≤ val a) (h1 : val a < 26) :
    PairOK (shPairK ker a) (Real.sinh (val a)) (9 / 2 ^ 59) := by
  have h0' : 0 ≤ val a := by linarith only [h0]
  obtain ⟨kp, kn, x0, x1⟩ := ker_mid hK fa h0' h1
  have := shPairK_spec kp kn x0 x1 (by
    rw [← Mathri.Real.exp_eq_two_rpow, ← Real.exp_add]
    have := Real.add_one_le_exp (val a + val a)
    linarith only [this, h0])
  rwa [show (2 : ℝ) ^ (val a / Real.log 2) / 2 - (2 : ℝ) ^ (-(val a / Real.log 2)) / 2 =
    Real.sinh (val a) by
      rw [Real.sinh_eq, Mathri.Real.exp_eq_two_rpow, Mathri.Real.exp_eq_two_rpow, neg_div]; ring]
    at this

private theorem PairOK.mono {p : Binary64 × Binary64} {v : ℝ} (hv : 0 ≤ v)
    (h : PairOK p v (1 / 2 ^ 59)) : PairOK p v (9 / 2 ^ 59) :=
  ⟨h.1, h.2.1, h.2.2.1.trans (mul_le_mul_of_nonneg_left (by norm_num) hv), h.2.2.2⟩

/-- `cosh`, `sinh` below `26`. -/
private theorem hyp_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 26) :
    1 ≤ Real.cosh a ∧ Real.cosh a ≤ 2 ^ 40 ∧ Real.sinh a ≤ 2 ^ 40 := by
  have h2 : Real.exp a ≤ 2 ^ 40 := by
    refine (Real.exp_le_exp.2 h1.le).trans ?_
    rw [show (26 : ℝ) = ((26 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 26).trans (by norm_num)
  have h3 : Real.exp (-a) ≤ Real.exp a := Real.exp_le_exp.2 (by linarith only [h0])
  have h4 := Real.exp_pos (-a)
  refine ⟨Real.one_le_cosh _, ?_, ?_⟩
  · rw [Real.cosh_eq]; linarith only [h2, h3]
  · rw [Real.sinh_eq]; linarith only [h2, h4, Real.exp_pos a]

/-- `1/(s + l)` for a pair of `d`. -/
private theorem recF_spec {p : Binary64 × Binary64} {d : ℝ} (hp : PairOK p d (9 / 2 ^ 59))
    (h0 : 1 / 2 ^ 10 ≤ d) (h1 : d ≤ 2 ^ 40) :
    Fin64 (recF p) ∧ |val (recF p) - d⁻¹| ≤ ulp d⁻¹ := by
  obtain ⟨fS, fL, hs, hl, b1, b2⟩ := norm_ok hp h0 h1
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at v0
  have := pair_quot (n := 1) f1 f0 fS fL (by norm_num) (by norm_num) h0 h1
    (by rw [v1, v0]; norm_num) (by rw [v1, v0]; norm_num) (by rw [v1]; norm_num)
    (by rw [v1]; norm_num) hs hl b1 b2
  rwa [one_div] at this

/-- `coth` on `1/8 ≤ a < 26`. -/
private theorem coth_mid {ker : Ker64} (hK : ChKerGood ker) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 8 ≤ val a) (h1 : val a < 26) :
    Fin64 (cothMidK ker a) ∧ |val (cothMidK ker a) - cothR (val a)| ≤ ulp (cothR (val a)) := by
  have h0' : 0 ≤ val a := by linarith only [h0]
  obtain ⟨c1, c2, c3⟩ := hyp_le h0' h1
  have hs : 1 / 8 ≤ Real.sinh (val a) := h0.trans (Real.self_le_sinh_iff.2 h0')
  have pc := ch_pair hK fa h0' h1
  obtain ⟨fN, fNl, -, n2, n3, n4⟩ := norm_ok (pc.mono (by linarith only [c1]))
    (le_trans (by norm_num) c1) c2
  obtain ⟨fS, fSl, s1, s2, s3, s4⟩ := norm_ok (sh_pair hK fa h0 h1) (le_trans (by norm_num) hs) c3
  -- the numerator keeps the finer bound
  have n1 : |val (f2sF (chPairK ker a)).1 + val (f2sF (chPairK ker a)).2 - Real.cosh (val a)| ≤
      Real.cosh (val a) * (1 / 2 ^ 59) := by
    generalize Real.cosh (val a) = c at pc c1 c2 ⊢
    obtain ⟨p1, p2, p3, p4⟩ := pc
    obtain ⟨q1, q2⟩ := abs_le.1 p3
    obtain ⟨r1, r2⟩ := abs_le.1 p4
    have hp0 : 0 < val (chPairK ker a).1 := by norm_num at *; linarith only [r1, c1]
    have := (f2sF_spec p1 p2 (by rw [abs_of_pos hp0]; norm_num at *; linarith only [r2, c2])
      (by rw [abs_of_pos hp0, abs_le]; norm_num at *
          constructor <;> linarith only [q1, q2, r1, r2, c1])).2.2.1
    show |val (f2sF ((chPairK ker a).1, (chPairK ker a).2)).1 +
      val (f2sF ((chPairK ker a).1, (chPairK ker a).2)).2 - _| ≤ _
    rw [this]; exact p3
  have := pair_quot fN fNl fS fSl (by linarith only [c1]) c2 (le_trans (by norm_num) hs) c3
    n1 n2 n3 n4 s1 s2 s3 s4
  have e : Real.cosh (val a) / Real.sinh (val a) = cothR (val a) := by
    unfold cothR; rw [Real.tanh_eq_sinh_div_cosh, inv_div]
  rwa [e] at this

/-! ## `sech` -/

private theorem big_ker {ker : Ker64} (hK : ChKerGood ker) {a : Binary64} (fa : Fin64 a)
    (h0 : 26 ≤ val a) (h1 : val a < 1075 * Real.log 2) :
    E64KerOK (-val a / Real.log 2) (ker (-a)) := by
  have hL0 := Mathri.Real.log2_pos
  have := hK _ (neg_fin fa) (by rw [val_neg fa]; linarith only [h1])
    (by rw [val_neg fa]; nlinarith only [h0, hL0])
  rwa [val_neg fa] at this

set_option maxRecDepth 100000 in
/-- **`sech` is faithful.** -/
theorem sechK64_spec {ker : Ker64} (hK : ChKerGood ker) : SechSpec64 (sechK64 ker) 0 := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [zpow_zero, one_mul]
    have hfl := sp64_fin_lt hx
    have fa := abs_fin hx
    have va := val_abs hx
    have hTa : sechR (val x) = sechR |val x| := by unfold sechR; rw [Real.cosh_abs]
    unfold sechK64 sechG
    simp only [absW_eq]
    rw [sp64_absW]
    simp only [wMidS, wZeroS]
    by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000
    · simp only [h1, ↓reduceIte]
      have h26 := (word_cmp hx (c := 0x403a000000000000) (by norm_num)).1 h1
      rw [w26, ← va] at h26
      have h0 : 0 ≤ val (ExecFloat.Binary.abs x) := by rw [va]; exact abs_nonneg _
      obtain ⟨c1, c2, -⟩ := hyp_le h0 h26
      have := recF_spec ((ch_pair hK fa h0 h26).mono (by linarith only [c1]))
        (le_trans (by norm_num) c1) c2
      rw [hTa, ← va]; exact this
    simp only [h1, ↓reduceIte]
    have h26 := word_ge hx (c := 0x403a000000000000) (by norm_num) h1
    rw [w26, ← va] at h26
    obtain ⟨p1, -⟩ := past26 h26
    rw [hTa, ← va]
    by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x40874910d52d3052
    · simp only [h2, ↓reduceIte]
      have h3 := (zero_word hx).1 h2
      rw [← va] at h3
      exact bigK_spec fa h26 h3 (big_ker hK fa h26 h3) p1
    · have h4 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000001 := by omega
      simp only [h2, h4, ↓reduceIte]
      have h3 := (zero_word hx).2 h2
      rw [← va] at h3
      refine ⟨(of_decodes (w := 0) (q := 0) (by decide +kernel)).1, zero_ok (sechR_pos _) h3 p1
        (.inl ?_)⟩
      unfold sechR
      rw [Real.cosh_eq, inv_div, div_le_iff₀ (by positivity)]
      have hm : Real.exp (-val (ExecFloat.Binary.abs x)) *
          Real.exp (val (ExecFloat.Binary.abs x)) = 1 := by rw [← Real.exp_add]; simp
      have := mul_pos (Real.exp_pos (-val (ExecFloat.Binary.abs x)))
        (Real.exp_pos (-val (ExecFloat.Binary.abs x)))
      linarith only [hm, this]
  · unfold sechK64 sechG inf64; rw [sp64_absW, sp64_inf_val]; norm_num [wMidS, wZeroS]
  · unfold sechK64 sechG ninf64; rw [sp64_absW, sp64_ninf_val]; norm_num [wMidS, wZeroS]
  · have h := sp64_nan_word hx
    unfold sechK64 sechG; rw [sp64_absW]
    rw [ite_eq_right (by unfold wMidS; omega), ite_eq_right (by unfold wZeroS; omega),
      ite_eq_right (by omega)]
    exact sp64_isNaN_nan

/-! ## The pole -/

/-- An odd function with a pole at `0` like `1/v`, in binary64. -/
structure Pole64 (F : ℝ → ℝ) : Prop where
  odd : ∀ v, F (-v) = -F v
  pos : ∀ v, 0 < v → 0 < F v
  /-- Next to `0`: within `2^-56` relatively of `1/a`. -/
  near : ∀ a, 0 < a → a < 1 / 2 ^ 28 → |F a - a⁻¹| ≤ a⁻¹ / 2 ^ 55 / 2
  big : ∀ a, 0 < a → a ≤ 2 ^ (-1024 : ℤ) → 2 ^ 1024 - 2 ^ 970 ≤ F a
  small : ∀ a, 1125899906842625 * 2 ^ (-1074 : ℤ) ≤ a → F a < 2 ^ 1024 - 2 ^ 970

private theorem e1024 : (2 : ℝ) ^ (-1024 : ℤ) = ((2 : ℝ) ^ 1024)⁻¹ := by
  rw [zpow_neg]; rfl

private theorem k1024 : (2 : ℝ) ^ 1024 = 2 ^ 54 * 2 ^ 970 ∧ (0 : ℝ) < 2 ^ 970 ∧ (2 : ℝ) ^ 100 ≤ 2 ^ 970 :=
  ⟨by rw [← pow_add], by positivity, pow_le_pow_right₀ (by norm_num) (by norm_num)⟩

/-- `1/a ≤ 2^1024·(1 - 2^-51)` past `2^-1024`. -/
private theorem inv_small {a : ℝ} (h : 1125899906842625 * 2 ^ (-1074 : ℤ) ≤ a) :
    0 < a ∧ a⁻¹ ≤ 2 ^ 1024 * (1 - 1 / 2 ^ 51) := by
  have hp : (0 : ℝ) < 1125899906842625 * 2 ^ (-1074 : ℤ) := by positivity
  refine ⟨hp.trans_le h, (inv_anti₀ hp h).trans ?_⟩
  have e : (2 : ℝ) ^ (-1074 : ℤ) = ((2 : ℝ) ^ 50 * 2 ^ 1024)⁻¹ := by
    rw [← pow_add, zpow_neg]; rfl
  rw [e, mul_inv, inv_inv]
  have hK : (0 : ℝ) < 2 ^ 1024 := by positivity
  generalize (2 : ℝ) ^ 1024 = K at *
  rw [show (1125899906842625 : ℝ)⁻¹ * (2 ^ 50 * K) = K * (2 ^ 50 / 1125899906842625) by
    rw [inv_eq_one_div]; ring]
  exact mul_le_mul_of_nonneg_left (by norm_num) hK.le

private theorem inv_big {a : ℝ} (h0 : 0 < a) (h : a ≤ 2 ^ (-1024 : ℤ)) : 2 ^ 1024 ≤ a⁻¹ := by
  rw [e1024] at h
  rw [le_inv_comm₀ (by positivity) h0]; exact h

private theorem tiny_lt {a : ℝ} (h : a ≤ 2 ^ (-1024 : ℤ)) : a < 1 / 2 ^ 100 := by
  refine h.trans_lt ?_
  rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num]
  exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

/-- `csch a` between `(1 - a²/2)/a` and `1/a`. -/
private theorem csch_near {a : ℝ} (h0 : 0 < a) (h1 : a < 1 / 4096) :
    a⁻¹ * (1 - a ^ 2 / 2) ≤ cschR a ∧ cschR a < a⁻¹ := by
  obtain ⟨s1, s2⟩ := Mathri.Real.sinh_tiny h0 h1
  have hS : 0 < Real.sinh a := h0.trans s1
  refine ⟨?_, (inv_lt_inv₀ hS h0).2 s1⟩
  unfold cschR
  rw [inv_mul_eq_div, div_le_iff₀ h0, ← div_eq_inv_mul, le_div_iff₀ hS]
  have h2 : 0 ≤ 1 - a ^ 2 / 2 := by nlinarith only [h0, h1]
  calc (1 - a ^ 2 / 2) * Real.sinh a ≤ (1 - a ^ 2 / 2) * (a + a ^ 3 / 2) :=
        mul_le_mul_of_nonneg_left s2 h2
    _ = a - a ^ 5 / 4 := by ring
    _ ≤ a := by have : 0 ≤ a ^ 5 := by positivity
                linarith only [this]

/-- `coth a` between `1/a` and `(1 + a²)/a`. -/
private theorem coth_near {a : ℝ} (h0 : 0 < a) (h1 : a < 1 / 4096) :
    a⁻¹ < cothR a ∧ cothR a ≤ a⁻¹ * (1 + a ^ 2) := by
  have hT := tanh_pos' h0
  have ht := tanh_lt_self h0 h1
  have t2 := (abs_le.1 (Mathri.Sinh.tanh_tiny (x := a)
    (by rw [abs_of_pos h0]; exact h1.le.trans (by norm_num)))).1
  rw [abs_of_pos h0] at t2
  unfold cothR
  refine ⟨(inv_lt_inv₀ h0 hT).2 ht, ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ h0, ← div_eq_inv_mul, div_le_iff₀ hT]
  have h2 : a ^ 2 ≤ 1 := by nlinarith only [h0, h1]
  have h3 : a * (1 - a ^ 2 / 2) ≤ Real.tanh a := by
    linarith only [t2, show a * (1 - a ^ 2 / 2) = a - a ^ 3 / 2 by ring]
  calc a ≤ a + a ^ 3 * (1 - a ^ 2) / 2 := by
        have : 0 ≤ a ^ 3 * (1 - a ^ 2) := mul_nonneg (by positivity) (by linarith only [h2])
        linarith only [this]
    _ = (1 + a ^ 2) * (a * (1 - a ^ 2 / 2)) := by ring
    _ ≤ (1 + a ^ 2) * Real.tanh a := mul_le_mul_of_nonneg_left h3 (by positivity)

theorem csch_pole64 : Pole64 cschR where
  odd := cschR_neg
  pos := fun _ => cschR_pos
  near := fun a h0 h1 => by
    obtain ⟨c1, c2⟩ := csch_near h0 (h1.trans (by norm_num))
    have h2 : a ^ 2 ≤ 1 / 2 ^ 56 := by
      calc a ^ 2 ≤ (1 / 2 ^ 28) ^ 2 := pow_le_pow_left₀ h0.le h1.le 2
        _ = _ := by norm_num
    have hi := inv_pos.2 h0
    have h3 := mul_le_mul_of_nonneg_left h2 hi.le
    rw [abs_le]; norm_num at *; constructor <;> linarith only [c1, c2, h3, hi]
  big := fun a h0 h => by
    have ht := tiny_lt h
    obtain ⟨c1, -⟩ := csch_near h0 (ht.trans (by norm_num))
    have h2 : a ^ 2 ≤ 1 / 2 ^ 60 := by
      calc a ^ 2 ≤ (1 / 2 ^ 100) ^ 2 := pow_le_pow_left₀ h0.le ht.le 2
        _ ≤ _ := by norm_num
    have hi := inv_big h0 h
    obtain ⟨k1, k2, -⟩ := k1024
    refine le_trans ?_ c1
    refine le_trans ?_ (mul_le_mul hi (show (1 : ℝ) - 1 / 2 ^ 60 ≤ 1 - a ^ 2 / 2 by
      norm_num at *; linarith only [h2]) (by norm_num) (inv_pos.2 h0).le)
    rw [k1]
    generalize (2 : ℝ) ^ 970 = K at *
    norm_num; linarith only [k2]
  small := fun a h => by
    obtain ⟨h0, h1⟩ := inv_small h
    have h2 : cschR a ≤ a⁻¹ := inv_anti₀ h0 (Real.self_le_sinh_iff.2 h0.le)
    obtain ⟨k1, k2, -⟩ := k1024
    refine (h2.trans h1).trans_lt ?_
    rw [k1]
    generalize (2 : ℝ) ^ 970 = K at *
    norm_num; linarith only [k2]

theorem coth_pole64 : Pole64 cothR where
  odd := cothR_neg
  pos := fun _ => cothR_pos
  near := fun a h0 h1 => by
    obtain ⟨c1, c2⟩ := coth_near h0 (h1.trans (by norm_num))
    have h2 : a ^ 2 ≤ 1 / 2 ^ 56 := by
      calc a ^ 2 ≤ (1 / 2 ^ 28) ^ 2 := pow_le_pow_left₀ h0.le h1.le 2
        _ = _ := by norm_num
    have hi := inv_pos.2 h0
    have h3 := mul_le_mul_of_nonneg_left h2 hi.le
    rw [abs_le]; norm_num at *; constructor <;> linarith only [c1, c2, h3, hi]
  big := fun a h0 h => by
    obtain ⟨c1, -⟩ := coth_near h0 ((tiny_lt h).trans (by norm_num))
    obtain ⟨-, k2, -⟩ := k1024
    linarith only [inv_big h0 h, c1, k2]
  small := fun a h => by
    obtain ⟨h0, h1⟩ := inv_small h
    obtain ⟨k1, k2, k3⟩ := k1024
    rcases lt_or_ge a (1 / 2 ^ 28) with h2 | h2
    · obtain ⟨-, c2⟩ := coth_near h0 (h2.trans (by norm_num))
      have h3 : a ^ 2 ≤ 1 / 2 ^ 56 := by
        calc a ^ 2 ≤ (1 / 2 ^ 28) ^ 2 := pow_le_pow_left₀ h0.le h2.le 2
          _ = _ := by norm_num
      have h4 := mul_le_mul h1 (show 1 + a ^ 2 ≤ 1 + 1 / 2 ^ 56 by linarith only [h3])
        (by positivity) (by norm_num)
      refine (c2.trans h4).trans_lt ?_
      rw [k1]
      generalize (2 : ℝ) ^ 970 = K at *
      norm_num; linarith only [k2]
    · have h4 : cothR a ≤ 2 ^ 30 := (inv_anti₀ (by norm_num) (tanh_ge' h2)).trans (by norm_num)
      refine h4.trans_lt ?_
      rw [k1]
      generalize (2 : ℝ) ^ 970 = K at *
      norm_num at *; linarith only [k2, k3]

/-- The word of a finite `x` against `2^-1024`. -/
private theorem pole_word {x : Binary64} (hx : Fin64 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x0004000000000001 → |val x| ≤ 2 ^ (-1024 : ℤ)) ∧
      (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x0004000000000001 →
        1125899906842625 * 2 ^ (-1074 : ℤ) ≤ |val x|) := by
  have hw := toNatBits_lt64 x
  have hsub : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52 →
      |val x| = ((ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ) := by
    intro h
    rw [val_of_word_sub x (by omega), abs_mul, abs_mul]
    have e : |(if ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by
      split_ifs <;> simp
    rw [e, one_mul, Nat.abs_cast, abs_of_pos (two_zpow_pos _)]
  constructor
  · intro h
    rw [hsub (by omega)]
    calc _ ≤ (1125899906842624 : ℝ) * 2 ^ (-1074 : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (two_zpow_pos _).le
          exact_mod_cast (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 52 ≤ 1125899906842624)
      _ = 2 ^ (50 : ℤ) * 2 ^ (-1074 : ℤ) := by norm_num
      _ = 2 ^ (-1024 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
  · intro h
    by_cases h52 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
    · rw [hsub h52]
      refine mul_le_mul_of_nonneg_right ?_ (two_zpow_pos _).le
      exact_mod_cast (by omega : 1125899906842625 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 52)
    · have := word_ge hx (c := 2 ^ 52) le_rfl h52
      have e : wordAbs (2 ^ 52) = 2 ^ (52 : ℤ) * 2 ^ (-1074 : ℤ) := by unfold wordAbs; norm_num
      rw [e] at this
      refine le_trans (mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos _).le) this

/-- **`RN(1/x)`** is faithful for `2^-1024 < |x| < 2^-28`. -/
private theorem tiny_spec {F : ℝ → ℝ} (hP : Pole64 F) {x : Binary64} (hx : Fin64 x)
    (h1 : |val x| < 1 / 2 ^ 28) (h2 : 1125899906842625 * 2 ^ (-1074 : ℤ) ≤ |val x|) :
    Fin64 (d64 wOne64 / x) ∧ |val (d64 wOne64 / x) - F (val x)| ≤ ulp (F (val x)) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨h0, hi⟩ := inv_small h2
  have hx0 : val x ≠ 0 := abs_pos.1 h0
  have hmax : |val (d64 wOne64) / val x| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [v1, one_div, abs_inv, posMax_eq]
    refine hi.trans ?_
    have e : (2 : ℝ) ^ (971 : ℤ) = 2 * 2 ^ 970 := by
      rw [show (971 : ℤ) = ((971 : ℕ) : ℤ) by rfl, zpow_natCast, ← pow_succ']
    obtain ⟨k1, k2, -⟩ := k1024
    rw [e, k1]
    generalize (2 : ℝ) ^ 970 = K at *
    norm_num; linarith only [k2]
  have fy : Fin64 (d64 wOne64 / x) := by
    unfold Fin64 ExecFloat.Binary.isFinite
    rw [ExecFloat.Binary.toModel_hDiv]
    refine Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee f1 hx ?_ hmax
    cases hz : (ExecFloat.Binary.toModel x).isZero
    · rfl
    · exact absurd (Model.toReal_eq_zero_of_isZero _ hz) hx0
  refine ⟨fy, ?_⟩
  rw [div_val hx fy, v1, one_div]
  apply faithful
  -- `|1/x - F x| ≤ |F x|·2^-54`
  obtain ⟨o1, -⟩ := odd_facts hP.odd hP.pos hx0
  have hn := hP.near _ h0 h1
  have hd : |(val x)⁻¹ - F (val x)| = |F (|val x|) - |val x|⁻¹| := by
    rcases lt_or_gt_of_ne hx0 with h | h
    · rw [abs_of_neg h, hP.odd, inv_neg, show -F (val x) - -(val x)⁻¹ = (val x)⁻¹ - F (val x) by ring]
    · rw [abs_of_pos h, abs_sub_comm]
  rw [hd]
  have hu := ulp_ge (F (val x))
  rw [o1, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hip : 0 < |val x|⁻¹ := inv_pos.2 h0
  have hn' := (abs_le.1 hn).1
  generalize |val x|⁻¹ = i at hn hn' hip ⊢
  norm_num at hn hn' hu ⊢; linarith only [hn, hn', hu, hip]

set_option maxRecDepth 100000 in
/-- **The programs with a pole are faithful** when their paths are, on `a = |x|`. -/
theorem poleG_spec {F : ℝ → ℝ} (hP : Pole64 F) {pol mid big : Binary64 → Binary64} (e : Binary64)
    (hp : ∀ a : Binary64, Fin64 a → 1 / 2 ^ 28 ≤ val a → val a < 1 / 8 →
      Fin64 (pol a) ∧ |val (pol a) - F (val a)| ≤ ulp (F (val a)))
    (hm : ∀ a : Binary64, Fin64 a → 1 / 8 ≤ val a → val a < 26 →
      Fin64 (mid a) ∧ |val (mid a) - F (val a)| ≤ ulp (F (val a)))
    (hb : ∀ a : Binary64, Fin64 a → 26 ≤ val a →
      Fin64 (big a) ∧ |val (big a) - F (val a)| ≤ ulp (F (val a)))
    (he : big (d64 0x7ff0000000000000) = e) :
    PoleSpec64 F e (-e) (poleG pol mid big) 0 := by
  have hinf : ∀ x : Binary64, ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x0004000000000001 →
      poleG pol mid big x = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then inf64 else ninf64 := by
    intro x h
    unfold poleG
    rw [sp64_absW, ite_eq_left (by unfold wPolyS; omega), ite_eq_left (by unfold wTinyS; omega),
      ite_eq_left (by exact h), sp64_sgn]
    split_ifs
    · rfl
    · show -inf64 = ninf64
      decide +kernel
  have hthr : (0 : ℝ) < 2 ^ 1024 - 2 ^ 970 := by
    obtain ⟨k1, k2, -⟩ := k1024
    rw [k1]; generalize (2 : ℝ) ^ 970 = K at *; norm_num; linarith only [k2]
  have hpole : ∀ x : Binary64, Fin64 x → val x ≠ 0 → 2 ^ 1024 - 2 ^ 970 ≤ |F (val x)| →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x0004000000000001 := by
    intro x hx h0 h
    by_contra hc
    rw [(odd_facts hP.odd hP.pos h0).1] at h
    exact absurd (hP.small _ ((pole_word hx).2 hc)) (not_lt.2 h)
  have hsgn : ∀ x : Binary64, Fin64 x → val x ≠ 0 →
      (F (val x) < 0 ↔ ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63) := by
    intro x hx h0
    rw [(odd_facts hP.odd hP.pos h0).2]
    obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
    constructor
    · intro h hc; exact absurd (s1 hc) (not_le.2 h)
    · intro h; exact lt_of_le_of_ne (s2 (not_lt.1 h)) h0
  refine ⟨fun x hx h0 hl => ?_, fun x hx h0 hl => ?_, fun x hx h0 hl => ?_, ?_, ?_, ?_, ?_,
    fun x hx => ?_⟩
  · have hfl := sp64_fin_lt hx
    have hnp : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x0004000000000001 := fun h => by
      have := hP.big _ (abs_pos.2 h0) ((pole_word hx).1 h)
      rw [← (odd_facts hP.odd hP.pos h0).1] at this
      exact absurd this (not_le.2 hl)
    unfold poleG
    rw [sp64_absW]
    simp only [wPolyS, wTinyS, wPoleS, wMidS]
    by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000
    · simp only [h1, ↓reduceIte]
      by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e30000000000000
      · simp only [h2, hnp, ↓reduceIte]
        rw [zpow_zero, one_mul]
        have := (word_cmp hx (c := 0x3e30000000000000) (by norm_num)).1 h2
        rw [w28] at this
        exact tiny_spec hP hx this ((pole_word hx).2 hnp)
      · simp only [h2, ↓reduceIte]
        have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
        obtain ⟨fa, -, va, -⟩ := sp64_abs hx hn
        rw [sp64_absW] at fa va
        have := hp _ fa (by rw [va, ← w28]; exact sp64_le (by norm_num) (not_lt.1 h2))
          (by rw [va, ← w8]; exact sp64_lt hn h1)
        rw [va] at this
        exact sp64_odd hP.odd hx hn this.1 this.2
    · simp only [h1, ↓reduceIte]
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, -, va, -⟩ := sp64_abs hx hn
      rw [sp64_absW] at fa va
      by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000
      · simp only [h2, ↓reduceIte]
        have := hm _ fa (by rw [va, ← w8]; exact sp64_le (by norm_num) (not_lt.1 h1))
          (by rw [va, ← w26]; exact sp64_lt hn h2)
        rw [va] at this
        exact sp64_odd hP.odd hx hn this.1 this.2
      · have h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000001 := by omega
        simp only [h2, h3, ↓reduceIte]
        have := hb _ fa (by rw [va, ← w26]; exact sp64_le (by norm_num) (not_lt.1 h2))
        rw [va] at this
        exact sp64_odd hP.odd hx hn this.1 this.2
  · rw [hinf x (hpole x hx h0 (hl.trans (le_abs_self _))), ite_eq_left]
    by_contra h'
    linarith only [(hsgn x hx h0).2 h', hl, hthr]
  · have hn : F (val x) < 0 := by linarith only [hl, hthr]
    rw [hinf x (hpole x hx h0 (by rw [abs_of_neg hn]; linarith only [hl])), ite_eq_right]
    exact (hsgn x hx h0).1 hn
  · rw [hinf _ (by decide)]; simp +decide only
  · rw [hinf _ (by unfold nzero64; decide)]; unfold nzero64; simp +decide only
  · unfold poleG inf64
    rw [sp64_absW, sp64_inf_val]
    norm_num [wPolyS, wMidS]
    rw [he, sp64_sgn, sp64_inf_val]
    exact ite_eq_left (by norm_num)
  · unfold poleG ninf64
    rw [sp64_absW, sp64_ninf_val]
    norm_num [wPolyS, wMidS]
    rw [he, sp64_sgn, sp64_ninf_val]
    exact ite_eq_right (by norm_num)
  · have h := sp64_nan_word hx
    unfold poleG; rw [sp64_absW]
    rw [ite_eq_right (by unfold wPolyS; omega), ite_eq_right (by unfold wMidS; omega),
      ite_eq_right (by omega)]
    exact sp64_isNaN_nan

private theorem nzero_eq : -(d64 0) = nzero64 := by decide +kernel
private theorem none_eq : -(d64 wOne64) = none64 := by decide +kernel

/-- **`csch` is faithful.** -/
theorem cschK64_spec {ker : Ker64} (hK : ChKerGood ker) : CschSpec64 (cschK64 ker) 0 := by
  show PoleSpec64 cschR (d64 0) nzero64 _ 0
  rw [← nzero_eq]
  refine poleG_spec csch_pole64 (d64 0) (fun a fa h0 h1 => ?_) (fun a fa h0 h1 => ?_)
    (fun a fa h => ?_) ?_
  · exact polF_spec csP_ok fa h0 h1.le (csch_poly (lt_of_lt_of_le (by norm_num) h0) h1.le)
  · have h0' : 0 ≤ val a := by linarith only [h0]
    exact recF_spec (sh_pair hK fa h0 h1)
      (le_trans (by norm_num) (h0.trans (Real.self_le_sinh_iff.2 h0'))) (hyp_le h0' h1).2.2
  · obtain ⟨-, p2, -⟩ := past26 h
    have ha0 : 0 < val a := by linarith only [h]
    have hw : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a := by
      refine Nat.mod_eq_of_lt ?_
      by_contra hc
      exact absurd ((val_word_sign a fa).2.1 (not_lt.1 hc)) (not_le.2 ha0)
    obtain ⟨z1, z2⟩ := zero_word fa
    rw [hw, abs_of_pos ha0] at z1 z2
    unfold cschBigK
    rw [sp64_bits]
    by_cases h2 : ExecFloat.Binary.toNatBits a < 0x40874910d52d3052
    · rw [ite_eq_left (by exact h2)]
      exact bigK_spec fa h (z1 h2) (big_ker hK fa h (z1 h2)) p2
    · rw [ite_eq_right (by exact h2)]
      refine ⟨(of_decodes (w := 0) (q := 0) (by decide +kernel)).1,
        zero_ok (cschR_pos ha0) (z2 h2) p2 (.inr ?_)⟩
      have := word_ge fa (c := 0x40874910d52d3052) (by norm_num) (by rw [hw]; exact h2)
      rw [Mathri.Exp.wordAbs_loE, abs_of_pos ha0] at this
      refine le_trans ?_ this
      have h3 : (1075 * Mathri.Real.ln2Hi + 1 / 2 ^ 60 : ℚ) ≤ 6554261109157970 / 2 ^ 43 := by
        unfold Mathri.Real.ln2Hi; norm_num
      have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this
      linarith only [this, Mathri.Real.ln2_mem.2]
  · unfold cschBigK
    rw [sp64_bits, sp64_inf_val, ite_eq_right (by unfold wZeroS; norm_num)]

/-- **`coth` is faithful.** -/
theorem cothK64_spec {ker : Ker64} (hK : ChKerGood ker) : CothSpec64 (cothK64 ker) 0 := by
  show PoleSpec64 cothR (d64 wOne64) none64 _ 0
  rw [← none_eq]
  refine poleG_spec coth_pole64 (d64 wOne64) (fun a fa h0 h1 => ?_)
    (fun a fa h0 h1 => coth_mid hK fa h0 h1) (fun a fa h => ?_) rfl
  · exact polF_spec ctP_ok fa h0 h1.le (coth_poly (lt_of_lt_of_le (by norm_num) h0) h1.le)
  · obtain ⟨-, -, p3, p4⟩ := past26 h
    obtain ⟨f1, v1⟩ := wOne64_spec
    refine ⟨f1, ?_⟩
    have hu := ulp_ge (cothR (val a))
    rw [abs_of_pos (by linarith only [p3]), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
    rw [v1, abs_le]; norm_num at *; constructor <;> linarith only [p3, p4, hu]

end Mathri.Special.Sech
