/-
**`pownf` correctly rounded** (axioms `Mathri.TMD.powf_tmd` and `Mathri.TMD.pownf_tmd`).

The core with the correctly rounded tail runs on `Y = (double)n` (`pwnMag_cr`):

* `|n| < 2^53`: `Y = n`, and `pwMag_crG` gives `RN(X^n)` once `X^n` is far from the rounding
  boundaries (`PowFar`): for `|n| < 2^24`, `n` is a binary32 and `powf_far` says so; beyond, the
  axiom `pownf_tmd`.
* `|n| ≥ 2^53`: for `X = 1`, `X^Y = 1 = X^n`, which is far; otherwise `X^n` is below `2^-150` or
  at least `2^128`, and the core says so on `Y` (`pwMag_big`), whatever its tail.
-/
module

public import Mathri.Pow.F32.CR.Spec
public import Mathri.Pow.F32.CR.TMD
public import Mathri.Pow.F32.PownBig
public import Mathri.Pow.F32.ShellN

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

/-- An integer `|n| < 2^24` is a finite binary32. -/
private theorem int_f32 {n : ℤ} (hn : |n| < 2 ^ 24) : ∃ y : Binary32, F32.Fin32 y ∧ F32.val y = n := by
  have hn53 : |n| < 2 ^ 53 := lt_trans hn (by norm_num)
  obtain ⟨hf, hv⟩ := cvt64_spec (BitVec.ofInt 64 n)
  have ht : (BitVec.ofInt 64 n).toInt = n := by
    rw [BitVec.toInt_ofInt]
    apply Int.bmod_eq_of_le <;> [skip; skip] <;>
      · have := abs_lt.1 hn; push_cast at this ⊢; omega
  rw [ht, roundAt_of_onGrid (onGrid_int _ hn53)] at hv
  have hr : |val (cvt64F (BitVec.ofInt 64 n))| ≤ 2 ^ (127 : ℤ) := by
    rw [hv]
    have : ((|n| : ℤ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hn.le
    rw [← Int.cast_abs]; exact this.trans (by norm_num)
  obtain ⟨hyf, hyv⟩ := rnd_spec hf hr
  refine ⟨_, hyf, ?_⟩
  rw [hyv, hv]
  exact F32.roundAt_of_onGrid ⟨n, 0, by simp, hn, by norm_num⟩

/-- `X^n` is far from the rounding boundaries, for `1 ≤ |n| < 2^53`. -/
private theorem pown_far {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {n : ℤ} (hv1 : 1 / 2 ^ 151 ≤ F32.val (ofW32 ax) ^ (n : ℝ))
    (hv2 : F32.val (ofW32 ax) ^ (n : ℝ) ≤ 2 ^ 128) : PowFar (F32.val (ofW32 ax) ^ (n : ℝ)) := by
  by_cases hs : |n| < 2 ^ 24
  · obtain ⟨y, hyf, hyv⟩ := int_f32 hs
    have := powf_far hxf hx0 hyf (by rw [hyv]; exact hv1) (by rw [hyv]; exact hv2)
    rwa [hyv] at this
  · rw [Real.rpow_intCast] at hv1 hv2 ⊢
    exact Or.inl (Mathri.TMD.pownf_tmd _ n hxf hx0 (not_lt.1 hs) hv1 hv2)

/-- `+0` is `RN` of a positive real below `2^-150`. -/
private theorem rn32_tiny {r : ℝ} (h0 : 0 < r) (h : r < 2 ^ (-150 : ℤ)) : RN32 (ofW32 0#32) r := by
  have h' : r < 1 / 2 ^ 150 := by rw [show (1 : ℝ) / 2 ^ 150 = 2 ^ (-150 : ℤ) by norm_num]; exact h
  refine ⟨fun _ => ⟨zero_w32.1, ?_⟩, fun hr => ?_⟩
  · rw [zero_w32.2, roundAt_tiny (by rw [abs_of_pos h0]; exact h')]
  · rw [abs_of_pos h0, ovf32_eq] at hr; linarith only [hr, h']

/-- `+∞` is `RN` of a real from `2^128` up. -/
private theorem rn32_huge {r : ℝ} (h : 2 ^ (128 : ℤ) ≤ r) : RN32 (ofW32 0x7f800000#32) r := by
  have h0 : 0 < r := lt_of_lt_of_le (by positivity) h
  refine ⟨fun hr => ?_, fun _ => ?_⟩
  · rw [abs_of_pos h0, ovf32_eq] at hr
    have : (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 := by norm_num
    linarith only [hr, h, this]
  · unfold infOf32; rw [ite_eq_right (not_lt.2 h0.le)]; rfl

/-- **The correctly rounded magnitude on `(double)n`**, for finite `X > 0` and `n ≠ 0`. -/
private theorem pwnMag_cr {W : L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ} (hL : L2Inst W a1 a2 a3 a4 a5 a6 a7)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {n : BitVec 64} (hn : n ≠ 0) :
    (pwMag (l2KerF W) E (pwTailCR DL DE) ax (cvt64F n)).toNat < 2 ^ 31 ∧
      RN32 (ofW32 (pwMag (l2KerF W) E (pwTailCR DL DE) ax (cvt64F n)))
        (F32.val (ofW32 ax) ^ n.toInt) := by
  obtain ⟨hcf, hcv⟩ := cvt64_spec n
  obtain ⟨hb1, hb2, hY63⟩ := cvt_big n
  have hy128 : |val (cvt64F n)| ≤ 2 ^ (128 : ℤ) := hY63.trans (by norm_num)
  have hn0 : n.toInt ≠ 0 := fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hn1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
  by_cases hs : |n.toInt| < 2 ^ 53
  · have hY : val (cvt64F n) = (n.toInt : ℝ) := by rw [hcv]; exact roundAt_of_onGrid (onGrid_int _ hs)
    have := pwMag_crG hL hE hI hDL hLL hDE hEL hxf hx0 hcf
      (by rw [hY]; exact le_trans (by norm_num) hn1) hy128
      (fun a b => by rw [hY] at a b ⊢; exact pown_far hxf hx0 a b)
    rwa [hY, Real.rpow_intCast] at this
  have hn53 : 2 ^ 53 ≤ |(n.toInt : ℝ)| := by
    have : (2 : ℤ) ^ 53 ≤ |n.toInt| := not_lt.1 hs
    rw [← Int.cast_abs]; exact_mod_cast this
  by_cases hx1 : F32.val (ofW32 ax) = 1
  · have hYa : 2 ^ 53 ≤ |val (cvt64F n)| := by
      rcases le_abs'.1 hn53 with h | h
      · rw [abs_of_neg (by linarith only [hb2 h])]; linarith only [hb2 h]
      · rw [abs_of_pos (by linarith only [hb1 h])]; exact hb1 h
    have := pwMag_crG hL hE hI hDL hLL hDE hEL hxf hx0 hcf (le_trans (by norm_num) hYa) hy128
      (fun _ _ => by rw [hx1, Real.one_rpow]; exact powFar_one (by norm_num) (by norm_num))
    rwa [hx1, Real.one_rpow, ← one_zpow (α := ℝ) n.toInt, ← hx1] at this
  rcases pwMag_big hL E (pwTailCR DL DE) hxf hx0 hx1 hn53 with ⟨hm, hr⟩ | ⟨hm, hr⟩
  · rw [hm]; exact ⟨by norm_num, rn32_tiny (zpow_pos hx0 _) hr⟩
  · rw [hm]; exact ⟨by norm_num, rn32_huge hr⟩

/-- **`pownf` correctly rounded** (axioms `Mathri.TMD.powf_tmd` and `Mathri.TMD.pownf_tmd`). -/
theorem pownf_cr {W : L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ} (hL : L2Inst W a1 a2 a3 a4 a5 a6 a7)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true) :
    PownSpec32CR (pownfG (pwMag (l2KerF W) E (pwTailCR DL DE))) := by
  refine ⟨fun x n hxf hx0 => ?_, pownfG_ends _⟩
  refine (pownfG_dom _ (fun z r => r ≠ 0 ∧ RN32 z r) ⟨one_ne_zero, rn32_one⟩
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, rn32_neg hm h.1 h.2⟩)
    (fun hn ax h1 h2 => ?_) hxf hx0).2
  obtain ⟨hm, hc⟩ := pwnMag_cr hL hE hI hDL hLL hDE hEL h1 h2 hn
  exact ⟨hm, (zpow_pos h2 _).ne', hc⟩

end Mathri.Pow
