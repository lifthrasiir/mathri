/-
**`pownf` correctly rounded, with FMA** (axioms `Mathri.TMD.powf_tmd` and `Mathri.TMD.pownf_tmd`):
the proof of `Mathri.Pow.pownf_cr` for the core with FMA (`Mathri.Pow.pgMag`), on `Y = (double)n`.
For `|n| ≥ 2^53` the core's two ends are the same as for the FMA-free core
(`Mathri.Pow.pwMag_bigG`, which holds for any tail and, through `pgMag_eq_pwMag`, for this core).
-/
module

public import Mathri.Pow.F32.CR.Fma.Spec
import Mathri.Pow.F32.CR.TMD
import Mathri.Pow.F32.PownBig
import Mathri.Pow.F32.CR.Spec
import Mathri.Pow.F32.CR.SpecN
public import Mathri.Pow.F32.ShellN

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

/-- **The correctly rounded magnitude on `(double)n`**, for finite `X > 0` and `n ≠ 0`. -/
private theorem pgnMag_cr {lg : Binary32 → Binary64} (hL : PwLogSpec lg)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {n : BitVec 64} (hn : n ≠ 0) :
    (pgMag lg (pgE E) (pwTailCR DL DE) ax (cvt64F n)).toNat < 2 ^ 31 ∧
      RN32 (ofW32 (pgMag lg (pgE E) (pwTailCR DL DE) ax (cvt64F n)))
        (F32.val (ofW32 ax) ^ n.toInt) := by
  obtain ⟨hcf, hcv⟩ := cvt64_spec n
  obtain ⟨hb1, hb2, hY63⟩ := cvt_big n
  have hy128 : |val (cvt64F n)| ≤ 2 ^ (128 : ℤ) := hY63.trans (by norm_num)
  have hn0 : n.toInt ≠ 0 := fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hn1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
  by_cases hs : |n.toInt| < 2 ^ 53
  · have hY : val (cvt64F n) = (n.toInt : ℝ) := by
      rw [hcv]; exact roundAt_of_onGrid (onGrid_int _ hs)
    have := pgMag_crG hL hE hI hDL hLL hDE hEL hxf hx0 hcf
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
    have := pgMag_crG hL hE hI hDL hLL hDE hEL hxf hx0 hcf (le_trans (by norm_num) hYa) hy128
      (fun _ _ => by rw [hx1, Real.one_rpow]; exact powFar_one (by norm_num) (by norm_num))
    rwa [hx1, Real.one_rpow, ← one_zpow (α := ℝ) n.toInt, ← hx1] at this
  have hbig := pwMag_bigG hL E (fun _ yd ax => pwTailCR DL DE (pgE E (pwT lg ax yd)) yd ax)
    hxf hx0 hx1 hn53
  rw [← pgMag_eq_pwMag lg (pgE E) (pwTailCR DL DE) E] at hbig
  rcases hbig with ⟨hm, hr⟩ | ⟨hm, hr⟩
  · rw [hm]; exact ⟨by norm_num, rn32_tiny (zpow_pos hx0 _) hr⟩
  · rw [hm]; exact ⟨by norm_num, rn32_huge hr⟩

/-- **`pownf` correctly rounded** (axioms `Mathri.TMD.powf_tmd` and `Mathri.TMD.pownf_tmd`). -/
theorem pownf_cr_fma {lg : Binary32 → Binary64} (hL : PwLogSpec lg)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true) :
    PownSpec32CR (pownfG (pgMag lg (pgE E) (pwTailCR DL DE))) := by
  refine ⟨fun x n hxf hx0 => ?_, pownfG_ends _⟩
  refine (pownfG_dom _ (fun z r => r ≠ 0 ∧ RN32 z r) ⟨one_ne_zero, rn32_one⟩
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, rn32_neg hm h.1 h.2⟩)
    (fun hn ax h1 h2 => ?_) hxf hx0).2
  obtain ⟨hm, hc⟩ := pgnMag_cr hL hE hI hDL hLL hDE hEL h1 h2 hn
  exact ⟨hm, (zpow_pos h2 _).ne', hc⟩

end Mathri.Pow
