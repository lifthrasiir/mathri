/-
**`powf` and `powrf` correctly rounded, with FMA** (axiom `Mathri.TMD.powf_tmd`): the proof of
`Mathri.Pow.powf_cr` for the core with FMA (`Mathri.Pow.pgMag`). Only the bound on `E` changes
(`Mathri.Pow.pgCore_specG`); the test of Ziv (`pw_ziv`) and the accurate path are those of the
FMA-free program.
-/
module

public import Mathri.Pow.F32.CR.Fma.Kernel
import Mathri.Pow.F32.CR.Spec
public import Mathri.Pow.F32.CR.Fn
import Mathri.Pow.F32.CR.AccSpec
import Mathri.Pow.F32.CR.Far
public import Mathri.Pow.F32.ShellR

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.Log2

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

/-- **The correctly rounded magnitude.** On finite `X = |x| > 0` and a finite exponent `yd` with
`2^-149 ≤ |yd| ≤ 2^128`, where `X^yd` is far from the rounding boundaries, the core with the
correctly rounded tail returns the word of `RN(X^yd)`, below `2^31`. -/
theorem pgMag_crG {lg : Binary32 → Binary64} (hL : PwLogSpec lg)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {yd : Binary64} (hyd : Fin64 yd) (hy149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |val yd|)
    (hy128 : |val yd| ≤ 2 ^ (128 : ℤ))
    (hfar : 1 / 2 ^ 151 ≤ F32.val (ofW32 ax) ^ val yd →
      F32.val (ofW32 ax) ^ val yd ≤ 2 ^ 128 →
      PowFar (F32.val (ofW32 ax) ^ val yd)) :
    (pgMag lg (pgE E) (pwTailCR DL DE) ax yd).toNat < 2 ^ 31 ∧
      RN32 (ofW32 (pgMag lg (pgE E) (pwTailCR DL DE) ax yd))
        (F32.val (ofW32 ax) ^ val yd) := by
  obtain ⟨htf, hmid, -, -⟩ := pwT_specG hL hxf hx0 hyd hy128
  obtain ⟨-, hlo, hhi, hcore⟩ := pgCore_specG hL hE hxf hx0 hyd hy128
  have hXY := rpow_eq_two_rpow hx0 (val yd)
  have hR0 : 0 < F32.val (ofW32 ax) ^ val yd := Real.rpow_pos_of_pos hx0 _
  have hinf : infOf32 (F32.val (ofW32 ax) ^ val yd) = ofW32 0x7f800000#32 := by
    unfold infOf32; rw [ite_eq_right (not_lt.2 hR0.le)]; rfl
  obtain ⟨hM151f, hM151⟩ := wM151_spec
  obtain ⟨h128f, h128⟩ := w128_spec
  unfold pgMag
  simp only []
  generalize pwT lg ax yd = t at htf hmid hlo hhi hcore ⊢
  by_cases h1 : t < f64w wM151
  · -- `+0`
    have h1' : val t < -151 := by rw [lt_iff htf hM151f, hM151] at h1; exact h1
    simp only [decide_eq_true h1, ite_true, BitVec.toNat_ofNat]
    have hR := hlo h1'
    have hR' : F32.val (ofW32 ax) ^ val yd < 1 / 2 ^ 150 := by
      rw [show (1 : ℝ) / 2 ^ 150 = 2 ^ (-150 : ℤ) by norm_num]; exact hR
    refine ⟨by norm_num, fun _ => ⟨zero_w32.1, ?_⟩, fun h => ?_⟩
    · rw [zero_w32.2, roundAt_tiny (by rw [abs_of_pos hR0]; exact hR')]
    · rw [abs_of_pos hR0, ovf32_eq] at h; linarith only [h, hR']
  · have h1' : -151 ≤ val t := by
      rw [lt_iff htf hM151f, hM151] at h1; exact not_lt.1 h1
    simp only [decide_eq_false h1, Bool.false_eq_true, ite_false]
    by_cases h2 : t < f64w w128
    · have h2' : val t < 128 := by rw [lt_iff htf h128f, h128] at h2; exact h2
      simp only [decide_eq_true h2, ite_true]
      obtain ⟨hEf, hEb⟩ := hcore h1' h2'
      have hd := abs_le.1 (hmid h1' h2')
      have ht1 : -152 ≤ val yd * Real.logb 2 (F32.val (ofW32 ax)) := by
        linarith only [hd.2, h1']
      have ht2 : val yd * Real.logb 2 (F32.val (ofW32 ax)) ≤ 1289 / 10 := by
        linarith only [hd.1, h2']
      obtain ⟨hRlo, hRhi⟩ := pw_R_bounds ht1 (by linarith only [ht2])
      rw [← hXY] at hRlo hRhi
      unfold pwTailCR
      dsimp only
      generalize pgE E t = e at hEf hEb
      by_cases hp : wordOf (rndF (e * f64w wPhi)) = wordOf (rndF (e * f64w wPlo))
      · rw [ite_eq_left (decide_eq_true hp)]
        obtain ⟨hb, hrn⟩ := pw_ziv hEf hRlo hRhi hEb hp
        have hw : (wordOf (rndF (e * f64w wPhi))).toNat =
            ExecFloat.Binary.toNatBits (rndF (e * f64w wPhi)) := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (F32.bits32_lt _)
        have hofw : ofW32 (wordOf (rndF (e * f64w wPhi))) = rndF (e * f64w wPhi) := by
          show ExecFloat.Binary.ofNatBits (wordOf (rndF (e * f64w wPhi))).toNat = _
          rw [hw]; exact ExecFloat.Binary.ofNatBits_toNatBits _
        rw [hofw, hw]
        exact ⟨hb, hrn⟩
      · rw [ite_eq_right (by simpa using hp)]
        exact pwTail_acc hI hDL hLL hDE hEL hxf hx0 hyd hy149 hy128 hfar ht1 ht2
    · -- `+∞`
      have h2' : 128 ≤ val t := by rw [lt_iff htf h128f, h128] at h2; exact not_lt.1 h2
      simp only [decide_eq_false h2, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
      have hR := hhi h2'
      refine ⟨by norm_num, fun h => ?_, fun _ => hinf.symm⟩
      rw [abs_of_pos hR0] at h; linarith only [h, hR]

/-- The magnitude on the binary64 of a finite binary32 `y ≠ 0`. -/
private theorem pgMag_cr {lg : Binary32 → Binary64} (hL : PwLogSpec lg)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {y : Binary32} (hyf : F32.Fin32 y) (hy0 : F32.val y ≠ 0) :
    (pgMag lg (pgE E) (pwTailCR DL DE) ax (extF y)).toNat < 2 ^ 31 ∧
      RN32 (ofW32 (pgMag lg (pgE E) (pwTailCR DL DE) ax (extF y)))
        (F32.val (ofW32 ax) ^ F32.val y) := by
  obtain ⟨hyd, hydv⟩ := ext_spec hyf
  have := pgMag_crG hL hE hI hDL hLL hDE hEL hxf hx0 hyd (by rw [hydv]; exact abs_ge_149 hyf hy0)
    (by rw [hydv]; exact abs_le_128 hyf)
    (fun a b => by rw [hydv] at a b ⊢; exact powf_far hxf hx0 hyf a b)
  rwa [hydv] at this

/-- **`powf` correctly rounded** (axiom `Mathri.TMD.powf_tmd`). -/
theorem powf_cr_fma {lg : Binary32 → Binary64} (hL : PwLogSpec lg)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true) :
    PowSpec32CR (powfG (pgMag lg (pgE E) (pwTailCR DL DE))) := by
  refine ⟨fun x y hd => ?_, powfG_ends _⟩
  refine (powfG_dom _ (fun z r => r ≠ 0 ∧ RN32 z r) ⟨one_ne_zero, rn32_one⟩
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, rn32_neg hm h.1 h.2⟩)
    (fun ax y h1 h2 h3 h4 => ?_) hd).2
  obtain ⟨hm, hc⟩ := pgMag_cr hL hE hI hDL hLL hDE hEL h1 h2 h3 h4
  exact ⟨hm, (Real.rpow_pos_of_pos h2 _).ne', hc⟩

/-- **`powrf` correctly rounded** (axiom `Mathri.TMD.powf_tmd`). -/
theorem powrf_cr_fma {lg : Binary32 → Binary64} (hL : PwLogSpec lg)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true) :
    PowrSpec32CR (powrfG (pgMag lg (pgE E) (pwTailCR DL DE))) :=
  ⟨fun _ _ hd => powrfG_dom _ RN32 rn32_one
    (fun _ _ h1 h2 h3 h4 => (pgMag_cr hL hE hI hDL hLL hDE hEL h1 h2 h3 h4).2) hd, powrfG_ends _⟩

end Mathri.Pow
