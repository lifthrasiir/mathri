/-
**`powf` and `powrf` correctly rounded** (axiom `Mathri.TMD.powf_tmd`).

The core with the correctly rounded tail (`Mathri.Pow.pwTailCR`) returns the word of `RN(X^y)` for
finite `X = |x| > 0` and finite `y ≠ 0` (`pwMag_cr`):

* `t < -151`: `X^y < 2^-150`, which rounds to `+0`; `t ≥ 128`: `X^y ≥ ovf32`, which gives `+∞`;
* otherwise `E` is within `2^-41·X^y` of `X^y ∈ [2^-152, 2^129]`. When Ziv's test passes, `hi` is
  `RN(X^y)` (`pw_ziv`). Otherwise the accurate path runs on `(double)X` (a normal binary64, so
  `log2`'s word is its own, `l64AccW_normal`) and `yd = (double)y`, with `|y·log2 X| ≤ 152`: what
  its word program needs holds (`pf_pre`, `l64AccLin_pre`), and its word is `RN(X^y)`
  (`pfAcc_spec`, with `PowFar` from `powf_far`).

The shells pass `RN` through the sign (`rn32_neg`).
-/
import Mathri.Pow.F32.CR.Fn
import Mathri.Pow.F32.CR.AccSpec
import Mathri.Pow.F32.CR.Far

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 hiding f64w

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

/-- On a normal positive binary64, the word that `log2`'s accurate path takes is its own. -/
theorem l64AccW_normal {x : Binary64} (hx : Fin64 x) (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) :
    l64AccW x = ExecFloat.Binary.toNatBits x := by
  have hw := toNatBits_lt64 x
  have hp : (0 : ℝ) < 2 ^ (-1022 : ℤ) := by positivity
  have h1 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    have h1 := (word_cmp hx (c := 2 ^ 52) le_rfl).1 (by omega)
    have h2 : wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) := by unfold wordAbs; norm_num
    rw [h2, abs_of_pos (lt_of_lt_of_le hp h)] at h1
    linarith only [h1, h]
  have h2 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign x hx).2.1 (by omega)
    linarith only [this, h, hp]
  have e : wMinN.toNat = 2 ^ 52 := rfl
  have hc : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, e]; omega
  unfold l64AccW l64Pre
  rw [ite_eq_right hc]
  simp only [BitVec.or_zero, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hw

/-- `|y| ≥ 2^-149` for a nonzero finite binary32. -/
theorem abs_ge_149 {y : Binary32} (hf : F32.Fin32 y) (h0 : F32.val y ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val y| := by
  have := (val_pos_bounds (F32.abs_fin hf) (by rw [F32.val_abs hf]; exact abs_pos.2 h0)).1
  rw [F32.val_abs hf] at this
  exact le_trans (by norm_num) this

/-- The bounds of `X^y` on the middle range. -/
theorem pw_R_bounds {Yl : ℝ} (h1 : -152 ≤ Yl) (h2 : Yl ≤ 129) :
    1 / 2 ^ 160 ≤ (2 : ℝ) ^ Yl ∧ (2 : ℝ) ^ Yl ≤ 2 ^ 129 := by
  constructor
  · calc (1 : ℝ) / 2 ^ 160 ≤ 2 ^ ((-152 : ℤ) : ℝ) := by
          rw [Mathri.Real.two_rpow_int]; norm_num
      _ ≤ 2 ^ Yl := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact h1)
  · calc (2 : ℝ) ^ Yl ≤ 2 ^ ((129 : ℤ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact h2)
      _ = 2 ^ 129 := by rw [Mathri.Real.two_rpow_int]; norm_num

/-- The accurate branch of the tail. -/
theorem pwTail_acc {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {y : Binary32} (hyf : F32.Fin32 y) (hy0 : F32.val y ≠ 0)
    (ht1 : -152 ≤ F32.val y * Real.logb 2 (F32.val (ofW32 ax)))
    (ht2 : F32.val y * Real.logb 2 (F32.val (ofW32 ax)) ≤ 1289 / 10) :
    let z := (pfAccIR DL DE [.u64, .u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w) (pfEnv ax (extF y))
    z.toNat < 2 ^ 31 ∧ RN32 (ofW32 z) (F32.val (ofW32 ax) ^ F32.val y) := by
  intro z
  obtain ⟨hyd, hydv⟩ := ext_spec hyf
  obtain ⟨hxdf, hxdv⟩ := ext_spec hxf
  set xd := extF (ofW32 ax)
  have hxd0 : 0 < val xd := hxdv ▸ hx0
  have hXb := (val_pos_bounds hxf hx0).1
  have hW : l64AccW xd = ExecFloat.Binary.toNatBits xd :=
    l64AccW_normal hxdf (by rw [hxdv]; exact le_trans (by norm_num) hXb)
  have hy149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |val (extF y)| := by rw [hydv]; exact abs_ge_149 hyf hy0
  have hy128 : |val (extF y)| ≤ 2 ^ (128 : ℤ) := by rw [hydv]; exact abs_le_128 hyf
  have hlt : |Real.logb 2 (val xd) * val (extF y)| ≤ 256 := by
    rw [hxdv, hydv, mul_comm, abs_le]; constructor <;> linarith only [ht1, ht2]
  obtain ⟨q1, q2, q3⟩ := pf_pre hI hDL hxdf hxd0 hyd hy149 hy128 hlt
  have ha := (l64AccLin_pre hI hDL hxdf hxd0).1
  rw [hW] at ha q3
  have hpre : PfPre DL (ExecFloat.Binary.toNatBits xd) (ExecFloat.Binary.toNatBits (extF y)) :=
    ⟨ha, q1, q2, q3⟩
  have ex : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits xd)).toNat = ExecFloat.Binary.toNatBits xd := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  have ey : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF y))).toNat =
      ExecFloat.Binary.toNatBits (extF y) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  have hev := pfAccIR_eval (fun w => ExecFloat.Binary.ofNatBits w) hLL (L64AccOK_spec hDL).2.2.2.2.2.2
    hEL (pfEnv ax (extF y)) (wx := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits xd))
    (wy := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF y))) rfl rfl (by rw [ex, ey]; exact hpre)
  rw [ex, ey] at hev
  obtain ⟨hb, hrn⟩ := pfAcc_spec hI hDL hDE hxdf hxd0 hyd hy149
    (by rw [hxdv, hydv, mul_comm]; linarith only [ht1]) (by rw [hxdv, hydv, mul_comm]; exact ht2)
    (fun a b => by rw [hxdv, hydv] at a b ⊢; exact powf_far hxf hx0 hyf a b)
  rw [hW] at hb hrn
  rw [hxdv, hydv] at hrn
  have hz : z.toNat = pfAcc DL DE (ExecFloat.Binary.toNatBits xd) (ExecFloat.Binary.toNatBits (extF y)) := by
    show ((pfAccIR DL DE [.u64, .u64]).evalP _ (pfEnv ax (extF y))).toNat = _
    rw [hev, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [hz]; exact hb, ?_⟩
  show RN32 (ExecFloat.Binary.ofNatBits z.toNat) _
  rw [hz]
  exact hrn

/-- **The correctly rounded magnitude.** On finite `X = |x| > 0` and finite `y ≠ 0`, the core with
the correctly rounded tail returns the word of `RN(X^y)`, below `2^31`. -/
theorem pwMag_cr {W : L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ} (hL : L2Inst W a1 a2 a3 a4 a5 a6 a7)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {y : Binary32} (hyf : F32.Fin32 y) (hy0 : F32.val y ≠ 0) :
    (pwMag (l2KerF W) E (pwTailCR DL DE) ax (extF y)).toNat < 2 ^ 31 ∧
      RN32 (ofW32 (pwMag (l2KerF W) E (pwTailCR DL DE) ax (extF y)))
        (F32.val (ofW32 ax) ^ F32.val y) := by
  obtain ⟨hyd, hydv⟩ := ext_spec hyf
  have hy128 : |val (extF y)| ≤ 2 ^ (128 : ℤ) := by rw [hydv]; exact abs_le_128 hyf
  obtain ⟨htf, hmid, -, -⟩ := pwT_spec hL hxf hx0 hyd hy128
  obtain ⟨-, hlo, hhi, hcore⟩ := pwCore_spec hL hE hxf hx0 hyd hy128
  have hXY := rpow_eq_two_rpow hx0 (F32.val y)
  simp only [hydv] at hmid hlo hhi hcore
  have hR0 : 0 < F32.val (ofW32 ax) ^ F32.val y := Real.rpow_pos_of_pos hx0 _
  have hinf : infOf32 (F32.val (ofW32 ax) ^ F32.val y) = ofW32 0x7f800000#32 := by
    unfold infOf32; rw [ite_eq_right (not_lt.2 hR0.le)]; rfl
  obtain ⟨hM151f, hM151⟩ := wM151_spec
  obtain ⟨h128f, h128⟩ := w128_spec
  unfold pwMag
  simp only []
  generalize pwT (l2KerF W) ax (extF y) = t at htf hmid hlo hhi hcore ⊢
  by_cases h1 : t < f64w wM151
  · -- `+0`
    have h1' : val t < -151 := by rw [lt_iff htf hM151f, hM151] at h1; exact h1
    simp only [decide_eq_true h1, ite_true, BitVec.toNat_ofNat]
    have hR := hlo h1'
    have hR' : F32.val (ofW32 ax) ^ F32.val y < 1 / 2 ^ 150 := by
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
      have ht1 : -152 ≤ F32.val y * Real.logb 2 (F32.val (ofW32 ax)) := by
        linarith only [hd.2, h1']
      have ht2 : F32.val y * Real.logb 2 (F32.val (ofW32 ax)) ≤ 1289 / 10 := by
        linarith only [hd.1, h2']
      obtain ⟨hRlo, hRhi⟩ := pw_R_bounds ht1 (by linarith only [ht2])
      rw [← hXY] at hRlo hRhi
      unfold pwTailCR
      dsimp only
      generalize pwE E t = e at hEf hEb
      by_cases hp : wordOf (rndF (e * f64w wPhi)) = wordOf (rndF (e * f64w wPlo))
      · rw [ite_eq_left (decide_eq_true hp)]
        obtain ⟨hb, hrn⟩ := pw_ziv hEf hRlo hRhi hEb hp
        have hw : (wordOf (rndF (e * f64w wPhi))).toNat =
            ExecFloat.Binary.toNatBits (rndF (e * f64w wPhi)) := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (F32.bits32_lt' _)
        have hofw : ofW32 (wordOf (rndF (e * f64w wPhi))) = rndF (e * f64w wPhi) := by
          show ExecFloat.Binary.ofNatBits (wordOf (rndF (e * f64w wPhi))).toNat = _
          rw [hw]; exact ExecFloat.Binary.ofNatBits_toNatBits _
        rw [hofw, hw]
        exact ⟨hb, hrn⟩
      · rw [ite_eq_right (by simpa using hp)]
        exact pwTail_acc hI hDL hLL hDE hEL hxf hx0 hyf hy0 ht1 ht2
    · -- `+∞`
      have h2' : 128 ≤ val t := by rw [lt_iff htf h128f, h128] at h2; exact not_lt.1 h2
      simp only [decide_eq_false h2, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
      have hR := hhi h2'
      refine ⟨by norm_num, fun h => ?_, fun _ => hinf.symm⟩
      rw [abs_of_pos hR0] at h; linarith only [h, hR]

/-! ## The shells -/

theorem rn32_one : RN32 (ExecFloat.Binary.ofNatBits 0x3f800000) 1 := by
  have h := of_toRat32' (v := (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32)) (q := 1)
    (by decide +kernel)
  refine ⟨fun _ => ⟨h.1, ?_⟩, fun h' => ?_⟩
  · rw [h.2, Rat.cast_one, roundAt_one (by norm_num) (by norm_num)]
  · rw [abs_one, ovf32_eq] at h'; norm_num at h'

theorem rn32_neg {m : BitVec 32} {r : ℝ} (hm : m.toNat < 2 ^ 31) (hr0 : r ≠ 0)
    (h : RN32 (ofW32 m) r) : RN32 (ofW32 (m ||| 0x80000000#32)) (-r) := by
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · rw [ofW32_or_sign hm, abs_neg] at *
    obtain ⟨hf, hv⟩ := h.1 hr
    exact ⟨F32.neg_fin hf, by rw [F32.val_neg hf, hv, Model.roundAt_neg_nearest]⟩
  · rw [abs_neg] at hr
    have hi := h.2 hr
    have hm' : m.toNat = ExecFloat.Binary.toNatBits (infOf32 r) := by rw [← toNatBits_ofW32, hi]
    unfold infOf32 at hm' ⊢
    rcases lt_or_gt_of_ne hr0 with hn | hp
    · rw [ite_eq_left hn] at hm'
      have : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0xff800000 : Binary32) = 0xff800000 := by
        decide
      omega
    · rw [ite_eq_right (not_lt.2 hp.le)] at hm'
      rw [ite_eq_left (by linarith only [hp])]
      have : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x7f800000 : Binary32) = 0x7f800000 := by
        decide
      have hm2 : m = 0x7f800000#32 := BitVec.eq_of_toNat_eq (by rw [hm', this]; rfl)
      subst hm2
      decide

/-- **`powf` correctly rounded** (axiom `Mathri.TMD.powf_tmd`). -/
theorem powf_cr {W : L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ} (hL : L2Inst W a1 a2 a3 a4 a5 a6 a7)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true) :
    PowSpec32CR (powfG (pwMag (l2KerF W) E (pwTailCR DL DE))) := by
  refine ⟨fun x y hd => ?_, powfG_ends _⟩
  refine (powfG_dom _ (fun z r => r ≠ 0 ∧ RN32 z r) ⟨one_ne_zero, rn32_one⟩
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, rn32_neg hm h.1 h.2⟩)
    (fun ax y h1 h2 h3 h4 => ?_) hd).2
  obtain ⟨hm, hc⟩ := pwMag_cr hL hE hI hDL hLL hDE hEL h1 h2 h3 h4
  exact ⟨hm, (Real.rpow_pos_of_pos h2 _).ne', hc⟩

/-- **`powrf` correctly rounded** (axiom `Mathri.TMD.powf_tmd`). -/
theorem powrf_cr {W : L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ} (hL : L2Inst W a1 a2 a3 a4 a5 a6 a7)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true) :
    PowrSpec32CR (powrfG (pwMag (l2KerF W) E (pwTailCR DL DE))) :=
  ⟨fun _ _ hd => powrfG_dom _ RN32 rn32_one
    (fun _ _ h1 h2 h3 h4 => (pwMag_cr hL hE hI hDL hLL hDE hEL h1 h2 h3 h4).2) hd, powrfG_ends _⟩

end Mathri.Pow
