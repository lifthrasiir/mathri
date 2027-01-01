/-
The rounded `hypot` of the directed modes with FMA, or NaN: what `mathri_hypot_cr` tries first. With `a >= b` the
larger and smaller of `|x|`, `|y|`,

* `a + 2^-60·b`, rounded once, when the word of `a` is at least `28·2^52` above that of `b`: as the norm, it is `a`,
  or lies strictly between `a` and the next number;
* otherwise the kernel `anKer` and the test `Mathri.F64.zivDD`, on `a`, `b` themselves for `a` in `[2^-400, 2^500)`;
* for the rest of `[2^-962, 2^1022)`, `anCR`, which scales `a` into that range.
-/
module

public import Mathri.Hypot.F64.AnyMode.Root
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.F64.Ovf
import Mathri.F64.Special
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Hypot.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The kernel and the test on `A >= B` in the kernel's range. -/
noncomputable def crKer (m : Mode) (A B : Binary64) : Binary64 :=
  zivDD m (ExecFloat.Binary.ofNatBits wAnE) (anKer m A B).1 (anKer m A B).2

/-- The rounded function, or NaN. -/
noncomputable def crF (m : Mode) (x y : Binary64) : Binary64 :=
  let wa := anHi x y
  let wb := anLo x y
  let a := if decide (absW x < absW y) = true then absW y else absW x
  let b := if decide (absW x < absW y) = true then absW x else absW y
  if (0x7fffffffffffffff#64).toNat < (farW 0x7fefffffffffffff#64 wa wb).toNat then
    ExecFloat.Binary.fma b (ExecFloat.Binary.ofNatBits 0x3c30000000000000) a m
  else if (wa - 0x26f0000000000000#64).toNat < (0x3840000000000000#64).toNat then crKer m a b
  else if (wa - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat then
    ExecFloat.Binary.mul (crKer m (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wa.toNat) (anK wa) m)
      (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wb.toNat) (anK wa) m)) (anKi wa) m
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The far case. -/
private theorem far_fma {m : Mode} (hm : Directed m) {x y : Binary64}
    (h2 : (anHi x y).toNat < 0x7fefffffffffffff)
    (hf : (0x01bfffffffffffff#64).toNat < (anHi x y - anLo x y).toNat) :
    let r := ExecFloat.Binary.fma (ExecFloat.Binary.ofNatBits (anLo x y).toNat)
      (ExecFloat.Binary.ofNatBits 0x3c30000000000000) (ExecFloat.Binary.ofNatBits (anHi x y).toNat) m
    Fin64 x ∧ Fin64 y ∧ IsRound m (Hypot.norm (val x) (val y)) r := by
  obtain ⟨h3, fx, fy, eN⟩ := finite_words (x := x) (y := y) (by omega)
  obtain ⟨A995, NA⟩ := far_bounds (by omega) h3 hf
  obtain ⟨fa, va, -⟩ := word_val (w := anHi x y) (by omega)
  obtain ⟨fb, vb, -⟩ := word_val (w := anLo x y) (by omega)
  have BA : wordVal (anLo x y).toNat ≤ wordVal (anHi x y).toNat := wordVal_le h3
  have hmax : wordVal (anHi x y).toNat ≤ 9007199254740990 * 2 ^ (971 : ℤ) :=
    le_trans (wordVal_le (by omega : (anHi x y).toNat ≤ 0x7feffffffffffffe)) (by norm_num [wordVal, wordAbs])
  have B0 := wordVal_nn (anLo x y).toNat
  set A := wordVal (anHi x y).toNat
  set B := wordVal (anLo x y).toNat
  have A0 : 0 < A := (two_zpow_pos _).trans_le A995
  obtain ⟨fc, vc⟩ := of_decodes (w := 0x3c30000000000000) (q := 1 / 2 ^ 60) (by decide +kernel)
  have vc' : val (ExecFloat.Binary.ofNatBits 0x3c30000000000000 : Binary64) = 1 / 2 ^ 60 := by
    rw [vc]; push_cast; rfl
  have c0 : 0 ≤ B * (1 / 2 ^ 60) := by positivity
  have c1 : B * (1 / 2 ^ 60) ≤ A / 2 ^ 60 := by linarith only [BA]
  have big : |val (ExecFloat.Binary.ofNatBits (anLo x y).toNat : Binary64) *
      val (ExecFloat.Binary.ofNatBits 0x3c30000000000000 : Binary64) +
      val (ExecFloat.Binary.ofNatBits (anHi x y).toNat : Binary64)| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [va, vb, vc', abs_of_nonneg (add_nonneg c0 A0.le), posMax_eq]
    norm_num at c1 hmax ⊢
    linarith only [c1, hmax]
  obtain ⟨fr, vr⟩ : Fin64 (ExecFloat.Binary.fma (ExecFloat.Binary.ofNatBits (anLo x y).toNat)
      (ExecFloat.Binary.ofNatBits 0x3c30000000000000) (ExecFloat.Binary.ofNatBits (anHi x y).toNat) m) ∧
      val (ExecFloat.Binary.fma (ExecFloat.Binary.ofNatBits (anLo x y).toNat)
        (ExecFloat.Binary.ofNatBits 0x3c30000000000000) (ExecFloat.Binary.ofNatBits (anHi x y).toNat) m) =
      Model.roundAt fmt (val (ExecFloat.Binary.ofNatBits (anLo x y).toNat : Binary64) *
        val (ExecFloat.Binary.ofNatBits 0x3c30000000000000 : Binary64) +
        val (ExecFloat.Binary.ofNatBits (anHi x y).toNat : Binary64)) m := by
    unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_fma]
    exact Model.fma_finite_roundAt fmt_ieee fb fc fa big
  rw [va, vb, vc'] at vr
  have AN : A ≤ Real.sqrt (A ^ 2 + B ^ 2) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨fx, fy, ?_⟩
  rw [eN]
  refine isRound_of fr (vr.trans ?_) (A995.trans AN)
  rcases B0.lt_or_eq with hb | hb
  swap
  · rw [← hb, zero_mul, zero_add, zero_pow two_ne_zero, add_zero, Real.sqrt_sq A0.le]
  have gA : OnGrid A := by rw [← va]; exact onGrid_val fa
  have AN' : A < Real.sqrt (A ^ 2 + B ^ 2) := by
    rw [Real.lt_sqrt A0.le]; exact lt_add_of_pos_right _ (pow_pos hb 2)
  have hc : 0 < B * (1 / 2 ^ 60) := by positivity
  exact round_above hm gA A0 (by linarith only [hc]) (by linarith only [c1, A0]) AN' NA

theorem crF_spec {m : Mode} (hm : Directed m) (x y : Binary64) :
    ExecFloat.Binary.isNaN (crF m x y) = true ∨
      Fin64 x ∧ Fin64 y ∧ IsRound m (Hypot.norm (val x) (val y)) (crF m x y) := by
  have nanq : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) = true :=
    sp64_isNaN_nan
  unfold crF
  dsimp only
  have hK : (0x7fefffffffffffff#64 : BitVec 64).toNat < 2 ^ 63 := by decide
  by_cases h0 : (0x7fffffffffffffff#64).toNat < (farW 0x7fefffffffffffff#64 (anHi x y) (anLo x y)).toNat
  · rw [ite_eq_left h0]
    obtain ⟨h1, h2⟩ := (farW_iff hK (anHi_lt x y).1 (anHi_lt x y).2).1 h0
    obtain ⟨fx, fy, r⟩ := far_fma hm h2 h1
    rw [(sel_words fx fy).1, (sel_words fx fy).2]
    exact .inr ⟨fx, fy, r⟩
  rw [ite_eq_right h0]
  by_cases h3 : (anHi x y - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat
  swap
  · rw [ite_eq_right h3, ite_eq_right]
    · exact .inl nanq
    · intro h2; exact h3 (range_words.2.2 (by have := range_words.1.1 h2; omega))
  have h1 := not_far hK (by
    have := (range_words.2.1 h3).2
    rw [show (0x7fefffffffffffff#64).toNat = 2047 * 2 ^ 52 - 1 from rfl]; omega) h0
  by_cases h2 : (anHi x y - 0x26f0000000000000#64).toNat < (0x3840000000000000#64).toNat
  swap
  · -- scaled: as `anCR`
    have h := anCR_spec hm x y
    unfold anCR anG at h
    dsimp only at h
    rw [show anFar (anHi x y) (anLo x y) = false by unfold anFar; rw [ite_eq_right h1]] at h
    rw [ite_eq_right Bool.false_ne_true, ite_eq_left h3] at h
    rw [ite_eq_right h2, ite_eq_left h3]
    exact h
  rw [ite_eq_left h2]
  obtain ⟨b3, fx, fy, N2, A400, A500, AN, NA, hAB⟩ := mid_bounds h2 h1
  obtain ⟨fa, va, -⟩ := word_val (w := anHi x y) (by have := (words h3).2.1; omega)
  obtain ⟨fb, vb, -⟩ := word_val (w := anLo x y) (by have := (words h3).2.1; omega)
  rw [(sel_words fx fy).1, (sel_words fx fy).2]
  obtain ⟨fh, fl, k1, k2⟩ := anKer_near70 m fa fb (by rwa [va]) (by rwa [va]) (by rw [va, vb]; exact hAB)
    (by rw [va, vb]; exact wordVal_le b3)
  have N0 : 0 ≤ Hypot.norm (val x) (val y) := Real.sqrt_nonneg _
  rw [va, vb, ← N2, Real.sqrt_sq N0] at k1 k2
  rcases ziv_near m fh fl (A400.trans AN) (NA.trans (by
    have := mul_le_mul_of_nonneg_left A500 (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    refine this.trans ?_
    rw [pow_succ' (2 : ℝ) 500]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity : (0 : ℝ) ≤ 2 ^ 500))) k1 k2 with z | z
  · left; unfold crKer; rw [z]; exact nanq
  · exact .inr ⟨fx, fy, z⟩

/-! ## The program -/

/-- `crKer`, on `[B, A]`. -/
def crKerIR : Exp [.f64, .f64] .f64 := anCall (v# 1) (v# 0) (zivDDIR wAnE)

theorem crKerIR_evalM (m : Mode) (pool : Nat → Binary32) (A B : Binary64) :
    crKerIR.evalM m pool (.cons B (.cons A .nil)) = crKer m A B := by
  unfold crKerIR
  rw [anCall_evalM, zivDDIR_evalM]; rfl

/-- The rounded program. -/
def crFn : Fn2D := ⟨"mathri_hypot_cr_any",
  rtShellIR 0x7fefffffffffffff#64
    (.note (.rem "a + 2^-60*b rounds as the norm: both are a, or strictly between a and the next number.") <|
      .fma64 (v# 0) (.f64 0x3c30000000000000) (v# 1))
    "hypot_any_test" crKerIR⟩

theorem crFn_runM (m : Mode) (x y : Binary64) : crFn.runM m x y = crF m x y :=
  rtShellIR_evalM (F := fun a b => ExecFloat.Binary.fma b (ExecFloat.Binary.ofNatBits 0x3c30000000000000) a m)
    (K := crKer m) (crKerIR_evalM m _) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) x y

end Mathri.Hypot.F64.AnyMode
