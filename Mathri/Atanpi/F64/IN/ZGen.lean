/-
`mathri_atanpi_in` with FMA: the first stage of `mathri_atanpi_cr` (`Mathri.Atanpi.ap64KZ0`, and `ap64KY`, which
continues `ap64KZ` beyond the table) and the neighbour test (`Mathri.Atanpi.quickInF`) on
`2^-122 ≤ |x| < 2^54/π`, constants from there on, where the value is within an ulp of `±1/2`
(`Mathri.Atanpi.constF64`), `x/π` below (`Mathri.Atanpi.tnSlowF`), and the program of `Mathri.Atanpi.F64.IN.Gen` as the slow path, which alone needs
the axiom `Mathri.TMD.atanpi_in_tmd`. About 0.1% of the inputs take it.
-/
module

public import Mathri.Atanpi.F64.CR.ZFn
public import Mathri.Atanpi.F64.IN.Const
public import Mathri.Atanpi.F64.IN.Gen
public import Mathri.Atanpi.F64.IN.Quick
public import Mathri.Atanpi.F64.IN.ZWideFn
public import Mathri.Atanpi.F64.TnFn
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atanpi.F64.IN.ConstSpec
import Mathri.Atanpi.F64.IN.ZWideSpec
import Mathri.Atanpi.F64.P0.Spec
import Mathri.Atanpi.F64.TnSpec
import Mathri.Atan.F64.FnEval
import Mathri.Atan.F64.SpecWord

@[expose] public section

namespace Mathri.Atanpi.F64.IN.ZGen

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The kernel on `a = |x|`. -/
def ker (Th Tl : List (BitVec 64)) (a : Binary64) : Binary64 × Binary64 :=
  if (bits64 a).toNat < 0x3f70200000000000 then ap64KZ0 a else ap64KY Th Tl a

/-- The kernel with the sign of `x`. -/
def pair (Th Tl : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  let k := ker Th Tl (d64 (absW x).toNat)
  (a64Sgn k.1 x, a64Sgn k.2 x)

/-- Its program, on `[|x|'s word, x's word, x]`. -/
def pairIR (Th Tl : List (BitVec 64)) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  -- [a, ax, ux, x]
  .let_ "a" (.ofBits64 (v# 0))
  (sgnPairIR (.ite (.expect (.ult (.bits64 (v# 0)) (.word 0x3f70200000000000#64)) false) ap64KZ0IR
    (ap64KYIR Th Tl)))

theorem pairIR_eval (pool : Nat → Binary32) (Th Tl : List (BitVec 64)) (x : Binary64) :
    (pairIR Th Tl).evalP pool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      ((pair Th Tl x).1, (pair Th Tl x).2, ()) := by
  unfold pairIR pair
  rw [a64let_eval]
  refine sgnPairIR_eval pool (S := (ker Th Tl (d64 (absW x).toNat)).1)
    (L := (ker Th Tl (d64 (absW x).toNat)).2) ?_
  change (Exp.ite _ _ _ : Exp [.f64, .u64, .u64, .f64] (.tup [.f64, .f64])).evalP pool
    (.cons (d64 (absW x).toNat) _) = _
  generalize d64 (absW x).toNat = a
  unfold ker
  by_cases h : (bits64 a).toNat < 0x3f70200000000000
  · rw [ite_eq_left h]
    refine (a64ite_T _ ?_).trans (ap64KZ0IR_eval _ _ _)
    exact decide_eq_true h
  · rw [ite_eq_right h]
    refine (a64ite_F _ ?_).trans (ap64KYIR_eval _ _ _ _ _)
    exact decide_eq_false h

/-- `53·2^52 + δ·2^53`, `δ = 139/2^17`. -/
def wNbr : BitVec 64 := 0x035008b000000000#64

private theorem pair_near {x : Binary64} (hx : Fin64 x)
    (h0 : 0x3850000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x43345f306dc9c883) :
    ZNear (1 / 2 ^ 64) (pair F64.CR.ZData.Th F64.CR.ZData.Tl x).1
        (pair F64.CR.ZData.Th F64.CR.ZData.Tl x).2 (atanpiR (val x)) ∧
      |val (pair F64.CR.ZData.Th F64.CR.ZData.Tl x).2| ≤ 1 / 2 ^ 15 * |atanpiR (val x)| := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
  have ha0 : 1 / 2 ^ 122 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) :=
    le_trans (by unfold wordAbs; norm_num) (sp64_le (a := 0x3850000000000000) (by norm_num) h0)
  have hv : atanpiR (val x) = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) *
      atanpiR (val (d64 (absW x).toNat)) := by
    rw [sp64_val_sign hx hn, va]
    split_ifs
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, atanpiR_neg]
  have hσ : |atanpiR (val x)| = |atanpiR (val (d64 (absW x).toNat))| := by
    rw [hv, abs_mul]; split_ifs <;> simp
  suffices h : ZNear (1 / 2 ^ 64) (ker F64.CR.ZData.Th F64.CR.ZData.Tl (d64 (absW x).toNat)).1
      (ker F64.CR.ZData.Th F64.CR.ZData.Tl (d64 (absW x).toNat)).2 (atanpiR (val (d64 (absW x).toNat))) ∧
      |val (ker F64.CR.ZData.Th F64.CR.ZData.Tl (d64 (absW x).toNat)).2| ≤
        |atanpiR (val (d64 (absW x).toNat))| / 2 ^ 15 by
    refine ⟨by rw [hv]; exact znear_sgn h.1, ?_⟩
    unfold pair
    rw [hσ, abs_sgn h.1.2.1]
    linarith only [h.2]
  unfold ker
  by_cases h : (bits64 (d64 (absW x).toNat)).toNat < 0x3f70200000000000
  · rw [ite_eq_left h]
    rw [sp64_bits, ta] at h
    refine ap64KZ0_spec fa (by rw [va]; exact ha0) ?_
    rw [va]
    refine (wordAbs_lt (c := 0x3f70200000000000) hn h).le.trans ?_
    unfold wordAbs; norm_num
  · rw [ite_eq_right h]
    obtain ⟨⟨e1, e2, e3, e4⟩, e5⟩ := ap64KY_spec fa (by
      rw [va]
      rw [sp64_bits, ta] at h
      exact le_trans (by unfold wordAbs; norm_num) (sp64_le (a := 0x3f70200000000000) (by norm_num) (not_lt.1 h)))
      (by rw [va]; exact (sp64_lt hn h1).le.trans (by unfold wordAbs; norm_num)) h
    exact ⟨⟨e1, e2, e3.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)), e4⟩, e5⟩

/-- `mathri_atanpi_in` with FMA. -/
def atanpi_in : CertifiedAtanpiIn where
  fn := ⟨"mathri_atanpi_in", quickInIR 0x3850000000000000#64 0x0ae45f306dc9c883#64 wNbr
    (pairIR F64.CR.ZData.Th F64.CR.ZData.Tl) (tnSlowIR false (constSlow64IR 0x43345f306dc9c883#64
      0x3cbba0cf9236377d#64 (0xbfe0000000000000#64, 0xbfdfffffffffffff#64)
      (0x3fdfffffffffffff#64, 0x3fe0000000000000#64) Gen.atanpi_in.fn "atanpi_in_full"))⟩
  theorem_ := "Mathri.Atanpi.F64.IN.ZGen.atanpi_in"
  sound := by
    rw [quickInIR_run (rest64_tn false (rest64_const _ _ _ _ _ _)) _ (pairIR_eval _ _ _)]
    obtain ⟨h, h1, h2, h3, h4⟩ := Gen.atanpi_in.sound
    have l : (0x43345f306dc9c883#64).toNat = 0x43345f306dc9c883 ∧
      (0x3cbba0cf9236377d#64).toNat = 0x3cbba0cf9236377d := ⟨rfl, rfl⟩
    have l' : (0x3850000000000000#64).toNat = 0x3850000000000000 ∧
      (0x0ae45f306dc9c883#64).toNat = 0x0ae45f306dc9c883 := ⟨rfl, rfl⟩
    have out : ∀ x : Binary64, ¬ (2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000) →
        quickInF 0x3850000000000000#64 0x0ae45f306dc9c883#64 wNbr
          (pair F64.CR.ZData.Th F64.CR.ZData.Tl) (tnSlowF false (constF64 0x43345f306dc9c883#64
            0x3cbba0cf9236377d#64 (0xbfe0000000000000#64, 0xbfdfffffffffffff#64)
            (0x3fdfffffffffffff#64, 0x3fe0000000000000#64) Gen.atanpi_in.fn.run)) x = Gen.atanpi_in.fn.run x := fun x hx => by
      rw [quickInF_out _ _ _ (by decide) (by rw [l'.1, l'.2]; omega), tnSlowF_out _ _ (by omega)]
      exact constF64_slow (by decide) _ _ _ (by rw [l.1, l.2]; omega)
    refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
    · exact quickInF_encl (D := 139 * 2 ^ 36) (by decide) (by norm_num) (by norm_num)
        (lam := 1 / 2 ^ 15) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by decide) (fun k0 k1 => pair_near hx k0 k1) (tnSlowF_spec false tnReal_atanpi (atanpi_const hx (h x hx)))
    · rw [out _ (by rw [sp64_inf_val]; omega)]; exact h1
    · rw [out _ (by rw [sp64_ninf_val]; omega)]; exact h2
    · rw [out x (by have := sp64_nan_word hx; omega)]; exact h3 x hx
    · rw [out x (by rw [sp64_zero hx h0]; omega)]; exact h4 x hx h0

end Mathri.Atanpi.F64.IN.ZGen
