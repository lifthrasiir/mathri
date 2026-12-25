/-
The binary64 `erf` where its rows (`Mathri.Erf.erfHeadIR`) end, within an ulp (docs/erf.md):

    95.5/16 ≤ |x|, and ±∞:      ±1
    |x| < 2^-30, and NaN:       x·RN(2/√π)

The SPMD versions choose between the two without a branch, and `x` is `0` in the product where it is not the
result: a huge one would overflow.
-/
module

public import Mathri.Erf.F64.Row.Fn
public import Mathri.Erf.F64.Fn
public import Mathri.Erf.Spec
import Mathri.Erf.F64.P0.Spec
import Mathri.F64.Class
import Mathri.F64.Err
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.Word
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation
import Mathri.F64.Bits
import all Mathri.Erf.F64.Tiny

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats
open FloatLib.Numerics (erf erf_neg)

/-- The word of `RN(2/√π)`. -/
def erC : ℕ := 0x3ff20dd750429b6d

/-- The model. -/
def erfTail (x : Binary64) : Binary64 :=
  if (absW x - BitVec.ofNat 64 erLo).toNat < 0x7ff0000000000001 - erLo then
    if ExecFloat.Binary.toNatBits x < 0x8000000000000000 then f64w eOne64 else f64w eMOne64
  else x * f64w erC

/-- The program, on `[ax, ux, x]`. -/
def erfTailIR : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem
      "|x| >= 95.5/16: +-1. |x| < 2^-30 and NaN: x*(2/sqrt(pi)); x is 0 in the product where \
          that is not\nthe result, so that it cannot overflow.") <|
  .let_ "large" (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 erLo))) (.word (BitVec.ofNat 64 (0x7ff0000000000001 - erLo)))) <|
  .let_ "y" (.mul64 (.ite (v# 0) (.f64 0) (v# 3)) (.f64 erC)) <|
  -- [y, large, ax, ux, x]
  .ite (v# 1) (.ite (.ult (v# 3) (.word 0x8000000000000000#64)) (.f64 eOne64) (.f64 eMOne64)) (v# 0)

theorem erfTailIR_eval (x : Binary64) :
    erfTailIR.evalP rwPool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = erfTail x := by
  unfold erfTailIR erfTail
  rw [note_eval, let_eval, let_eval]
  refine (ite_eval (P := (absW x - BitVec.ofNat 64 erLo).toNat < 0x7ff0000000000001 - erLo) rfl
    (ite_eval (P := ExecFloat.Binary.toNatBits x < 0x8000000000000000) ?_ rfl rfl)
    (congrArg (· * f64w erC) (ite_eval (P := (absW x - BitVec.ofNat 64 erLo).toNat < 0x7ff0000000000001 - erLo)
      rfl rfl rfl))).trans ?_
  · show decide ((bits64 x).toNat < _) = _
    rw [sp64_bits]; rfl
  · split_ifs <;> rfl

private theorem erC_near : Fin64 (f64w erC) ∧ val (f64w erC) ≤ 2 ∧ 1 ≤ val (f64w erC) ∧
    |val (f64w erC) - 2 / √Real.pi| ≤ 1 / 2 ^ 55 := by
  obtain ⟨f, v⟩ := of_decodes (w := erC) (q := 5081767996463981 / 2 ^ 52) (by decide +kernel)
  change val (f64w erC) = _ at v
  have h := abs_le.1 k0_close
  refine ⟨f, by rw [v]; norm_num, by rw [v]; norm_num, ?_⟩
  rw [v, abs_le]; push_cast
  unfold tC at h
  constructor <;> linarith only [h.1, h.2]

/-- `erf` is small near `0`. -/
theorem erf_abs_small {x : ℝ} (h : |x| ≤ 1 / 2 ^ 30) : |erf x| ≤ 1 / 2 ^ 29 := by
  obtain ⟨-, c2, c1, hc⟩ := erC_near
  have a0 := abs_nonneg x
  have hl := erf_lin a0 (h.trans (le_of_eq (by norm_num)))
  have e : |erf x| = |erf (|x|)| := by
    rcases le_or_gt 0 x with s | s
    · rw [abs_of_nonneg s]
    · rw [abs_of_neg s, erf_neg, abs_neg]
  have h1 : 2 / √Real.pi ≤ 3 / 2 := k0_le
  have h2 := mul_le_mul_of_nonneg_right h1 a0
  have h0 : 0 ≤ 2 / √Real.pi * |x| := by positivity
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  rw [e, abs_le]
  constructor <;> linarith only [h, l1, l2, h2, h0, a0, show (1 : ℝ) / 2 ^ 30 * (2 - 3 / 2 - 1 / 2 ^ 61) ≥ 0 by norm_num]

/-- `x·RN(2/√π)` before its rounding, below `2^-30`. -/
theorem erC_real {x : ℝ} (h : |x| ≤ 1 / 2 ^ 30) :
    |x * val (f64w erC) - erf x| ≤ 1 / 2 ^ 54 * |x| := by
  obtain ⟨-, -, -, hc⟩ := erC_near
  set c := val (f64w erC)
  have a0 := abs_nonneg x
  have hl := erf_lin a0 (h.trans (le_of_eq (by norm_num)))
  have h1 : |c * |x| - 2 / √Real.pi * (|x|)| ≤ 1 / 2 ^ 55 * |x| := by
    rw [← sub_mul, abs_mul, abs_of_nonneg a0]; exact mul_le_mul_of_nonneg_right hc a0
  have h2 : |x * c - erf x| = |c * |x| - erf (|x|)| := by
    rcases le_or_gt 0 x with s | s
    · rw [abs_of_nonneg s, mul_comm]
    · rw [abs_of_neg s, erf_neg, ← abs_neg]; congr 1; ring
  rw [h2]
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  obtain ⟨m1, m2⟩ := abs_le.1 h1
  rw [abs_le]
  constructor <;> linarith only [l1, l2, m1, m2, a0]

/-- `x·RN(2/√π)` below `2^-30`, against `erf x`. -/
theorem erC_mul {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 30) :
    Fin64 (x * f64w erC) ∧ |val (x * f64w erC) - erf (val x)| ≤ 1 / 2 ^ 80 := by
  obtain ⟨fc, c2, c1, -⟩ := erC_near
  have h1 := erC_real h
  have hp : |val x * val (f64w erC)| ≤ 1 / 2 ^ 29 := by
    rw [abs_mul, abs_of_nonneg (by linarith only [c1] : (0 : ℝ) ≤ val (f64w erC))]
    have := mul_le_mul h c2 (by linarith only [c1]) (by norm_num)
    exact this.trans (by norm_num)
  have fy : Fin64 (x * f64w erC) := mul_fin hx fc (hp.trans (le_trans (by norm_num) two64_le))
  refine ⟨fy, ?_⟩
  rw [mul_val fy]
  have h2 := roundAt_err (val x * val (f64w erC))
  rw [u_eq] at h2
  have h3 := abs_sub_le (Formats.BinaryInterchange.Model.roundAt fmt (val x * val (f64w erC)))
    (val x * val (f64w erC)) (erf (val x))
  have h4 := η_le
  linarith only [h1, h2, h3, h4, hp, h, show (1 : ℝ) / 9007199254740992 * (1 / 2 ^ 29) + 1 / 2 ^ 200 +
    1 / 2 ^ 54 * (1 / 2 ^ 30) ≤ 1 / 2 ^ 80 by norm_num]

/-- `x·RN(2/√π)` below `2^-30`. -/
private theorem erfTail_tiny {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 30) :
    Fin64 (x * f64w erC) ∧ |val (x * f64w erC) - erf (val x)| ≤ ulp (erf (val x)) := by
  obtain ⟨fc, c2, c1, hc⟩ := erC_near
  set c := val (f64w erC)
  have a0 := abs_nonneg (val x)
  have hl := erf_lin a0 (h.trans (le_of_eq (by norm_num)))
  have fy : Fin64 (x * f64w erC) := mul_fin hx fc (by
    rw [abs_mul, abs_of_nonneg (by linarith only [c1] : (0 : ℝ) ≤ c)]
    have := mul_le_mul h c2 (by linarith only [c1]) (by norm_num)
    exact this.trans (le_trans (by norm_num) two64_le))
  refine ⟨fy, ?_⟩
  rw [mul_val fy]
  refine Mathri.F64.faithful ?_
  -- on `|x|`
  have h1 : |c * |val x| - 2 / √Real.pi * (|val x|)| ≤ 1 / 2 ^ 55 * |val x| := by
    rw [← sub_mul, abs_mul, abs_of_nonneg a0]; exact mul_le_mul_of_nonneg_right hc a0
  have h2 : |val x * c - erf (val x)| = |c * |val x| - erf (|val x|)| := by
    rcases le_or_gt 0 (val x) with s | s
    · rw [abs_of_nonneg s, mul_comm]
    · rw [abs_of_neg s, erf_neg, ← abs_neg]; congr 1; ring
  have h3 : ulp (erf (val x)) = ulp (erf |val x|) := by
    rcases le_or_gt 0 (val x) with s | s
    · rw [abs_of_nonneg s]
    · rw [abs_of_neg s, erf_neg, ulp_neg]
  rw [h2, h3]
  have h4 := ulp_ge (erf |val x|)
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  obtain ⟨m1, m2⟩ := abs_le.1 h1
  have h5 := le_abs_self (erf |val x|)
  have h6 := mul_le_mul_of_nonneg_right c1 a0
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h4
  rw [abs_le]
  constructor <;> linarith only [h4, h5, h6, l1, l2, m1, m2, a0]

/-- **Outside the rows** the tail is within an ulp. -/
theorem erfTail_fin {x : Binary64} (hx : Fin64 x)
    (hr : ¬ (absW x - BitVec.ofNat 64 erLo).toNat < erN) :
    Fin64 (erfTail x) ∧ |val (erfTail x) - erf (val x)| ≤ ulp (erf (val x)) := by
  have hf := sp64_fin_lt hx
  have hw := sp64_absW x
  have hb : (absW x - BitVec.ofNat 64 erLo).toNat < 0x7ff0000000000001 - erLo →
      ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64 := by
    intro h1
    rw [BitVec.toNat_sub, hw, BitVec.toNat_ofNat] at hr h1
    unfold erLo erN at *; unfold wBig64; omega
  unfold erfTail
  split_ifs with h1 h2
  · have := e64_big hx (hb h1)
    rwa [ite_eq_left h2] at this
  · have := e64_big hx (hb h1)
    rwa [ite_eq_right h2] at this
  · refine erfTail_tiny hx ?_
    rw [BitVec.toNat_sub, hw, BitVec.toNat_ofNat] at h1
    have := ((word_cmp hx (c := erLo) (by unfold erLo; norm_num)).1 (by unfold erLo at *; omega)).le
    exact this.trans (le_of_eq (by unfold wordAbs erLo; norm_num))

/-- A product with a NaN. -/
theorem nan_mul64 {x : Binary64} (h : ExecFloat.Binary.isNaN x = true) (y : Binary64) :
    ExecFloat.Binary.isNaN (x * y) = true := by
  unfold ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hMul]
  exact Formats.BinaryInterchange.Model.isNaN_mul_of_isNaN (Or.inl h) _

/-- The tail's ends. -/
theorem erfTail_ends : ErfEnds64 erfTail := by
  refine ⟨fun x hx => ?_, by decide +kernel, by decide +kernel, fun x hx h0 => ?_⟩
  · have h := sp64_nan_word hx
    have hw := sp64_absW x
    have h3 := ExecFloat.Binary.toNatBits x |>.mod_lt (show 0 < 2 ^ 63 by norm_num)
    unfold erfTail
    rw [ite_eq_right (by rw [BitVec.toNat_sub, hw, BitVec.toNat_ofNat]; unfold erLo; omega)]
    exact nan_mul64 hx _
  · have hz := sp64_zero hx h0
    have hw := toNatBits_lt64 x
    have h2 : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63 := by omega
    rw [← ExecFloat.Binary.ofNatBits_toNatBits x]
    rcases h2 with e | e <;> rw [e] <;> decide +kernel

/-- **A program that is the tail outside the rows** keeps `2^p` ulp when it does on them. -/
theorem erfSpec64_tail {f : Binary64 → Binary64} {p : ℕ}
    (off : ∀ x, ¬ (absW x - BitVec.ofNat 64 erLo).toNat < erN → f x = erfTail x)
    (hin : ∀ x, (absW x - BitVec.ofNat 64 erLo).toNat < erN → Fin64 x ∧ Fin64 (f x) ∧
      |val (f x) - erf (val x)| ≤ 2 ^ (p : ℤ) * ulp (erf (val x))) : ErfSpec64 f p := by
  obtain ⟨g2, g3, g4, g5⟩ := erfTail_ends
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · by_cases hr : (absW x - BitVec.ofNat 64 erLo).toNat < erN
    · exact (hin x hr).2
    · rw [off x hr]
      obtain ⟨h1, h2⟩ := erfTail_fin hx hr
      refine ⟨h1, h2.trans (le_mul_of_one_le_left ((abs_nonneg _).trans h2) ?_)⟩
      rw [zpow_natCast]; exact one_le_pow₀ (by norm_num)
  · rw [off x fun hr => nan_not_fin hx (hin x hr).1]; exact g2 x hx
  · rw [off _ (by decide +kernel)]; exact g3
  · rw [off _ (by decide +kernel)]; exact g4
  · rw [off x fun hr => ?_]
    · exact g5 x hx h0
    · rw [BitVec.toNat_sub, sp64_absW, sp64_zero hx h0] at hr
      revert hr; decide

/-- From a relative error to ulps. -/
theorem to_ulp64 {ρ : ℝ} {p : ℕ} (h : ρ * 2 ^ 53 ≤ 2 ^ p) (h0 : 0 ≤ ρ) {E d : ℝ} (hd : d ≤ ρ * |E|) :
    d ≤ 2 ^ (p : ℤ) * ulp E := by
  have u1 := ulp_ge E
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u1
  have hu : 0 ≤ ulp E := le_trans (by positivity) u1
  have e1 : |E| ≤ 2 ^ 53 * ulp E := by linarith only [u1]
  have e2 := mul_le_mul_of_nonneg_left e1 h0
  have e3 := mul_le_mul_of_nonneg_right h hu
  rw [zpow_natCast]
  linarith only [hd, e2, e3]

/-- The sign put on a value of `erf |x|`. -/
theorem sgn_erf {x y : Binary64} (hx : Fin64 x) (fy : Fin64 y) {E : ℝ}
    (h : |val y - erf (|val x|)| ≤ E * ulp (erf (|val x|))) :
    Fin64 (a64Sgn y x) ∧ |val (a64Sgn y x) - erf (val x)| ≤ E * ulp (erf (val x)) := by
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  rw [sp64_sgn]
  split_ifs with hs
  · rw [abs_of_nonneg (s1 hs)] at h
    exact ⟨fy, h⟩
  · rw [abs_of_nonpos (s2 (by omega)), erf_neg, ulp_neg] at h
    refine ⟨neg_fin fy, ?_⟩
    rw [val_neg fy, show -val y - erf (val x) = -(val y - -erf (val x)) by ring, abs_neg]
    exact h

end Mathri.Erf
