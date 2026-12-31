/-
A faithful binary64 cube root for directed modes. The integer Newton step in the correctly
rounded program already gives a point b within one half-ulp grid step of the exact root
(`pt_spec`). Clearing the low bit changes b by at most one more step. No side test is needed.
-/
module

public import Mathri.Cbrt.F64.CR.Spec
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Normal
import Mathri.F64.Sign
import Mathri.F64.Special
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Cbrt.F64
open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The grid point with its low bit cleared. The tail ignores the side of the cube
root against b. Dead code elimination drops the exact cube and its test. -/
def pointKerIR : Exp [.u64, .u64, .u64, .f64] .f64 := cbKerWith%
  (.note (.rem "Rounding b down to even is faithful.") <|
    .ofBits64 (.iadd (.iadd (.shl (.isub (v# 0) (.word 1#64)) 52) (.shr (v# 2) 1)) (v# 20)))

/-- The program, on `x` in context `[w, x]` (`w` its word). -/
def pointIR : Exp [.f64] .f64 :=
  -- w: [w, x]
  .let_ "w" (.note (.rem "cbrt(x), faithful, without FMA.") (.bits64 (v# 0)))
  -- a: [a, w, x]
  (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fefffffffffffff#64))
    -- sg: [sg, a, w, x]
    (.let_ "sg" (.and (v# 1) (.word 0x8000000000000000#64)) pointKerIR)
    (.note (.rem "\nZero, infinities and NaN: x + x.") (.add64 (v# 2) (v# 2)))))

/-- The program. -/
def pointFn (name : String) : Fn1D := ⟨name, pointIR⟩

open Mathri.Real (cbrt)

/-- Use the leading word of `cbOut`. -/
noncomputable def pointOut (sg b _side Eb : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits ((((Eb - 1#64) <<< 52) + (b >>> 1)) + sg).toNat

/-- The model of `pointFn`. -/
noncomputable def point (m : Mode) (x : Binary64) : Binary64 :=
  let w := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let a := w &&& 0x7fffffffffffffff#64
  if (a - 1#64).toNat < (0x7fefffffffffffff#64).toNat then
    cbPt m a (ExecFloat.Binary.ofNatBits a.toNat) (pointOut (w &&& 0x8000000000000000#64))
  else add64M m x x

theorem pointFn_runM (name : String) (m : Mode) (x : Binary64) :
    (pointFn name).runM m x = point m x := by
  unfold pointFn Fn1D.runM pointIR pointKerIR point pointOut cbPt cbR0 cbQd cbWk cbN cubeHi cbG
    asrvIR asrv asrIR asr cbPolyIR cbPolyM cbSig cbR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

private theorem pointOut_spec (sg : Bool) {b Eb : ℕ} (s : BitVec 64) (hb1 : 2 ^ 53 ≤ b) (hb2 : b ≤ 2 ^ 54)
    (hE1 : 511 ≤ Eb) (hE2 : Eb ≤ 1560) :
    let y := pointOut (sgw sg) (BitVec.ofNat 64 b) s (BitVec.ofNat 64 Eb)
    Fin64 y ∧ val y = sgr sg * (2 * ((b / 2 : ℕ) : ℝ) * 2 ^ ((Eb : ℤ) - 1076)) := by
  have hw : ((((BitVec.ofNat 64 Eb - 1#64) <<< 52) + (BitVec.ofNat 64 b >>> 1)) + sgw sg).toNat =
      (if sg then 2 ^ 63 else 0) + (Eb - 1) * 2 ^ 52 + b / 2 := by
    have hsg : (sgw sg).toNat = if sg then 2 ^ 63 else 0 := by cases sg <;> rfl
    rw [BitVec.toNat_add, hsg, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub,
      BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    rw [BitVec.toNat_ofNat]
    split <;> omega
  obtain ⟨fy, vy⟩ := val_ofNatBits_grid sg (Eb - 1) (b / 2) (by omega) (by omega) (Or.inr (by omega))
  simp only [pointOut, hw]
  refine ⟨fy, ?_⟩
  rw [vy, show ((Eb - 1 : ℕ) : ℤ) - 1074 = (Eb : ℤ) - 1076 + 1 by omega,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  unfold sgr
  ring

private theorem point_err (sg : Bool) (Eb : ℕ) {b : ℕ} {F : ℝ} (hf : 2 ^ 53 ≤ F)
    (hb : (b : ℝ) - 1 < F ∧ F < b + 1) :
    |sgr sg * (2 * ((b / 2 : ℕ) : ℝ) * 2 ^ ((Eb : ℤ) - 1076)) -
      sgr sg * (F * 2 ^ ((Eb : ℤ) - 1076))| ≤ ulp (sgr sg * (F * 2 ^ ((Eb : ℤ) - 1076))) := by
  have hsg : |sgr sg| = 1 := by cases sg <;> norm_num [sgr]
  have hm : 0 < (2 : ℝ) ^ ((Eb : ℤ) - 1076) := by positivity
  have hmin : (2 : ℝ) ^ ((Eb : ℤ) - 1023) ≤ |sgr sg * (F * 2 ^ ((Eb : ℤ) - 1076))| := by
    rw [abs_mul, hsg, one_mul, abs_of_nonneg (mul_nonneg (by linarith only [hf]) hm.le),
      show (Eb : ℤ) - 1023 = 53 + ((Eb : ℤ) - 1076) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_right (by norm_num at hf ⊢; exact hf) hm.le
  have he : |2 * ((b / 2 : ℕ) : ℝ) - F| ≤ 2 := by
    have h₁ : 2 * ((b / 2 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 * (b / 2) ≤ b)
    have h₂ : (b : ℝ) ≤ 2 * ((b / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : b ≤ 2 * (b / 2) + 1)
    exact abs_le.2 ⟨by linarith only [hb.2, h₂], by linarith only [hb.1, h₁]⟩
  apply le_trans _ (ulp_ge_pow hmin)
  rw [← mul_sub, ← sub_mul, abs_mul, hsg, one_mul, abs_mul, abs_of_pos hm,
    show (Eb : ℤ) - 1023 - 52 = 1 + ((Eb : ℤ) - 1076) by omega,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  exact mul_le_mul_of_nonneg_right he hm.le

private theorem pointKer_spec (m : Mode) {ax : Binary64} (hx : Fin64 ax) (hpos : 0 < val ax) (sg : Bool) :
    let y := cbPt m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ax)) ax (pointOut (sgw sg))
    Fin64 y ∧ |val y - sgr sg * cbrt (val ax)| ≤ ulp (sgr sg * cbrt (val ax)) := by
  obtain ⟨b, Eb, s, F, hk, hb1, hb2, hE1, hE2, _, _, hval, hF1, _, hc, _⟩ :=
    pt_spec m hx hpos (pointOut (sgw sg))
  obtain ⟨fy, vy⟩ := pointOut_spec sg s hb1 hb2 hE1 hE2
  simp only [hk, hval, vy]
  refine ⟨fy, point_err sg Eb hF1 ?_⟩
  rcases hc with ⟨_, h⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> constructor <;> linarith

private theorem point_fin (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) :
    Fin64 (point m x) ∧ |val (point m x) - cbrt (val x)| ≤ ulp (cbrt (val x)) := by
  have hw := toNatBits_lt64 x
  have hf := sp64_fin_lt hx
  have hnz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun h => h0 ((val_word_sign x hx).2.2.2 h)
  have hab := toNatBits_abs64 x
  have hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) - 1#64).toNat <
      (0x7fefffffffffffff#64).toNat := by
    rw [hab]
    have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 63 by norm_num)
    exact (test_iff _ this).2 ⟨by omega, by omega⟩
  have hax : (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x))).toNat : Binary64) =
      ExecFloat.Binary.abs x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _), ExecFloat.Binary.ofNatBits_toNatBits]
  unfold point
  simp only
  rw [a_word x, sg_word x, ite_eq_left hc, hax, cbrt_sign hx h0, ← val_abs hx]
  have hpos : 0 < val (ExecFloat.Binary.abs x) := by rw [val_abs hx]; exact abs_pos.2 h0
  exact pointKer_spec m (abs_fin hx) hpos _

private theorem point_ends (m : Mode) : CbrtEnds64 (point m) := by
  have hsame (x : Binary64) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 ∨
      0x7ff0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) : point m x = cbF m x := by
    have hn : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) - 1#64).toNat <
        (0x7fefffffffffffff#64).toNat := by
      have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 63 by norm_num)
      rw [test_iff _ this]; omega
    simp only [point, cbF, a_word, toNatBits_abs64, hn, ↓reduceIte]
  refine ⟨(hsame _ (by decide)).trans (cbF_inf m).1, (hsame _ (by decide)).trans (cbF_inf m).2,
    fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hn := sp64_nan_word hx
    rw [hsame x (by omega)]
    exact cbF_nan m hx
  · have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      by_contra hc
      exact (val_word_sign x hx).2.2.1 hc h0
    exact (hsame x (Or.inl hz)).trans (cbF_zero m hx h0)

/-- The leading word alone is faithful in every rounding mode, including on subnormal inputs. -/
theorem pointFn_spec (name : String) (m : Mode) : CbrtSpec64 ((pointFn name).runM m) 0 := by
  rw [funext (pointFn_runM name m)]
  have h := point_ends m
  refine ⟨fun x hx => ?_, h⟩
  rw [zpow_zero, one_mul]
  by_cases h0 : val x = 0
  · rw [h.2.2.2 x hx h0, h0, Mathri.Real.cbrt_zero, sub_zero, abs_zero]
    exact ⟨hx, le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)⟩
  exact point_fin m hx h0

end Mathri.Cbrt.F64
