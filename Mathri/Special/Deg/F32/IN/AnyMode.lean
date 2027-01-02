/-
`mathri_{sin,cos,tan}df_in` outside round-to-nearest without FMA (`Mathri.TryIn`): ends in the caller's
rounding mode, cut from the binary64 value of `mathri_{sin,cos,tan}df_p0_any` before its rounding
(`Mathri.F32.truncIR`), or NaN. With `a = |x|`:

    lo ≤ a < ∞   the ends around the value in binary64; near a binary32, the rational value at `x`
                 (`exactIR`, `Mathri.Special.Deg.F32.IN.AnyModeExact`) or NaN; lo = 2^-113 for `sind` and
                 `tand`, 2^-7 for `cosd`
    a < 2^-7     `cosd`: [1⁻, 1] ([1, 1] at ±0)
    a < 2^-113   `sind`, `tand`: `tinyIR`
    otherwise    [NaN, NaN]

The value is within `2^-42`. Only `tinyIR` rests on an axiom, that of the round-to-nearest program.
-/
module

public import Mathri.Special.Deg.Promise
public import Mathri.Special.Deg.F32.IN.AnyModeExact
public import Mathri.Special.Deg.F32.P0.Any
public import Mathri.Special.F32.CutExc
public import Mathri.Cos.F32.IN.Fn
public import Mathri.Promise.TryIn
import Mathri.Cos.F32.IN.Spec
import Mathri.IR.RenameMode
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.EndsZ
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.EndsX

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Deg.F32.IN.AnyMode

open Mathri.IR Mathri.Pi Mathri.Sin Mathri.Tan Mathri.Cos Mathri.TMD Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Deg Mathri.Special.Deg.F32.Inst Mathri.Sin.F32.CR.Gen
open Mathri.Special.Deg.F32.P0.Any (redWith rM kfpM tM valIR_evalM rIR_evalM wIR_evalM)
open Mathri.F32 (NaNOr nanEnds nanEndsIR cutF truncOK truncF truncIR)

/-! ## The value -/

/-- `tand` divides the two kernels here, by `1` where the cosine is zero: a pole then gives `±1`, which
fails the test like a zero, and raises no flag. -/
def valIR : PiFn → Exp [.u32, .f64, .f64, .f64, .f64, .f64, .f32, .u32, .u32, .f32] .f64
  | .tan =>
    .let_ "s" (pfValIRG KerImpl.plain W .sin)
    (.let_ "c" (.let_ "t" (v# 2) (.let_ "i" (v# 2) (pfValIRG KerImpl.plain W .cos)))
    (.note (.rem "tan = sine / cosine; at a pole the divisor is 1.") <|
      .div64 (v# 1) (.ite (.eq (.bits64 (v# 0)) (.word 0#64)) (.f64 0x3ff0000000000000) (v# 0))))
  | .sin => pfValIRG KerImpl.plain W .sin
  | .cos => pfValIRG KerImpl.plain W .cos

/-- Its model. -/
noncomputable def valF (m : Mode) (fn : PiFn) (t : Binary64) (i : BitVec 32) : Binary64 :=
  match fn with
  | .tan =>
    pfDiv64M m (pfValGM m (KerImpl.plain.F m) W .sin t i)
      (if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (pfValGM m (KerImpl.plain.F m) W .cos t i)) = 0#64
        then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
        else pfValGM m (KerImpl.plain.F m) W .cos t i)
  | .sin => pfValGM m (KerImpl.plain.F m) W .sin t i
  | .cos => pfValGM m (KerImpl.plain.F m) W .cos t i

/-- The value at the binary32 `b ≥ 0`. -/
noncomputable def mainF (m : Mode) (fn : PiFn) (b : Binary32) : Binary64 :=
  valF m fn (tM m (rM m b)) (pfIdx (kfpM m (rM m b)))

private theorem red_evalM (m : Mode) (fn : PiFn) (aw ux : BitVec 32) (x : Binary32) :
    (redWith (valIR fn)).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons aw (.cons ux (.cons x .nil))) =
      mainF m fn (ExecFloat.Binary.ofNatBits aw.toNat) := by
  cases fn <;>
  · simp only [Mathri.Special.Deg.F32.P0.Any.redWith, valIR, Exp.evalM, Env.get, rIR_evalM,
      valIR_evalM, decide_eq_true_eq]
    rfl

/-! ## The kernel -/

/-- The value at the wrapped `|x|`, `[u, ux, x]`. -/
def absIR (fn : PiFn) : Exp [.u32, .f32] .f64 :=
  .let_ "aw" (.let_ "" (.and (.bits (v# 1)) (.word 0x7fffffff#32)) dgWIR) (redWith (valIR fn))

/-- `v` with the sign of `x`, in the context `[v, ux, x]`. -/
def flipIR : Exp [.f64, .u32, .f32] .f64 :=
  .ofBits64 (.xor (.bits64 (v# 0)) (.shl (.zext (.shr (.bits (v# 2)) 31)) 63))

noncomputable def flipF (u : BitVec 32) (v : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) ^^^ ((u >>> 31).setWidth 64 <<< 63)).toNat

/-- `v` with the sign of `x` (the word `u`) for the odd functions. -/
noncomputable def signF (fn : PiFn) (u : BitVec 32) (v : Binary64) : Binary64 :=
  match fn with
  | .cos => v
  | .sin => flipF u v
  | .tan => flipF u v

/-- The kernel, `[ux, x]`. It reads `x` alone, for the lanes of a vector outside the range. -/
def ker : PiFn → Exp [.u32, .f32] .f64
  | .cos => absIR .cos
  | .sin => .note (.rem "sin is odd.") <| .let_ "v" (absIR .sin) flipIR
  | .tan => .note (.rem "tan is odd.") <| .let_ "v" (absIR .tan) flipIR

/-- Its model. -/
noncomputable def kerF (m : Mode) (fn : PiFn) (x : Binary32) : Binary64 :=
  signF fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (mainF m fn (dgB x))

private theorem abs_evalM (m : Mode) (fn : PiFn) (ux : BitVec 32) (x : Binary32) :
    (absIR fn).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      mainF m fn (dgB x) := by
  unfold absIR
  simp only [Exp.evalM, Env.get, wIR_evalM, red_evalM]
  rfl

theorem ker_evalM (m : Mode) (fn : PiFn) (ux : BitVec 32) (x : Binary32) :
    (ker fn).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      kerF m fn x := by
  cases fn <;> simp only [ker, kerF, signF, flipIR, Exp.evalM, Env.get, abs_evalM] <;> rfl

/-! ## The error -/

/-- The sine off its zeros, from `2^-113` on. -/
private theorem sin_lower {X : ℝ} (hg : F32.OnGrid X) (h113 : 1 / 2 ^ 113 ≤ X)
    (hns : ∀ n : ℤ, X ≠ 180 * n) : 1 / 2 ^ 120 ≤ |Real.sin (Real.pi * (X / 180))| := by
  have h0 : 0 ≤ X := le_trans (by positivity) h113
  by_cases h90 : ∃ n : ℤ, X = 90 * n
  · obtain ⟨n, hn⟩ := h90
    obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Int.even_or_odd n
    · exact absurd (show X = 180 * k by rw [hn, hk]; push_cast; ring) (hns k)
    · have e : Real.pi * (X / 180) = Real.pi / 2 + k * Real.pi := by rw [hn, hk]; push_cast; ring
      rw [e, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one, abs_zpow, abs_neg, abs_one,
        one_zpow]
      norm_num
  · rcases le_or_gt X 1 with h1 | h1
    · have hp := Real.pi_pos
      have hx : 0 ≤ Real.pi * (X / 180) := mul_nonneg hp.le (by linarith only [h0])
      have hle : Real.pi * (X / 180) ≤ Real.pi / 2 := by
        have := mul_le_mul_of_nonneg_left h1 hp.le
        linarith only [this, hp]
      have h := Real.mul_le_sin hx hle
      have e : 2 / Real.pi * (Real.pi * (X / 180)) = X / 90 := by field_simp; ring
      rw [e] at h
      refine le_trans ?_ (le_abs_self _)
      linarith only [h, h113]
    · obtain ⟨z, hz⟩ := F32.exists_int_of_le hg 0 (by rw [zpow_zero, abs_of_nonneg h0]; exact h1.le)
      have h := sincos_deg_grid (X := X) (z := z) (k := 23)
        (by rw [hz]; norm_num; ring) (fun n hn => h90 ⟨n, hn⟩)
      refine le_trans (by norm_num) (h.trans ?_)
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private theorem cos_lower {X : ℝ} (hg : F32.OnGrid X) (h0 : 0 ≤ X) (hns : ∀ n : ℤ, X ≠ 180 * n + 90) :
    1 / 2 ^ 25 ≤ |Real.cos (Real.pi * (X / 180))| := by
  by_cases h90 : ∃ n : ℤ, X = 90 * n
  · obtain ⟨n, hn⟩ := h90
    obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Int.even_or_odd n
    · have e : Real.pi * (X / 180) = k * Real.pi := by rw [hn, hk]; push_cast; ring
      rw [e, Real.abs_cos_int_mul_pi]; norm_num
    · exact absurd (show X = 180 * k + 90 by rw [hn, hk]; push_cast; ring) (hns k)
  · exact cos_deg_lower hg h0 (fun n h => h90 ⟨n, h⟩)

/-- The function off its zeros and poles: its size, and the sizes of the sine and the cosine. -/
theorem f_bounds (fn : PiFn) {X : ℝ} (hg : F32.OnGrid X) (h0 : 0 ≤ X) (h113 : fn ≠ .cos → 1 / 2 ^ 113 ≤ X)
    (hns : ¬ difSpecial fn X) :
    ((2 : ℝ) ^ (-120 : ℤ) ≤ |pifR fn (X / 180)| ∧ |pifR fn (X / 180)| ≤ 2 ^ (127 : ℤ)) ∧
      (fn ≠ .cos → 1 / 2 ^ 120 ≤ |Real.sin (Real.pi * (X / 180))|) ∧
      (fn ≠ .sin → 1 / 2 ^ 25 ≤ |Real.cos (Real.pi * (X / 180))|) ∧
      (fn = .tan → 1 / 2 ^ 120 ≤ |Real.tan (Real.pi * (X / 180))|) := by
  have hsin : fn ≠ .cos → 1 / 2 ^ 120 ≤ |Real.sin (Real.pi * (X / 180))| := by
    intro hc
    refine sin_lower hg (h113 hc) (fun n hn => hns ?_)
    cases fn with
    | sin => exact ⟨n, hn⟩
    | cos => exact absurd rfl hc
    | tan => exact ⟨2 * n, by rw [hn]; push_cast; ring⟩
  have hcos : fn ≠ .sin → 1 / 2 ^ 25 ≤ |Real.cos (Real.pi * (X / 180))| := by
    intro hs
    refine cos_lower hg h0 (fun n hn => hns ?_)
    cases fn with
    | sin => exact absurd rfl hs
    | cos => exact ⟨n, hn⟩
    | tan => exact ⟨2 * n + 1, by rw [hn]; push_cast; ring⟩
  have htan : fn = .tan → 1 / 2 ^ 120 ≤ |Real.tan (Real.pi * (X / 180))| := by
    intro h
    have h1 := hsin (by rw [h]; decide)
    have h2 := hcos (by rw [h]; decide)
    rw [Real.tan_eq_sin_div_cos, abs_div, le_div_iff₀ (lt_of_lt_of_le (by positivity) h2)]
    have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (Real.pi * (X / 180)))
      (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 120)
    linarith only [this, h1]
  have two : (2 : ℝ) ^ (-120 : ℤ) = 1 / 2 ^ 120 := by norm_num
  have h25 : (1 : ℝ) / 2 ^ 120 ≤ 1 / 2 ^ 25 := by norm_num
  refine ⟨⟨?_, ?_⟩, hsin, hcos, htan⟩
  · rw [two]
    cases fn with
    | sin => exact hsin (by decide)
    | cos => exact h25.trans (hcos (by decide))
    | tan => exact htan rfl
  · refine le_trans ?_ (by norm_num : (2 : ℝ) ^ 25 ≤ 2 ^ (127 : ℤ))
    cases fn with
    | sin => exact (Real.abs_sin_le_one _).trans (by norm_num)
    | cos => exact (Real.abs_cos_le_one _).trans (by norm_num)
    | tan =>
      have hC := hcos (by decide)
      change |Real.tan (Real.pi * (X / 180))| ≤ _
      rw [Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hC)]
      linarith only [Real.abs_sin_le_one (Real.pi * (X / 180)), hC]

/-- Off the zeros and poles: `pfValGM` is within `2^-42` of the function. -/
private theorem val_pos (m : Mode) (fn : PiFn) {b : Binary32} (hb : F32.Fin32 b)
    (hw : ExecFloat.Binary.toNatBits b < 2 ^ 31) (h0 : 0 ≤ F32.val b) (h39 : F32.val b < 2 ^ 39)
    (h113 : fn ≠ .cos → 1 / 2 ^ 113 ≤ F32.val b) (hns : ¬ difSpecial fn (F32.val b)) :
    (2 : ℝ) ^ (-120 : ℤ) ≤ |pifR fn (F32.val b / 180)| ∧
      |pifR fn (F32.val b / 180)| ≤ 2 ^ (127 : ℤ) ∧
      Fin64 (pfValGM m (KerImpl.plain.F m) W fn (tM m (rM m b)) (pfIdx (kfpM m (rM m b)))) ∧
      |val (pfValGM m (KerImpl.plain.F m) W fn (tM m (rM m b)) (pfIdx (kfpM m (rM m b)))) -
        pifR fn (F32.val b / 180)| ≤ 1 / 2 ^ 42 * |pifR fn (F32.val b / 180)| := by
  obtain ⟨K, hidx, hft, htv, hT, -⟩ := Mathri.Special.Deg.F32.P0.Any.red_spec m hb hw h0 h39
  obtain ⟨⟨y1, y2⟩, hsin, hcos, htan⟩ := f_bounds fn (F32.onGrid_val hb) h0 h113 hns
  set X := F32.val b
  obtain ⟨vf, ve⟩ := Mathri.Special.Deg.F32.P0.Any.val_spec m fn (τ := 1 / 2 ^ 45) (L := 1 / 2 ^ 120)
    (by norm_num) (by norm_num) (by norm_num) hidx hft htv hT
    (by
      by_cases hc : fn = .cos
      · exact .inr hc
      · exact .inl (hsin hc)) hcos htan
  exact ⟨y1, y2, vf, ve.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩

/-! ## The zeros and poles -/

/-- The table indices modulo 256 of the zeros and poles. -/
def zeros : List (PiFn × ℕ) :=
  [(.sin, 0), (.sin, 128), (.cos, 64), (.cos, 192), (.tan, 0), (.tan, 64), (.tan, 128), (.tan, 192)]

/-- The test fails on the values at `t = ±0` there, in one mode. -/
noncomputable def zeroOK (m : Mode) : Bool := [0, 2 ^ 63].all fun z => zeros.all fun e =>
  truncOK 0x1000#32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
    (valF m e.1 (ExecFloat.Binary.ofNatBits z) (BitVec.ofNat 32 e.2)))) == false

/-! By evaluation, a theorem for each mode: Lean checks them in parallel. -/

private theorem zero_n : zeroOK .nearest = true := by decide +kernel
private theorem zero_a : zeroOK .nearestAway = true := by decide +kernel
private theorem zero_z : zeroOK .towardZero = true := by decide +kernel
private theorem zero_u : zeroOK .up = true := by decide +kernel
private theorem zero_d : zeroOK .down = true := by decide +kernel
private theorem zero_w : zeroOK .away = true := by decide +kernel

private theorem zero_mode (m : Mode) : zeroOK m = true := by
  cases m
  exacts [zero_n, zero_a, zero_z, zero_u, zero_d, zero_w]

/-- The value depends on the index modulo 256. -/
private theorem val_mod (m : Mode) (fn : PiFn) (t : Binary64) (i : BitVec 32) :
    valF m fn t i = valF m fn t (BitVec.ofNat 32 (i.toNat % 256)) := by
  have h := ok_p0 .sin
  have h1 : (BitVec.ofNat 32 (i.toNat % 256)).toNat = i.toNat % 256 := by
    rw [BitVec.toNat_ofNat]; have := i.isLt; omega
  have h2 : (BitVec.ofNat 32 (i.toNat % 256) + 64#32).toNat % 256 = (i + 64#32).toNat % 256 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, h1]; have := i.isLt
    simp only [show (64#32).toNat = 64 from rfl]; omega
  cases fn <;> simp only [valF, pfValGM, kerAt, h.sn, h.cs, h1, h2, Nat.mod_mod]

/-- **At a zero or pole** the test fails. -/
private theorem val_zero (m : Mode) (fn : PiFn) {b : Binary32} (hb : F32.Fin32 b)
    (hw : ExecFloat.Binary.toNatBits b < 2 ^ 31) (h0 : 0 ≤ F32.val b) (h39 : F32.val b < 2 ^ 39)
    (hs : difSpecial fn (F32.val b)) :
    truncOK 0x1000#32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mainF m fn b))) = false := by
  obtain ⟨k, hk, hmem⟩ : ∃ k : ℤ, F32.val b = 45 * k ∧ (fn, (32 * k % 256).toNat) ∈ zeros := by
    cases fn with
    | sin =>
      obtain ⟨n, hn⟩ := hs
      refine ⟨4 * n, by rw [hn]; push_cast; ring, ?_⟩
      have : (32 * (4 * n) % 256).toNat = 0 ∨ (32 * (4 * n) % 256).toNat = 128 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    | cos =>
      obtain ⟨n, hn⟩ := hs
      refine ⟨4 * n + 2, by rw [hn]; push_cast; ring, ?_⟩
      have : (32 * (4 * n + 2) % 256).toNat = 64 ∨ (32 * (4 * n + 2) % 256).toNat = 192 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    | tan =>
      obtain ⟨n, hn⟩ := hs
      refine ⟨2 * n, by rw [hn]; push_cast; ring, ?_⟩
      have : (32 * (2 * n) % 256).toNat = 0 ∨ (32 * (2 * n) % 256).toNat = 64 ∨
          (32 * (2 * n) % 256).toNat = 128 ∨ (32 * (2 * n) % 256).toNat = 192 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
  obtain ⟨K, hidx, hft, -, hT, ht0⟩ := Mathri.Special.Deg.F32.P0.Any.red_spec m hb hw h0 h39
  have e : 128 * (F32.val b / 180) = ((32 * k : ℤ) : ℝ) := by rw [hk]; push_cast; ring
  have hK : K = 32 * k := by
    rw [e, show ((32 * k : ℤ) : ℝ) - K = ((32 * k - K : ℤ) : ℝ) by push_cast; ring] at hT
    have h1 : ((|32 * k - K| : ℤ) : ℝ) < 1 := by
      rw [Int.cast_abs]; exact lt_of_le_of_lt hT (by norm_num)
    have h2 : |32 * k - K| < 1 := by exact_mod_cast h1
    have := abs_lt.1 h2
    omega
  subst hK
  have hv0 := ht0 e
  have hz : ExecFloat.Binary.toNatBits (tM m (rM m b)) ∈ [0, 2 ^ 63] := by
    have h1 : ExecFloat.Binary.toNatBits (tM m (rM m b)) % 2 ^ 63 = 0 := by
      by_contra c
      exact (val_word_sign _ hft).2.2.1 c hv0
    have := toNatBits_lt64 (tM m (rM m b))
    rw [List.mem_cons, List.mem_singleton]
    omega
  have h := List.all_eq_true.1 (List.all_eq_true.1 (zero_mode m) _ hz) _ hmem
  unfold mainF
  rw [val_mod, hidx]
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at h
  exact eq_of_beq h

/-! ## The sign -/

private theorem truncOK_flip (T : BitVec 32) (u : BitVec 32) (v : Binary64) :
    truncOK T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (flipF u v))) =
      truncOK T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)) := by
  have e : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (flipF u v)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) ^^^ ((u >>> 31).setWidth 64 <<< 63) := by
    unfold flipF
    rw [Mathri.F64.toNatBits_ofNatBits64 _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have z : ((u >>> 31).setWidth 64 <<< 63 : BitVec 64).setWidth 32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  unfold truncOK
  rw [e, BitVec.setWidth_xor, z, BitVec.xor_zero]

theorem truncOK_sign (T : BitVec 32) (fn : PiFn) (u : BitVec 32) (v : Binary64) :
    truncOK T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (signF fn u v))) =
      truncOK T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)) := by
  cases fn with
  | cos => rfl
  | sin => exact truncOK_flip T u v
  | tan => exact truncOK_flip T u v

/-- `flipF` negates for a negative `x`. -/
private theorem flip_val {x : Binary32} (v : Binary64) (hv : Fin64 v) :
    Fin64 (flipF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) v) ∧
      val (flipF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) v) =
        if ExecFloat.Binary.toNatBits x < 2 ^ 31 then val v else -val v := by
  have hw := Mathri.F32.bits32_lt x
  have hu : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) >>> 31).toNat =
      ExecFloat.Binary.toNatBits x / 2 ^ 31 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.shiftRight_eq_div_pow]
  have eb : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)).toNat = ExecFloat.Binary.toNatBits v := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 v)]
  unfold flipF
  split_ifs with h
  · have e0 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) >>> 31 = 0#32 :=
      BitVec.eq_of_toNat_eq (by rw [hu, Nat.div_eq_of_lt h]; rfl)
    rw [e0, show ((0#32).setWidth 64 <<< 63 : BitVec 64) = 0#64 from rfl, BitVec.xor_zero, eb,
      ExecFloat.Binary.ofNatBits_toNatBits]
    exact ⟨hv, rfl⟩
  · have e1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) >>> 31 = 1#32 :=
      BitVec.eq_of_toNat_eq (by rw [hu, show (1#32).toNat = 1 from rfl]; omega)
    rw [e1, show ((1#32).setWidth 64 <<< 63 : BitVec 64) = 0x8000000000000000#64 from rfl]
    have := val_xor_sign (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v))
      (by rw [eb, ExecFloat.Binary.ofNatBits_toNatBits]; exact hv)
    rw [eb, ExecFloat.Binary.ofNatBits_toNatBits] at this
    exact this

/-- From the value at `|x|`, with the sign of `x` for the odd functions, to the function at `x`. -/
theorem sign_spec (fn : PiFn) {x : Binary32} (hx : F32.Fin32 x) (h0 : fn ≠ .cos → F32.val x ≠ 0)
    {v : Binary64} (fv : Fin64 v) {ε : ℝ} (hs : ¬ difSpecial fn (F32.val x))
    (y1 : (2 : ℝ) ^ (-120 : ℤ) ≤ |pifR fn (|F32.val x| / 180)|)
    (y2 : |pifR fn (|F32.val x| / 180)| ≤ 2 ^ (127 : ℤ))
    (ev : |val v - pifR fn (|F32.val x| / 180)| ≤ ε * |pifR fn (|F32.val x| / 180)|) :
    degDom fn (F32.val x) ∧ (2 : ℝ) ^ (-120 : ℤ) ≤ |degR fn (F32.val x)| ∧
      |degR fn (F32.val x)| ≤ 2 ^ (127 : ℤ) ∧
      Fin64 (signF fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) v) ∧
      |val (signF fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) v) - degR fn (F32.val x)| ≤
        ε * |degR fn (F32.val x)| := by
  have hR : degR fn (F32.val x) = pifR fn (F32.val x / 180) := by cases fn <;> rfl
  rw [hR, degDom_iff]
  refine ⟨hs, ?_⟩
  rw [pifR_sign]
  cases fn with
  | cos =>
    simp only [ne_eq, not_true_eq_false, false_and, ite_false]
    exact ⟨y1, y2, fv, ev⟩
  | sin | tan =>
    dsimp only [signF]
    obtain ⟨ff, fe⟩ := flip_val (x := x) _ fv
    have h0 := h0 (by decide)
    have hsign : (ExecFloat.Binary.toNatBits x < 2 ^ 31) ↔ ¬ F32.val x < 0 := by
      obtain ⟨s1, s2, -⟩ := F32.val_word_sign x hx
      constructor
      · exact fun h => not_lt.2 (s1 h)
      · intro h
        by_contra c
        exact h (lt_of_le_of_ne (s2 (not_lt.1 c)) h0)
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    split_ifs with hn
    · rw [ite_eq_right (fun h => hsign.1 h hn)] at fe
      rw [abs_neg]
      refine ⟨y1, y2, ff, ?_⟩
      rw [fe, neg_sub_neg, abs_sub_comm]; exact ev
    · rw [ite_eq_left (hsign.2 hn)] at fe
      refine ⟨y1, y2, ff, ?_⟩
      rw [fe]; exact ev

/-- The kernel's branch: failing the test at the zeros and poles, within `2^-42` elsewhere. -/
theorem ker_spec (m : Mode) (fn : PiFn) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : fn ≠ .cos → 1 / 2 ^ 113 ≤ |F32.val x|) :
    (difSpecial fn (F32.val x) →
        truncOK 0x1000#32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (kerF m fn x))) = false) ∧
      (¬ difSpecial fn (F32.val x) → degDom fn (F32.val x) ∧
        (2 : ℝ) ^ (-120 : ℤ) ≤ |degR fn (F32.val x)| ∧
        |degR fn (F32.val x)| ≤ 2 ^ (127 : ℤ) ∧ Fin64 (kerF m fn x) ∧
        |val (kerF m fn x) - degR fn (F32.val x)| ≤ 1 / 2 ^ 42 * |degR fn (F32.val x)|) := by
  have hb := dgB_spec hx
  obtain ⟨q, hq⟩ := hb.per
  -- a zero or pole at `x` is one at the wrapped `|x|`
  have hspec : difSpecial fn (F32.val x) → difSpecial fn (F32.val (dgB x)) := by
    intro h
    have ha : difSpecial fn |F32.val x| := by
      rcases abs_cases (F32.val x) with ⟨e, -⟩ | ⟨e, -⟩
      · rw [e]; exact h
      · rw [e]; exact difSpecial_neg h
    have := difSpecial_period (-q) ha
    rwa [show |F32.val x| + 360 * ((-q : ℤ) : ℝ) = F32.val (dgB x) by rw [hq]; push_cast; ring]
      at this
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · unfold kerF
    rw [truncOK_sign]
    exact val_zero m fn hb.fin hb.word hb.nonneg hb.lt (hspec hs)
  have h113 : fn ≠ .cos → 1 / 2 ^ 113 ≤ F32.val (dgB x) := by
    intro hc
    rcases lt_or_ge |F32.val x| (2 ^ 39) with h | h
    · rw [hb.small h, F32.val_abs hx]; exact hlo hc
    · exact le_trans (by norm_num) (hb.big h)
  have hnsb := special_wrap hb hs
  obtain ⟨y1, y2, fv, ev⟩ := val_pos m fn hb.fin hb.word hb.nonneg hb.lt h113 hnsb
  have ew : mainF m fn (dgB x) = pfValGM m (KerImpl.plain.F m) W fn (tM m (rM m (dgB x)))
      (pfIdx (kfpM m (rM m (dgB x)))) := by
    cases fn with
    | sin => rfl
    | cos => rfl
    | tan =>
      have hns' : ¬ difSpecial .cos (F32.val (dgB x)) := fun ⟨n, hn⟩ =>
        hnsb ⟨2 * n + 1, by rw [hn]; push_cast; ring⟩
      obtain ⟨c1, -, cf, ce⟩ := val_pos m .cos hb.fin hb.word hb.nonneg hb.lt (fun h => absurd rfl h) hns'
      unfold mainF valF
      dsimp only
      rw [ite_eq_right]
      · rfl
      intro c
      have hc0 := congrArg BitVec.toNat c
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)] at hc0
      obtain ⟨-, e0⟩ := Mathri.F64.zero_of_magword (by rw [hc0]; rfl)
      rw [e0, zero_sub, abs_neg] at ce
      have hp : (0 : ℝ) < 2 ^ (-120 : ℤ) := zpow_pos (by norm_num) _
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 42 ≤ 1 / 2 by norm_num)
        (abs_nonneg (pifR .cos (F32.val (dgB x) / 180)))
      linarith only [ce, this, c1, hp]
  rw [← ew] at fv ev
  have hw : pifR fn (|F32.val x| / 180) = pifR fn (F32.val (dgB x) / 180) := pifR_wrap hb
  rw [← hw] at y1 y2 ev
  have := sign_spec fn hx (fun hc c => by
    have := hlo hc
    rw [c, abs_zero] at this
    norm_num at this) fv hs y1 y2 ev
  exact this

/-! ## The program -/

/-- The kernel's range. -/
def R (fn : PiFn) : Mathri.FastM.Range :=
  ⟨if fn = .cos then 0x3c000000 else 0x07000000, 0x7f800000, 0⟩

theorem R_ok (fn : PiFn) : (R fn).ok := by
  cases fn <;> simp [Mathri.FastM.Range.ok, R]

/-- `exactIR` as a function of the C, in the context `[b, y, ux, x]`. -/
def slowIR : PiFn → Exp [.u64, .f64, .u32, .f32] (.tup [.f32, .f32])
  | fn => .call (ps := [.f32, .u32, .f64, .u64]) (params := ["x", "ux", "y", "b"])
      (match fn with
       | .sin => "deg_exact_sin"
       | .cos => "deg_exact_cos"
       | .tan => "deg_exact_tan")
      .hot (exactIR fn) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))

theorem slow_evalM_any (m : Mode) (fn : PiFn) (x : Binary32) (y : Binary64) :
    (slowIR fn).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))
          (.cons y (.cons (F32.wordOf x) (.cons x .nil)))) =
      ((exactF m fn x y).1, (exactF m fn x y).2, ()) :=
  exactIR_evalM m fn x y

/-- One kernel on `R`, `slow` where the cut of its value does not decide, `els` outside `R`; the context
`[ux, x]`. -/
def xcutIR (R : Mathri.FastM.Range) (T : BitVec 32) (ker : Exp [.u32, .f32] .f64)
    (slow : Exp [.u64, .f64, .u32, .f32] (.tup [.f32, .f32])) (els : Exp [.u32, .f32] (.tup [.f32, .f32])) :
    Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 R.lo)))
      (.word (BitVec.ofNat 32 (R.hi - R.lo)))) true)
    (.let_ "y" (.let_ "xs"
        (.ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 R.lo)))
        (.word (BitVec.ofNat 32 (R.hi - R.lo)))) (v# 1) (.f32 R.lo)) (ker.rename Mathri.F32.maskRen))
      (truncIR T (v# 0) slow)) els

/-- Its model. -/
def xcutF (R : Mathri.FastM.Range) (T : BitVec 32) (K : Binary32 → Binary64)
    (slow : Binary32 → Binary64 → Binary32 × Binary32) (els : Binary32 → Binary32 × Binary32) (x : Binary32) :
    Binary32 × Binary32 :=
  if R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then truncF T (K x) (slow x (K x)) else els x

theorem xcutIR_evalM (m : Mode) (R : Mathri.FastM.Range) (T : BitVec 32) {ker : Exp [.u32, .f32] .f64}
    {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    {slow : Exp [.u64, .f64, .u32, .f32] (.tup [.f32, .f32])}
    {slowF : Binary32 → Binary64 → Binary32 × Binary32} (x : Binary32)
    (hslow : ∀ y : Binary64, slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))
          (.cons y (.cons (F32.wordOf x) (.cons x .nil)))) = ((slowF x y).1, (slowF x y).2, ()))
    {els : Exp [.u32, .f32] (.tup [.f32, .f32])} {elsF : Binary32 → Binary32 × Binary32}
    (hels : els.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (F32.wordOf x) (.cons x .nil)) = ((elsF x).1, (elsF x).2, ())) :
    (xcutIR R T ker slow els).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (F32.wordOf x) (.cons x .nil)) =
        ((xcutF R T K slowF elsF x).1, (xcutF R T K slowF elsF x).2, ()) := by
  have hr : ∀ (y : Binary32) (ux : BitVec 32), (ker.rename Mathri.F32.maskRen).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons ux (.cons x .nil))) = K y := fun y ux => by
    rw [Exp.rename_evalM m _ ker Mathri.F32.maskRen (.cons ux (.cons y .nil)) _ (by
      intro t v
      rcases v with _ | (_ | v)
      · rfl
      · rfl
      · exact nomatch v), hK]
  have ht : ∀ (u : Binary64) (ρ : Env [.f64, .u32, .f32]), ρ = .cons u (.cons (F32.wordOf x) (.cons x .nil)) →
      (truncIR T (v# 0) slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        ((truncF T u (slowF x u)).1, (truncF T u (slowF x u)).2, ()) := by
    intro u ρ h
    subst h
    simp only [truncIR, Exp.evalM, Env.get, hslow, F32.normalEndsIR_evalM]
    unfold truncF truncOK
    dsimp only
    split_ifs <;> rfl
  unfold xcutIR xcutF Mathri.FastM.Range.mag
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hr, hels]
  split_ifs
  · exact ht _ _ rfl
  · rfl

/-- **The branch of a kernel keeps the promise**, if `slow` and `els` do. -/
theorem xcutF_ok {fn : PiFn} {R : Mathri.FastM.Range} (hR : R.ok) {T : BitVec 32} (T0 : 0 < T.toNat)
    (hT : T.toNat < 2 ^ 27) {K : Binary32 → Binary64} {slow : Binary32 → Binary64 → Binary32 × Binary32}
    {els : Binary32 → Binary32 × Binary32} {ε : ℝ} (ε0 : 0 ≤ ε)
    (hε : ε * 2 ^ 53 * (1 + 1 / 2 ^ 10) ≤ T.toNat) (hε1 : ε ≤ 1 / 2 ^ 40)
    (hels : ∀ x, OkAt fn x (els x))
    (hK : ∀ x : Binary32, F32.Fin32 x → R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi → F32.wordAbs32 R.lo ≤ |F32.val x| →
      |F32.val x| < F32.wordAbs32 R.hi →
      (difSpecial fn (F32.val x) →
        truncOK T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (K x))) = false) ∧
      (¬ difSpecial fn (F32.val x) → degDom fn (F32.val x) ∧
        (2 : ℝ) ^ (-120 : ℤ) ≤ |degR fn (F32.val x)| ∧ |degR fn (F32.val x)| ≤ 2 ^ (127 : ℤ) ∧
        Fin64 (K x) ∧ |val (K x) - degR fn (F32.val x)| ≤ ε * |degR fn (F32.val x)|))
    (hslow : ∀ x : Binary32, F32.Fin32 x → ∀ y : Binary64,
      (¬ difSpecial fn (F32.val x) →
        Fin64 y ∧ |val y - degR fn (F32.val x)| ≤ 1 / 2 ^ 40 * |degR fn (F32.val x)|) →
      OkAt fn x (slow x y))
    (x : Binary32) : OkAt fn x (xcutF R T K slow els x) := by
  have hw := F32.bits32_lt x
  unfold xcutF
  split_ifs with h
  swap
  · exact hels x
  have hmag := h
  obtain ⟨r1, r2, r3⟩ := hR
  unfold Mathri.FastM.Range.mag at h
  rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw] at h
  simp only [BitVec.toNat_ofNat] at h
  have a : R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
  have b : ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi := by omega
  have hx : F32.Fin32 x := F32.fin_of_magword (b.trans_le r3)
  obtain ⟨-, c2, c3⟩ := F32.word_cmp32 hx r1
  have hk := hK x hx a b (by
    rcases a.eq_or_lt with h | h
    · exact (c2 h.symm).ge
    · exact (c3 h).le) ((F32.word_cmp32 hx (r1.trans r2.le)).1 b)
  by_cases hc : truncOK T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (K x))) = true
  · have key : NaNOr (degDom fn) (degR fn) x (cutF R T K (fun _ => nanEnds) x) := by
      refine Mathri.F32.cutF_specExc ⟨r1, r2, r3⟩ T0 hT ε0 hε (hε1.trans (by norm_num))
        (fun _ => F32.nanOr_nan _ _ _) (fun z hz a' b' c' d' => ?_) x
      by_cases hs : difSpecial fn (F32.val z)
      · exact .inl ((hK z hz a' b' c' d').1 hs)
      · exact .inr ((hK z hz a' b' c' d').2 hs)
    have e : truncF T (K x) (slow x (K x)) = cutF R T K (fun _ => nanEnds) x := by
      unfold cutF truncF
      rw [ite_eq_left hmag]
      dsimp only
      rw [ite_eq_left hc, ite_eq_left hc]
    rw [e]; exact okAt_of_nanOr key
  · have e : truncF T (K x) (slow x (K x)) = slow x (K x) := by
      unfold truncF
      dsimp only
      rw [ite_eq_right hc]
    rw [e]
    refine hslow x hx _ (fun hs => ?_)
    obtain ⟨-, -, -, fk, ek⟩ := hk.2 hs
    exact ⟨fk, ek.trans (mul_le_mul_of_nonneg_right hε1 (abs_nonneg _))⟩

/-- What the kernel's test leaves: the tiny ends of `cosd` and `tinyIR`, NaN for the rest, `[ux, x]`. -/
def els : PiFn → Exp [.u32, .f32] (.tup [.f32, .f32])
  | .cos =>
    .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x3c000000#32))
      (.note (.rem "cosd(x) is just below 1.") cosTinyIR) nanEndsIR)
  | .sin => tinyIR
  | .tan => tinyIR

/-- Its model. -/
noncomputable def elsF (m : Mode) (fn : PiFn) (x : Binary32) : Binary32 × Binary32 :=
  match fn with
  | .cos =>
    let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
    if (ux &&& 0x7fffffff#32).toNat < (0x3c000000#32).toNat then
      ((cosTinyF ux).1, (cosTinyF ux).2.1)
    else nanEnds
  | .sin => tinyF m x
  | .tan => tinyF m x

theorem els_evalM (m : Mode) (fn : PiFn) (x : Binary32) :
    (els fn).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      ((elsF m fn x).1, (elsF m fn x).2, ()) := by
  cases fn with
  | sin => exact tinyIR_evalM m x
  | tan => exact tinyIR_evalM m x
  | cos =>
    unfold els elsF cosTinyF
    simp only [cosTinyIR, Mathri.F32.endsWIR, Exp.evalM, Env.get, decide_eq_true_eq,
      Mathri.F32.nanEndsIR_evalM]
    split_ifs <;> rfl

theorem els_ok (m : Mode) (fn : PiFn) (x : Binary32) : OkAt fn x (elsF m fn x) := by
  cases fn with
  | sin => exact tinyF_ok m (by decide) x
  | tan => exact tinyF_ok m (by decide) x
  | cos =>
    refine okAt_of_nanOr ?_
    unfold elsF
    dsimp only
    rw [F32.ax_toNat, show (0x3c000000#32).toNat = 0x3c000000 from rfl]
    split_ifs with h
    swap
    · exact Mathri.F32.nanOr_nan _ _ _
    have hx : F32.Fin32 x := F32.fin_of_magword (h.trans (by norm_num))
    obtain ⟨-, -, c3⟩ := F32.word_cmp32 hx (c := 0x3c000000) (by norm_num)
    have e : F32.wordAbs32 0x3c000000 = 1 / 2 ^ 7 := by unfold F32.wordAbs32; norm_num
    have hlt : |F32.val x| < 1 / 2 ^ 7 := by
      have := (F32.word_cmp32 hx (c := 0x3c000000) (by norm_num)).1 h
      rwa [e] at this
    have hp := Real.pi_pos
    have hπ4 : Real.pi ≤ 4 := Real.pi_le_four
    refine Or.inr ⟨hx, fun n hn => ?_, ?_⟩
    · have h90 : (90 : ℝ) ≤ |180 * (n : ℝ) + 90| := by
        have hz : (90 : ℤ) ≤ |180 * n + 90| := by
          rcases abs_cases (180 * n + 90) with h | h <;> omega
        exact_mod_cast hz
      rw [← hn] at h90
      linarith only [h90, hlt]
    · refine Mathri.Cos.cosTiny_enclX_at hx (t := Real.pi * (F32.val x / 180)) ?_ ?_
      · rw [abs_mul, abs_of_pos hp, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 180)]
        have := mul_le_mul hπ4 hlt.le (abs_nonneg _) (by norm_num)
        linarith only [this]
      · constructor
        · intro h0; rw [h0, zero_div, mul_zero]
        · intro h0
          have := (mul_eq_zero.1 h0).resolve_left hp.ne'
          linarith only [this]

def name : PiFn → String
  | .sin => "mathri_sindf_in"
  | .cos => "mathri_cosdf_in"
  | .tan => "mathri_tandf_in"

/-- `mathri_{sin,cos,tan}df_in` outside round-to-nearest, without FMA. -/
def anyFn (fn : PiFn) : Fn1I :=
  ⟨name fn, .let_ "ux" (.bits (v# 0)) (xcutIR (R fn) 0x1000#32 (ker fn) (slowIR fn) (els fn))⟩

private theorem anyFn_runM (fn : PiFn) (m : Mode) (x : Binary32) :
    (anyFn fn).runM m x = xcutF (R fn) 0x1000#32 (kerF m fn) (exactF m fn)
      (elsF m fn) x := by
  have h := xcutIR_evalM m (R fn) 0x1000#32 (ker_evalM m fn) x (slow_evalM_any m fn x) (els_evalM m fn x)
  exact Prod.ext (congrArg (fun p => p.1) h) (congrArg (fun p => p.2.1) h)

theorem anyFn_spec (fn : PiFn) (m : Mode) (x : Binary32) : OkAt fn x ((anyFn fn).runM m x) := by
  rw [anyFn_runM]
  refine xcutF_ok (R_ok fn) (by decide) (by decide) (ε := 1 / 2 ^ 42) (by positivity)
    (by rw [show (0x1000#32).toNat = 0x1000 from rfl]; norm_num) (by norm_num) (els_ok m fn)
    (fun x hx _ _ h1 _ => ker_spec m fn hx (fun hc => ?_))
    (fun x hx y hy => exactF_ok m fn hx hy) x
  refine le_trans ?_ h1
  have e : (R fn).lo = 0x07000000 := by simp [R, hc]
  rw [e]; unfold F32.wordAbs32; norm_num

/-! ## The registrations -/

/-- A program that is right or NaN, before one that keeps the promise. -/
theorem orElse_spec {fn : PiFn} {g : Binary32 → Binary32 × Binary32} (hg : ∀ x, OkAt fn x (g x))
    {f : Binary32 → Binary32 × Binary32} (hf : DegSpec32In fn f) :
    DegSpec32In fn (fun x => if ExecFloat.Binary.isNaN (g x).1 then f x else g x) := by
  have inf : ∀ x, ¬ F32.Fin32 x → (if ExecFloat.Binary.isNaN (g x).1 then f x else g x) = f x := by
    intro x c
    rcases hg x with n | s
    · exact ite_eq_left n
    · exact (c s.1).elim
  have pick : ∀ (x : Binary32) (P : Binary32 × Binary32 → Prop), P (f x) →
      (F32.Fin32 x → DegAt fn x (g x) → SpecialAt fn x (g x) → P (g x)) →
      P (if ExecFloat.Binary.isNaN (g x).1 then f x else g x) := by
    intro x P h1 h2
    split_ifs with n
    · exact h1
    · obtain ⟨a, b, c⟩ := (hg x).resolve_left n
      exact h2 a b c
  cases fn with
  | sin =>
    obtain ⟨h1, h2, h3⟩ := hf
    refine ⟨fun x hx hd => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
    · exact pick x (fun p => F32.EnclX p.1 p.2 _) (h1 x hx hd) (fun _ a _ => a hd)
    · exact pick x (fun p => ExecFloat.Binary.toNatBits p.1 = zeroOf32 x ∧
        ExecFloat.Binary.toNatBits p.2 = zeroOf32 x) (h2 x hx n hn) (fun _ _ c => c n hn)
    · dsimp only; rw [inf x hx]; exact h3 x hx
  | cos =>
    obtain ⟨h1, h2, h3⟩ := hf
    refine ⟨fun x hx hd => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
    · exact pick x (fun p => F32.EnclX p.1 p.2 _) (h1 x hx hd) (fun _ a _ => a hd)
    · exact pick x (fun p => ExecFloat.Binary.toNatBits p.1 = 0 ∧ ExecFloat.Binary.toNatBits p.2 = 0)
        (h2 x hx n hn) (fun _ _ c => c n hn)
    · dsimp only; rw [inf x hx]; exact h3 x hx
  | tan =>
    obtain ⟨h1, h2, h3, h4⟩ := hf
    refine ⟨fun x hx hd => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
    · exact pick x (fun p => F32.EnclX p.1 p.2 _) (h1 x hx hd) (fun _ a _ => a hd)
    · exact pick x (fun p => ExecFloat.Binary.toNatBits p.1 =
          (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits p.2 =
          (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31)
        (h2 x hx n hn) (fun _ _ c => c.1 n hn)
    · exact pick x (fun p => ExecFloat.Binary.toNatBits p.1 = 0x7f800000 + n.natAbs % 2 * 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits p.2 = 0x7f800000 + n.natAbs % 2 * 2 ^ 31)
        (h3 x hx n hn) (fun _ _ c => c.2 n hn)
    · dsimp only; rw [inf x hx]; exact h4 x hx

/-- A program that is right or NaN, as a `Mathri.TryIn`. -/
def entry (fn : PiFn) (g : Fn1I) (hg : ∀ m x, OkAt fn x (g.runM m x)) (thm : String) : TryIn where
  F := deg32In fn
  onRun := DegSpec32In fn
  promise_iff f := by
    have e : f.runM .nearest = f.run := Fn1I.runM_nearest f
    change DegSpec32In fn f.run ↔ DegSpec32In fn (f.runM .nearest)
    rw [e]
  fn := g
  anyMode m _ hf := orElse_spec (hg m) hf
  theorem_ := thm

/-- `mathri_{sin,cos,tan}df_in` without FMA. -/
def tryIn (fn : PiFn) : TryIn :=
  entry fn (anyFn fn) (anyFn_spec fn) "Mathri.Special.Deg.F32.IN.AnyMode.anyFn_spec"

end Mathri.Special.Deg.F32.IN.AnyMode
