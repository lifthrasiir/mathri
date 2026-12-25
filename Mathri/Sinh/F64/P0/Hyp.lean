/-
The faithful binary64 `sinh` and `cosh` (`p0`) on the kernel of the first stages of
`mathri_sinh_cr` and `mathri_cosh_cr`, on the whole range (`Mathri.Sinh.wideKerIR`; without FMA
`wideKerNIR`):

    sinh:  if 1/16 ≤ |x| < 620:  (h + l) with the sign of x       h + l ≈ sinh |x|
           else slow(x)
    cosh:  if |x| < 620:  h + l                                   h + l ≈ cosh (max(|x|, 2^-40))
           else slow(x)

`h + l` is within `4.83·2^-63·cosh x` (`5.56` without FMA) of the result, so its rounding is faithful. `slow` is a whole
faithful program. No axiom.
-/
module

public import Mathri.Promise.Far
public import Mathri.F64.Word
public import Mathri.Sinh.F64.WideSel
public import Mathri.Sinh.Spec
public import Mathri.Exp2.F64.CR.QuickTable
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Err
import Mathri.Sinh.F64.CR.HypQuick
import Mathri.Sinh.F64.CR.HypQuickRel
import Mathri.Sinh.F64.Wide
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- `2^-40`. -/
def wTinyC : Nat := 0x3d70000000000000

/-- `|x|`. -/
abbrev absIR64 {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.and (.bits64 x) (.word 0x7fffffffffffffff#64))

/-- `|x|`, as a model. -/
def absF64 (x : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (absW x).toNat

/-- `max(|x|, 2^-40)`. -/
def coshArg (x : Binary64) : Binary64 :=
  if absF64 x < d64 wTinyC then d64 wTinyC else absF64 x

/-- The kernel's value of `sinh`, from `1/16` up. -/
def wideSinhF (f : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  a64Sgn (wSh f T (absF64 x) + wSl f T (absF64 x)) x

/-- The kernel's value of `cosh`. -/
def wideCoshF (f : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  wHS f T (coshArg x) + wCl f T (coshArg x)

/-- `cosh`'s test: `fast` below 620, no lower end. -/
def wideShellF {α : Type} (fast slow : Binary64 → α) (x : Binary64) : α :=
  if (absW x).toNat < wWideHi.toNat then fast x else slow x

/-- `sinh`. -/
def sinhP0Fn (f : Bool) (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLoS wWideHi
    (.let_ "a" (absIR64 (v# 0)) (wKerIR f true T
      (.ofBits64 (.xor (.bits64 (.add64 (v# 1) (v# 0))) (.and (.bits64 (v# 20)) (.word wSgn64))))))
    (slow.far slowName (v# 0))⟩

/-- `cosh`. -/
def coshP0Fn (f : Bool) (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wWideHi))
    (.note (.rem "a = max(|x|, 2^-40)") <|
    .let_ "a" (.ite (.lt64 (absIR64 (v# 0)) (.f64 wTinyC)) (.f64 wTinyC) (absIR64 (v# 0)))
      (wKerIR f false T (.add64 (v# 1) (v# 0))))
    (slow.far slowName (v# 0))⟩

theorem sinhP0Fn_run (f : Bool) (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (sinhP0Fn f T slow slowName name).run x =
      quickShellF wQuickLoS wWideHi (wideSinhF f T) slow.run x := by
  unfold sinhP0Fn wKerIR wideKerIR wideKerNIR quickShellIR quickTabIR quickShellF Fn1D.far Fn1D.run Exp.eval
  cases f <;>
    simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, ite_true,
      Bool.false_eq_true, ite_false] <;> rfl

theorem coshP0Fn_run (f : Bool) (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (coshP0Fn f T slow slowName name).run x =
      wideShellF (wideCoshF f T) slow.run x := by
  unfold wideShellF coshP0Fn wKerIR wideKerIR wideKerNIR quickTabIR wideCoshF coshArg Fn1D.far Fn1D.run
    Exp.eval
  cases f <;>
    simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, Bool.false_eq_true,
      ite_false, ite_true] <;> rfl

/-! ## The kernel's values -/

/-- The sign of `x` put on a value for `|x|`. -/
theorem sgn_val {x b : Binary64} (hx : Fin64 x) (hb : Fin64 b) :
    Fin64 (a64Sgn b x) ∧ (0 ≤ val x ∧ val (a64Sgn b x) = val b ∨
      val x ≤ 0 ∧ val (a64Sgn b x) = -val b) := by
  obtain ⟨h1, h2, -, -⟩ := val_word_sign x hx
  rw [sp64_sgn]
  split_ifs with h
  · exact ⟨hb, .inl ⟨h1 h, rfl⟩⟩
  · exact ⟨neg_fin hb, .inr ⟨h2 (not_lt.1 h), val_neg hb⟩⟩

theorem wideSinh_faithful (f : Bool) {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (h1 : 1 / 16 ≤ |val x|)
    (h2 : |val x| ≤ 620) :
    Fin64 (wideSinhF f T x) ∧ |val (wideSinhF f T x) - Real.sinh (val x)| ≤ ulp (Real.sinh (val x)) := by
  obtain ⟨fa, va⟩ := wideAbs_spec hx
  change Fin64 (absF64 x) at fa
  change val (absF64 x) = |val x| at va
  obtain ⟨fh, fl, ah, al, hV⟩ := wSinhV f hT hs fa (by rw [va]; exact abs_nonneg _)
    (by rw [va]; exact h2)
  rw [va, Real.cosh_abs] at ah al hV
  replace hV := hV.trans (wErr_mul f _)
  have hc := cosh_le_sinh h1
  have hb := cosh_wide h2
  have hb' : (2 : ℝ) ^ 984 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hc0 := Real.one_le_cosh (val x)
  obtain ⟨fy, e⟩ := add_faithful_big fh fl (Y := Real.sinh |val x|)
    ((abs_add_le _ _).trans (le_trans (by
      rw [show (2 : ℝ) ^ 984 = 2 * 2 ^ 983 by rw [← pow_succ']]
      linarith only [ah, al, hb, hc0]) hb')) (hV.trans (by
      rw [← Real.abs_sinh, abs_abs]; norm_num; linarith only [hc, abs_nonneg (Real.sinh (val x))]))
  unfold wideSinhF
  obtain ⟨fs, h⟩ := sgn_val hx fy
  refine ⟨fs, ?_⟩
  rcases h with ⟨h0, h⟩ | ⟨h0, h⟩ <;> rw [h]
  · rwa [abs_of_nonneg h0] at e
  · rw [abs_of_nonpos h0, Real.sinh_neg, ulp_neg] at e
    rwa [show -val (wSh f T (absF64 x) + wSl f T (absF64 x)) - Real.sinh (val x) =
      -(val (wSh f T (absF64 x) + wSl f T (absF64 x)) - -Real.sinh (val x)) by ring, abs_neg]

/-- `max(|x|, 2^-40)` and what it costs `cosh`. -/
theorem coshArg_spec {x : Binary64} {B : ℝ} (hx : Fin64 x) (h2 : |val x| ≤ B) (hB : 1 ≤ B) :
    Fin64 (coshArg x) ∧ 0 ≤ val (coshArg x) ∧ val (coshArg x) ≤ B ∧
      Real.cosh (val x) ≤ Real.cosh (val (coshArg x)) ∧
      Real.cosh (val (coshArg x)) ≤ Real.cosh (val x) + 101 / 100 / 2 ^ 81 := by
  obtain ⟨fa, va⟩ := wideAbs_spec hx
  change Fin64 (absF64 x) at fa
  change val (absF64 x) = |val x| at va
  obtain ⟨fc, vc⟩ := of_decodes (w := wTinyC) (q := 1 / 2 ^ 40) (by decide +kernel)
  push_cast at vc
  unfold coshArg
  split_ifs with h
  · rw [lt_iff fa fc, va, vc] at h
    refine ⟨fc, by rw [vc]; positivity, by rw [vc]; exact le_trans (by norm_num) hB, ?_, ?_⟩
    · rw [vc, Real.cosh_le_cosh, abs_of_nonneg (a := 1 / 2 ^ 40) (by positivity)]; exact h.le
    · have h3 := Real.cosh_le_exp_half_sq (1 / 2 ^ 40)
      have h4 := Real.abs_exp_sub_one_sub_id_le (x := (1 / 2 ^ 40) ^ 2 / 2)
        (by rw [abs_of_nonneg (by positivity)]; norm_num)
      have h5 := (abs_le.1 h4).2
      have h6 := Real.one_le_cosh (val x)
      rw [vc]; norm_num at h3 h5 ⊢; linarith only [h3, h5, h6]
  · refine ⟨fa, by rw [va]; exact abs_nonneg _, by rw [va]; exact h2, ?_, ?_⟩
    · rw [va, Real.cosh_abs]
    · rw [va, Real.cosh_abs]; exact le_add_of_nonneg_right (by positivity)

theorem wideCosh_faithful (f : Bool) {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (h2 : |val x| ≤ 620) :
    Fin64 (wideCoshF f T x) ∧ |val (wideCoshF f T x) - Real.cosh (val x)| ≤ ulp (Real.cosh (val x)) := by
  obtain ⟨fa, a0, a1, c1, c2⟩ := coshArg_spec hx h2 (by norm_num)
  obtain ⟨fh, fl, ah, al, hV⟩ := wCoshV f hT hs fa a0 a1
  replace hV := hV.trans (wErr_mul f _)
  have hb := cosh_wide h2
  have hb' : (2 : ℝ) ^ 984 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hc0 := Real.one_le_cosh (val x)
  refine add_faithful_big fh fl ((abs_add_le _ _).trans (le_trans (by
      rw [show (2 : ℝ) ^ 984 = 2 * 2 ^ 983 by rw [← pow_succ']]
      norm_num at c2 ah al hb ⊢; linarith only [ah, al, hb, hc0, c2]) hb')) ?_
  have t := abs_add_le (val (wHS f T (coshArg x)) + val (wCl f T (coshArg x)) -
    Real.cosh (val (coshArg x))) (Real.cosh (val (coshArg x)) - Real.cosh (val x))
  rw [sub_add_sub_cancel, abs_of_nonneg (a := Real.cosh (val (coshArg x)) - Real.cosh (val x))
    (by linarith only [c1])] at t
  rw [abs_of_nonneg (a := Real.cosh (val x)) (by linarith only [hc0])]
  norm_num at hV c2 ⊢; linarith only [t, hV, c2, hc0]

/-! ## The whole functions -/

theorem wordAbs_loS : wordAbs wQuickLoS.toNat = 1 / 16 := by
  change wordAbs 0x3fb0000000000000 = 1 / 16; unfold wordAbs; norm_num

/-- **`sinh_p0` is faithful**, given a faithful slow path. -/
theorem sinhP0Fn_spec (f : Bool) {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {slow : Fn1D} (hS : SinhSpec64 slow.run 0)
    (slowName name : String) : SinhSpec64 (sinhP0Fn f T slow slowName name).run 0 := by
  rw [funext (sinhP0Fn_run f T slow slowName name)]
  obtain ⟨hcr, hhi, hlo, hinf, hninf, hnan, h0⟩ := hS
  have hslow : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 16 ∨ 620 ≤ |val x|) →
      quickShellF wQuickLoS wWideHi (wideSinhF f T) slow.run x = slow.run x :=
    fun x hx => quickShell_out (by decide) (by decide) (by decide) wordAbs_loS wordAbs_wide _ _ hx
  refine ⟨fun x hx hb => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, fun x hx => ?_,
    fun x hx h => ?_⟩
  · rcases quickShell_ge (lo := wQuickLoS) (by decide) (by decide) (by decide) wordAbs_loS wordAbs_wide
      (wideSinhF f T) slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he, zpow_zero, one_mul]; exact wideSinh_faithful f hT hs hx hxl hxa.le
    · rw [he]; exact hcr x hx hb
  · rw [hslow x (fun _ => .inr (wide_big (h.trans (Real.sinh_lt_cosh _).le)))]; exact hhi x hx h
  · rw [hslow x (fun _ => .inr (by
      have h' : (2 : ℝ) ^ 1024 ≤ Real.sinh (-val x) := by rw [Real.sinh_neg]; linarith only [h]
      have := wide_big (h'.trans (Real.sinh_lt_cosh _).le)
      rwa [abs_neg] at this))]
    exact hlo x hx h
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow x (fun _ => .inl (by rw [h, abs_zero]; norm_num))]; exact h0 x hx h

/-- The range of `cosh`'s test. -/
theorem wide_lt {x : Binary64} (h : (absW x).toNat < wWideHi.toNat) : Fin64 x ∧ |val x| < 620 := by
  rw [sp64_absW] at h
  have hw : wWideHi.toNat = 0x4083600000000000 := rfl
  have hx : Fin64 x := fin_of_magword (by omega)
  have := (word_cmp hx (c := wWideHi.toNat) (by rw [hw]; norm_num)).1 h
  rw [wordAbs_wide] at this
  exact ⟨hx, this⟩

theorem wideShell_out {α : Type} (fast slow : Binary64 → α) {x : Binary64}
    (hx : Fin64 x → 620 ≤ |val x|) : wideShellF fast slow x = slow x := by
  unfold wideShellF
  split_ifs with h
  · exact absurd (hx (wide_lt h).1) (not_le.2 (wide_lt h).2)
  · rfl

/-- **`cosh_p0` is faithful**, given a faithful slow path. -/
theorem coshP0Fn_spec (f : Bool) {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {slow : Fn1D} (hS : CoshSpec64 slow.run 0)
    (slowName name : String) : CoshSpec64 (coshP0Fn f T slow slowName name).run 0 := by
  rw [funext (coshP0Fn_run f T slow slowName name)]
  obtain ⟨hcr, hhi, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, (Fin64 x → 620 ≤ |val x|) →
      wideShellF (wideCoshF f T) slow.run x = slow.run x := fun x hx => wideShell_out _ _ hx
  refine ⟨fun x hx hb => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold wideShellF
    split_ifs with h
    · rw [zpow_zero, one_mul]; exact wideCosh_faithful f hT hs hx (wide_lt h).2.le
    · exact hcr x hx hb
  · rw [hslow x (fun _ => wide_big h)]; exact hhi x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

end Mathri.Sinh
