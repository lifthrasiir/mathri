/-
`pow` and `powr` without FMA in the caller's mode: the kernel of `Mathri.Pow.F64.AnyMode`, but where its `th`
is past `±1100` the result is sure to overflow or underflow, and is made at once (`kIR1`); beyond the
kernels' guard, a tiny `y`, where `x^y` is next to `1`, and a huge one (`|y| ≥ 2^64`), where `x^y` overflows
or is below every subnormal. These are a few operations, so inputs uniform in their logarithm do not fall back
to the guarded program. `wideIR` is the faithful program, `crIR` the correctly rounded one.
-/
module

public import Mathri.Pow.F64.AnyMode.Fn
public import Mathri.Pow.F64.AnyMode.NoFma.Ends
public import Mathri.Pow.F64.TinyY
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Pow.F64.CR.FastKer
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Pow.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow.F64.AnyMode FloatLib.Floats
open Mathri.Pow.F64.Fs (tinyG powG')

/-- The table of the logarithm. -/
abbrev Tl : List (BitVec 64) := Mathri.Pow.F64.CR.DdData.T
/-- The table of the exponential. -/
abbrev Ex : List (BitVec 64) := Mathri.Pow.F64.Fs.fsExp Mathri.Exp2.F64.P0.Data.T256

/-- `x`, or `|x|` for `pow`, whose huge exponents are even integers. -/
def baseW (any : Bool) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .u64 :=
  match any with
  | true => .and (.bits64 x) (.word 0x7fffffffffffffff#64)
  | false => .bits64 x

/-- `0 < x < ∞` (`any`: `x` finite and not zero), `|x| ≠ 1` and `2^64 ≤ |y| < ∞`, on `[y, x]`. -/
def hugeG (any : Bool) : Exp [.f64, .f64] .bool :=
  .eq (.or (.or
    (.ite (.ult (.isub (baseW any (v# 1)) (.word 1#64)) (.word 0x7fefffffffffffff#64))
      (.word 0#64) (.word 1#64))
    (.ite (.eq (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x3ff0000000000000#64))
      (.word 1#64) (.word 0#64)))
    (.ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x43f0000000000000#64))
      (.word 0x3c00000000000000#64)) (.word 0#64) (.word 1#64))) (.word 0#64)

/-- The high bit of `bits(1) - bits(|x|)` is set exactly when `|x| > 1`.
Toggling that bit for negative y selects the overflow side without a branch. -/
def farUpIR : Exp [.f64, .f64] .bool :=
  .ult (.word 0x7fffffffffffffff#64)
    (.xor (.isub (.word 0x3ff0000000000000#64) (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
      (.bits64 (v# 0)))

/-- `∞` or `0`, according to the sign of `y·log |x|` under the huge guard. -/
def farIR : Exp [.f64, .f64] .f64 :=
  .ofBits64 (.ite farUpIR (.word 0x7ff0000000000000#64) (.word 0#64))

/-! ## The kernel, and the sure overflow and underflow -/

/-- The magnitude and sign bits of a word, and one. -/
def wMag : BitVec 64 := 0x7fffffffffffffff#64
def wSgn : BitVec 64 := 0x8000000000000000#64
def wOneW : BitVec 64 := 0x3ff0000000000000#64

/-- NaN. -/
def nanIR {Γ : List Ty} : Exp Γ .f64 := .ofBits64 (.word 0x7ff8000000000000#64)

/-- What the kernel gives in range: `(0, tl, h, l)`, on `[l, h, tl]`. -/
def finT (Δ : List Ty) : Exp (.f64 :: .f64 :: .f64 :: Δ) (.tup [.f64, .f64, .f64, .f64]) :=
  .tcons (.f64 0) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- And out of range: `(th, 0, NaN, 0)`, on `[tl, th]`. -/
def outT (Δ : List Ty) : Exp (.f64 :: .f64 :: Δ) (.tup [.f64, .f64, .f64, .f64]) :=
  .tcons (v# 1) (.tcons (.f64 0) (.tcons nanIR (.tcons (.f64 0) .tnil)))

/-- The ending: `_cr`'s or the faithful one, on `[l, h, tl]`. -/
def endIR (cr : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  match cr with
  | true => zivVIR false
  | false => Mathri.F64.fixDDIR

/-- `|th| ≥ 1100`. -/
def sureIR {Γ : List Ty} (th : Exp Γ .f64) : Exp Γ .bool :=
  .ult (.word 0x40912fffffffffff#64) (.and (.bits64 th) (.word wMag))

/-- `±2^1023`, or `±2^-1022`, by the sign of `th`; the sign is that of the word `sw`. -/
def bigIR {Γ : List Ty} (th : Exp Γ .f64) : Exp Γ .u64 :=
  .ite (.ult (.bits64 th) (.word wSgn)) (.word 0x7fe0000000000000#64) (.word 0x0010000000000000#64)

/-- A sure overflow or underflow of `pow`, where `x^y` is positive, on the context after `[v]` and the tuple:
`th` is `v# 4`. -/
def sureP (cr : Bool) {Γ : List Ty} (th : Exp Γ .f64) : Exp Γ .f64 :=
  match cr with
  | true => .let_ "big" (bigIR th) (.mul64 (.ofBits64 (v# 0)) (.ofBits64 (v# 0)))
  | false => .ite (.ult (.bits64 th) (.word wSgn)) (.ofBits64 (.word 0x7ff0000000000000#64)) (.f64 0)

/-- The kernel of `pow` on `[y, x]`, under its guard. -/
def kIR1 (cr : Bool) : Exp [.f64, .f64] .f64 :=
  .let_ "x" (v# 1)
  (.unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["th", "tl", "h", "l"])
    (redKIRt false Tl Ex (v# 1) finT outT)
    (.let_ "v" (endIR cr)
      (.note (.rem "|th| >= 1100: x^y is past every binary64, or below every subnormal.") <|
        .ite (.expect (sureIR (v# 4)) false) (sureP cr (v# 4)) (v# 0))))

/-! ## Outside the guard -/

/-- Outside the kernel's guard, faithful: `1`, `∞`, `0` or NaN. -/
def outIR (any : Bool) : Exp [.f64, .f64] .f64 :=
  .note (.rem "A tiny y: x^y is next to 1. A huge one: x^y overflows or underflows past every subnormal.") <|
  .ite tinyG (.ofBits64 (.word 0x3ff0000000000000#64))
    (.ite (hugeG any) farIR nanIR)

/-- `1 + 2^-1022` where `y·log2 x > 0`, else `1 - 2^-1022`, in the mode. -/
def nextIR : Exp [.f64, .f64] .f64 :=
  .add64 (.f64 0x3ff0000000000000)
    (.ite (.eq (.ite (.ult (.word wOneW) (.bits64 (v# 1))) (.word 1#64) (.word 0#64))
        (.ite (.ult (.bits64 (v# 0)) (.word wSgn)) (.word 1#64) (.word 0#64)))
      (.f64 0x0010000000000000) (.f64 0x8010000000000000))

/-- `2^1023·2^1023` or `2^-1022·2^-1022` in the mode, `x^y` past the range. -/
def farCrIR : Exp [.f64, .f64] .f64 :=
  .let_ "big" (.ite (.eq (.ite (.ult (.word wOneW) (.and (.bits64 (v# 1)) (.word wMag))) (.word 1#64) (.word 0#64))
      (.ite (.ult (.bits64 (v# 0)) (.word wSgn)) (.word 1#64) (.word 0#64)))
    (.word 0x7fe0000000000000#64) (.word 0x0010000000000000#64))
    (.mul64 (.ofBits64 (v# 0)) (.ofBits64 (v# 0)))

/-- Outside the kernel's guard, rounded in the mode, or NaN. -/
def outCrIR (any : Bool) : Exp [.f64, .f64] .f64 :=
  .note (.rem "A tiny y: x^y is next to 1. A huge one: x^y overflows or underflows past every subnormal.") <|
  .ite tinyG nextIR (.ite (hugeG any) farCrIR nanIR)

/-- The faithful program: the kernel under its guard, `outIR` elsewhere. -/
def wideIR (any : Bool) : Exp [.f64, .f64] .f64 :=
  .ite powG' (kIR1 false) (outIR any)

/-- The correctly rounded one. -/
def crIR (any : Bool) : Exp [.f64, .f64] .f64 :=
  .ite powG' (kIR1 true) (outCrIR any)

def powFix : Fn2D := ⟨"mathri_pow_nofma_any", wideIR true⟩
def powrFix : Fn2D := ⟨"mathri_powr_nofma_any", wideIR false⟩
def powCr : Fn2D := ⟨"mathri_pow_cr_nofma_any", crIR true⟩
def powrCr : Fn2D := ⟨"mathri_powr_cr_nofma_any", crIR false⟩

/-! ## The kernel's value -/

/-- `|th| ≥ 1100`, on the word. -/
def SureW (th : Binary64) : Prop := wSure ≤ ExecFloat.Binary.toNatBits th % 2 ^ 63

instance (th : Binary64) : Decidable (SureW th) := by unfold SureW; infer_instance

/-- The ending. -/
noncomputable def endV (cr : Bool) (m : Mode) (h l tl : Binary64) : Binary64 :=
  if cr then zivV m false h l tl else Mathri.F64.fixDD m h l

/-- A sure overflow or underflow of `pow`. -/
def sureV (cr : Bool) (m : Mode) (th : Binary64) : Binary64 :=
  if cr then
    ExecFloat.Binary.mul (d64 (if decide (ExecFloat.Binary.toNatBits th < 2 ^ 63) then wHuge false else wMin false))
      (d64 (if decide (ExecFloat.Binary.toNatBits th < 2 ^ 63) then wHuge false else wMin false)) m
  else d64 (if decide (ExecFloat.Binary.toNatBits th < 2 ^ 63) then 0x7ff0000000000000 else 0)

theorem sureIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (th : Exp Γ .f64) (ρ : Env Γ) :
    (sureIR th).evalM m pool ρ = decide (SureW (th.evalM m pool ρ)) := by
  change decide ((0x40912fffffffffff#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th.evalM m pool ρ)) &&&
    0x7fffffffffffffff#64).toNat) = _
  rw [decide_eq_decide, word64_abs_toNat, show (0x40912fffffffffff#64).toNat = 0x40912fffffffffff from rfl]
  unfold SureW wSure
  omega

/-- **The kernel** of `pow`, under its guard: the ending of `h + l`, a sure overflow or underflow, or the
ending of NaN. -/
theorem kIR1_evalM (cr : Bool) (m : Mode) (pool : Nat → Binary32) (x y : Binary64) :
    (kIR1 cr).evalM m pool (.cons y (.cons x .nil)) =
      if kRange (kTh m y (rM m false Tl x) (s0M m Tl x)) (kTl m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))
      then endV cr m (kH Ex m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))
        (kL Ex m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))
        (kTl m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))
      else if SureW (kTh m y (rM m false Tl x) (s0M m Tl x)) then sureV cr m (kTh m y (rM m false Tl x) (s0M m Tl x))
      else endV cr m nanD (d64 0) (d64 0) := by
  have s0 : ¬ SureW (d64 0) := by unfold SureW; decide +kernel
  have R := redKIRt_evalM false Tl Ex m pool (Γ := [.f64, .f64]) (v# 1) finT outT
    (fun h l tl => (d64 0, tl, h, l, ())) (fun th _ => (th, d64 0, nanD, d64 0, ()))
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) x (.cons y (.cons x .nil))
  simp only [Exp.evalM, Env.get] at R
  have E : ∀ (ρ : Env [.f64, .f64, .f64, .f64, .f64, .f64, .f64]),
      (endIR cr).evalM m pool ρ = endV cr m (ρ.get (.succ .zero)) (ρ.get .zero) (ρ.get (.succ (.succ .zero))) := by
    intro ρ
    match ρ with
    | .cons l (.cons h (.cons tl ρ)) =>
      cases cr
      · exact Mathri.F64.fixDDIR_evalM m pool h l _
      · exact zivVIR_evalM m false pool h l tl _
  simp only [kIR1, Exp.evalM, Env.get]
  rw [R]
  by_cases hr : kRange (kTh m y (rM m false Tl x) (s0M m Tl x)) (kTl m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))
  · rw [ite_eq_left hr, ite_eq_left hr]
    simp only [Env.pushT, List.reverseAux, E, Env.get, sureIR_evalM, Exp.evalM, s0, decide_false, Bool.false_eq_true,
      ite_false]
  rw [ite_eq_right hr, ite_eq_right hr]
  simp only [Env.pushT, List.reverseAux, E, Env.get, sureIR_evalM, Exp.evalM, decide_eq_true_eq]
  by_cases hs : SureW (kTh m y (rM m false Tl x) (s0M m Tl x))
  swap
  · rw [ite_eq_right hs, ite_eq_right hs]
  rw [ite_eq_left hs, ite_eq_left hs]
  have w : ∀ v : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)).toNat = ExecFloat.Binary.toNatBits v :=
    fun v => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 v)]
  cases cr
  · simp only [sureP, sureV, Exp.evalM, Env.get, Bool.false_eq_true, ite_false]
    simp only [wSgn, w, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
    unfold d64
    split_ifs <;> rfl
  · simp only [sureP, sureV, bigIR, Exp.evalM, Env.get, ite_true]
    simp only [wSgn, w, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
    split_ifs <;> rfl

end Mathri.Pow.F64.AnyMode.NoFma
