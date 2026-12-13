/-
The binary32 interval versions `asinhf_in`, `acoshf_in` and `atanhf_in` as MathriIR programs, and
their Lean models, around the binary64 kernels of `mathri_<f>f_cr` (`Mathri.Asinh.F32.Fn`) without
their final rounding:

    ux = bits(x); ax = ux & 0x7fffffff
    asinhf_in:  ax < +∞           the interval shell of `sinf_in` (`F32.absInShell`) on the
                                  kernel's value on |x|, negated for x < 0; tiny path [x⁻, x] for
                                  x > 0 (`tinyBelowF`: arsinh x lies within x³/2 below x)
                ±∞                [x, x]
    atanhf_in:  ax < 1            the same shell; tiny path [x, x⁺] for x > 0 (`tinyAboveF`)
                ±1                [x·∞, x·∞]
    acoshf_in:  x = 1             [+0, +0]
                1 < x < +∞        the ends from the kernel's value (`F32.absTailF`), with
                                  the exceptions keyed by ux
                +∞                [+∞, +∞]
    otherwise                     [NaN, NaN]
-/
module

public import Mathri.Asinh.F32.Fn
public import Mathri.Atan.F32.IN.Fn

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Log2 Mathri.Sin FloatLib.Floats
open Mathri.F32 (absInShell absInShellIR absInShellIR_eval absTailF absTailIR absTailIR_eval
  tinyAboveF tinyAboveIR tinyAboveIR_eval tinyBelowF tinyBelowIR tinyBelowIR_eval)
open Mathri.F32 (Ends32 endsW endsWIR)
open Mathri.F32 (wordOf)
open Mathri.Atan (signedKerF signedKerIR signedKerIR_eval)

/-! ## The Lean models -/

/-- The ends past the main path of an odd function, on `ux` with `ax ≥ lim`: `[inf, inf]` with the
sign of `x` at the word `lim`, NaN above. -/
def poleF (lim inf : BitVec 32) (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32) = lim then
    endsW (inf ^^^ (ux &&& 0x80000000#32)) (inf ^^^ (ux &&& 0x80000000#32))
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- `asinhf_in` around a kernel on `ax`. -/
def asinhInG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Ends32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    absInShell true tinyBelowF (signedKerF ker) ex x
  else poleF 0x7f800000#32 0x7f800000#32 (wordOf x)

/-- `atanhf_in` around a kernel on `ax`. -/
def atanhInG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Ends32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat then
    absInShell true tinyAboveF (signedKerF ker) ex x
  else poleF 0x3f800000#32 0x7f800000#32 (wordOf x)

/-- `acoshf_in` around a kernel on `ux`: `ux - 0x3f800000` below `0x40000000` is a finite `x ≥ 1`,
and equal to it is `+∞`. -/
def acoshInG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Ends32 :=
  if (wordOf x - 0x3f800000#32).toNat < (0x40000000#32).toNat then
    if wordOf x = 0x3f800000#32 then endsW 0#32 0#32
    else absTailF false ex (wordOf x) (wordOf x) (ker (wordOf x))
  else if (wordOf x - 0x3f800000#32) = 0x40000000#32 then endsW 0x7f800000#32 0x7f800000#32
  else endsW 0x7fc00000#32 0x7fc00000#32

abbrev asinhInF (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Ends32 :=
  asinhInG (asinhKerF W) ex

abbrev atanhInF (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Ends32 :=
  atanhInG (atanhKerF W) ex

abbrev acoshInF (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Ends32 :=
  acoshInG (acoshKerF W) ex

/-! ## The programs -/

/-- `poleF`, in the context `[x]`. -/
def poleIR (lim inf : BitVec 32) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ (.bits (v# 0))
  (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word lim))
    (.let_ (.xor (.word inf) (.and (v# 0) (.word 0x80000000#32)))
      (.tcons (.ofBits (v# 0)) (.tcons (.ofBits (v# 0)) .tnil)))
    (endsWIR 0x7fc00000#32 0x7fc00000#32))

/-- `asinhf_in`. -/
def asinhInIR (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (absInShellIR true tinyBelowIR (signedKerIR (asinhKerIR W)) ex H)
    (poleIR 0x7f800000#32 0x7f800000#32)

/-- `atanhf_in`. -/
def atanhInIR (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x3f800000#32))
    (absInShellIR true tinyAboveIR (signedKerIR (atanhKerIR W)) ex H)
    (poleIR 0x3f800000#32 0x7f800000#32)

/-- `acoshf_in`: in the context `[ux, ux, x]`, the first `ux` the key of the exceptions. -/
def acoshInIR (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ (.bits (v# 0))
  (.let_ (v# 0)
  (.ite (.ult (.isub (v# 0) (.word 0x3f800000#32)) (.word 0x40000000#32))
    (.ite (.eq (v# 0) (.word 0x3f800000#32)) (endsWIR 0#32 0#32)
      (.let_ (acoshKerIR W) (absTailIR false H ex)))
    (.ite (.eq (.isub (v# 0) (.word 0x3f800000#32)) (.word 0x40000000#32))
      (endsWIR 0x7f800000#32 0x7f800000#32)
      (endsWIR 0x7fc00000#32 0x7fc00000#32))))

/-! ## The programs compute the models -/

private theorem poleIR_eval (lim inf : BitVec 32) (x : Binary32) :
    (poleIR lim inf).eval (.cons x .nil) = poleF lim inf (wordOf x) := by
  unfold Exp.eval poleIR poleF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, endsWIR, endsW]

private theorem asinhInIR_eval (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (asinhInIR W ex H).eval (.cons x .nil) = asinhInF W ex x := by
  have hs := absInShellIR_eval true (fun x => tinyBelowIR_eval _ x)
    (signedKerIR_eval (fun ax _ _ => asinhKerIR_eval _ W ax _)) ex H x
  have hp := poleIR_eval 0x7f800000#32 0x7f800000#32 x
  unfold Exp.eval at hs hp ⊢
  unfold asinhInIR asinhInF asinhInG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hs, hp]

private theorem atanhInIR_eval (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (atanhInIR W ex H).eval (.cons x .nil) = atanhInF W ex x := by
  have hs := absInShellIR_eval true (fun x => tinyAboveIR_eval _ x)
    (signedKerIR_eval (fun ax _ _ => atanhKerIR_eval _ W ax _)) ex H x
  have hp := poleIR_eval 0x3f800000#32 0x7f800000#32 x
  unfold Exp.eval at hs hp ⊢
  unfold atanhInIR atanhInF atanhInG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hs, hp]

private theorem acoshInIR_eval (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (acoshInIR W ex H).eval (.cons x .nil) = acoshInF W ex x := by
  unfold Exp.eval acoshInIR acoshInF acoshInG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, acoshKerIR_eval, absTailIR_eval, endsWIR,
    endsW]

/-- The program of `asinhf_in`. -/
def asinhInFn (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, asinhInIR W ex H⟩

/-- The program of `atanhf_in`. -/
def atanhInFn (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, atanhInIR W ex H⟩

/-- The program of `acoshf_in`. -/
def acoshInFn (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, acoshInIR W ex H⟩

theorem asinhInFn_run (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) :
    (asinhInFn W ex name H).run x = ((asinhInF W ex x).1, (asinhInF W ex x).2.1) := by
  rw [Fn1I.run, show (asinhInFn W ex name H).body = asinhInIR W ex H from rfl, asinhInIR_eval]

theorem atanhInFn_run (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) :
    (atanhInFn W ex name H).run x = ((atanhInF W ex x).1, (atanhInF W ex x).2.1) := by
  rw [Fn1I.run, show (atanhInFn W ex name H).body = atanhInIR W ex H from rfl, atanhInIR_eval]

theorem acoshInFn_run (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) :
    (acoshInFn W ex name H).run x = ((acoshInF W ex x).1, (acoshInF W ex x).2.1) := by
  rw [Fn1I.run, show (acoshInFn W ex name H).body = acoshInIR W ex H from rfl, acoshInIR_eval]

end Mathri.Asinh
