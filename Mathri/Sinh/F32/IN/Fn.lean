/-
The binary32 interval versions `sinhf_in`, `coshf_in` and `tanhf_in` as MathriIR programs, and their
Lean models, around the binary64 kernels of `mathri_<f>f_cr` (`Mathri.Sinh.F32.Fn`) without their
final rounding, in the interval shell of `sinf_in` (`F32.absInShell`):

    ux = bits(x); ax = ux & 0x7fffffff
    sinhf_in:  ax < 0x42b2d4fd    the shell on the kernel's value on |x|, negated for x < 0; tiny
                                  path [x, x⁺] for x > 0 (`tinyAboveF`: sinh x lies within x³/2
                                  above x)
               finite             [largest finite, +∞], negated and swapped for x < 0
                                  (|sinh x| ≥ 2^128)
               ±∞                 [x, x]
    coshf_in:  ax < 0x42b2d4fd    the shell on the kernel's value; tiny path [1, 1⁺] ([1, 1] at ±0)
               finite             [largest finite, +∞]
               ±∞                 [+∞, +∞]
    tanhf_in:  ax < 0x41200000    the shell on the kernel's value on |x|, negated for x < 0; tiny
                                  path [x⁻, x] for x > 0 (`tinyBelowF`)
               finite             [1⁻, 1], negated and swapped for x < 0 (1 - 2^-27 ≤ tanh |x| < 1)
               ±∞                 [±1, ±1]
    NaN                           [NaN, NaN]
-/
module

public import Mathri.Sinh.F32.Fn
public import Mathri.Atan.F32.IN.Fn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats
open Mathri.F32 (absInShell absInShellIR absInShellIR_eval tinyAboveF tinyAboveIR tinyAboveIR_eval
  tinyBelowF tinyBelowIR tinyBelowIR_eval)
open Mathri.F32 (Ends32 endsW endsWIR)
open Mathri.F32 (wordOf)
open Mathri.Atan (signedKerF signedKerIR signedKerIR_eval)

/-! ## The Lean models -/

/-- The ends past the main path, on `ux`: below `+∞` the ends `[lo, hi]` for `x > 0`, negated and
swapped for `x < 0`; `inf` at `±∞` (for `x < 0` with its sign bit set); NaN for NaN. -/
def bigF (lo hi inf : BitVec 32) (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if ux.toNat < (0x80000000#32).toNat then endsW lo hi
    else endsW (hi ^^^ 0x80000000#32) (lo ^^^ 0x80000000#32)
  else if (ux &&& 0x7fffffff#32) = 0x7f800000#32 then
    endsW (inf ^^^ (ux &&& 0x80000000#32)) (inf ^^^ (ux &&& 0x80000000#32))
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- The ends past the main path of the even `cosh`: `[lo, hi]` below `+∞`, `[+∞, +∞]` at `±∞`. -/
def bigEvenF (lo hi : BitVec 32) (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then endsW lo hi
  else if (ux &&& 0x7fffffff#32) = 0x7f800000#32 then endsW 0x7f800000#32 0x7f800000#32
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- The tiny path of `cosh`: `[1, 1]` at `±0`, `[1, 1⁺]` elsewhere. -/
def coshTinyF (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32).toNat < (1#32).toNat then endsW 0x3f800000#32 0x3f800000#32
  else endsW 0x3f800000#32 0x3f800001#32

/-- A kernel on `ax`, unsigned. -/
def absKerF (ker : BitVec 32 → Binary64) (x : Binary32) : Binary64 := ker (wordOf x &&& 0x7fffffff#32)

/-- `sinhf_in` around a kernel on `ax`. -/
def sinhInG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Ends32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat then
    absInShell true tinyAboveF (signedKerF ker) ex x
  else bigF 0x7f7fffff#32 0x7f800000#32 0x7f800000#32 (wordOf x)

/-- `coshf_in` around a kernel on `ax`. -/
def coshInG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Ends32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat then
    absInShell false coshTinyF (absKerF ker) ex x
  else bigEvenF 0x7f7fffff#32 0x7f800000#32 (wordOf x)

/-- `tanhf_in` around a kernel on `ax`. -/
def tanhInG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Ends32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat then
    absInShell true tinyBelowF (signedKerF ker) ex x
  else bigF 0x3f7fffff#32 0x3f800000#32 0x3f800000#32 (wordOf x)

abbrev sinhInF (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Ends32 :=
  sinhInG (sinhKerF S) ex

abbrev coshInF (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Ends32 :=
  coshInG (coshKerF S) ex

abbrev tanhInF (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Ends32 :=
  tanhInG (tanhKerF S) ex

/-! ## The programs -/

/-- `bigF`, in the context `[x]`. -/
def bigIR (lo hi inf : BitVec 32) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.ult (v# 0) (.word 0x80000000#32)) (endsWIR lo hi)
      (endsWIR (hi ^^^ 0x80000000#32) (lo ^^^ 0x80000000#32)))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (.let_ (.xor (.word inf) (.and (v# 0) (.word 0x80000000#32)))
        (.tcons (.ofBits (v# 0)) (.tcons (.ofBits (v# 0)) .tnil)))
      (endsWIR 0x7fc00000#32 0x7fc00000#32)))

/-- `bigEvenF`, in the context `[x]`. -/
def bigEvenIR (lo hi : BitVec 32) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x7f800000#32)) (endsWIR lo hi)
    (.ite (.eq (v# 0) (.word 0x7f800000#32)) (endsWIR 0x7f800000#32 0x7f800000#32)
      (endsWIR 0x7fc00000#32 0x7fc00000#32)))

/-- `coshTinyF`, in the context `[ax, ux, x]`. -/
def coshTinyIR : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.ult (v# 0) (.word 1#32)) (endsWIR 0x3f800000#32 0x3f800000#32)
    (endsWIR 0x3f800000#32 0x3f800001#32)

/-- An interval program: below the word `lim` the shell `main`, else `big`. -/
def limIR (lim : BitVec 32) (main big : Exp [.f32] (.tup [.f32, .f32])) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word lim)) main big

/-- `sinhf_in`. -/
def sinhInIR (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  limIR 0x42b2d4fd#32 (absInShellIR true tinyAboveIR (signedKerIR (sinhKerIR S)) ex H)
    (bigIR 0x7f7fffff#32 0x7f800000#32 0x7f800000#32)

/-- `coshf_in`. -/
def coshInIR (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  limIR 0x42b2d4fd#32 (absInShellIR false coshTinyIR (coshKerIR S) ex H)
    (bigEvenIR 0x7f7fffff#32 0x7f800000#32)

/-- `tanhf_in`. -/
def tanhInIR (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  limIR 0x41200000#32 (absInShellIR true tinyBelowIR (signedKerIR (tanhKerIR S)) ex H)
    (bigIR 0x3f7fffff#32 0x3f800000#32 0x3f800000#32)

/-! ## The programs compute the models -/

private theorem bigIR_eval (lo hi inf : BitVec 32) (x : Binary32) :
    (bigIR lo hi inf).eval (.cons x .nil) = bigF lo hi inf (wordOf x) := by
  unfold Exp.eval bigIR bigF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, endsWIR, endsW]

private theorem bigEvenIR_eval (lo hi : BitVec 32) (x : Binary32) :
    (bigEvenIR lo hi).eval (.cons x .nil) = bigEvenF lo hi (wordOf x) := by
  unfold Exp.eval bigEvenIR bigEvenF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, endsWIR, endsW]

private theorem coshTinyIR_eval (ux : BitVec 32) (x : Binary32) :
    coshTinyIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ux &&& 0x7fffffff#32) (.cons ux (.cons x .nil))) = coshTinyF ux := by
  simp only [coshTinyIR, coshTinyF, Exp.evalP, Env.get, decide_eq_true_eq, endsWIR, endsW]

private theorem limIR_eval (lim : BitVec 32) (main big : Exp [.f32] (.tup [.f32, .f32])) (x : Binary32) :
    (limIR lim main big).eval (.cons x .nil) =
      if (wordOf x &&& 0x7fffffff#32).toNat < lim.toNat then main.eval (.cons x .nil)
      else big.eval (.cons x .nil) := by
  unfold Exp.eval limIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]

private theorem sinhInIR_eval (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (sinhInIR S ex H).eval (.cons x .nil) = sinhInF S ex x := by
  rw [sinhInIR, limIR_eval, bigIR_eval, absInShellIR_eval true (fun x => tinyAboveIR_eval _ x)
    (signedKerIR_eval (fun ax _ _ => sinhKerIR_eval _ S ax _)) ex H x]
  rfl

private theorem coshInIR_eval (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (coshInIR S ex H).eval (.cons x .nil) = coshInF S ex x := by
  rw [coshInIR, limIR_eval, bigEvenIR_eval, absInShellIR_eval false (fun x => coshTinyIR_eval _ x)
    (kerF := absKerF (coshKerF S)) (fun x => coshKerIR_eval _ S _ _) ex H x]
  rfl

private theorem tanhInIR_eval (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (tanhInIR S ex H).eval (.cons x .nil) = tanhInF S ex x := by
  rw [tanhInIR, limIR_eval, bigIR_eval, absInShellIR_eval true (fun x => tinyBelowIR_eval _ x)
    (signedKerIR_eval (fun ax _ _ => tanhKerIR_eval _ S ax _)) ex H x]
  rfl

/-- The program of `sinhf_in`. -/
def sinhInFn (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, sinhInIR S ex H⟩

/-- The program of `coshf_in`. -/
def coshInFn (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, coshInIR S ex H⟩

/-- The program of `tanhf_in`. -/
def tanhInFn (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, tanhInIR S ex H⟩

theorem sinhInFn_run (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) :
    (sinhInFn S ex name H).run x = ((sinhInF S ex x).1, (sinhInF S ex x).2.1) := by
  rw [Fn1I.run, show (sinhInFn S ex name H).body = sinhInIR S ex H from rfl, sinhInIR_eval]

theorem coshInFn_run (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) :
    (coshInFn S ex name H).run x = ((coshInF S ex x).1, (coshInF S ex x).2.1) := by
  rw [Fn1I.run, show (coshInFn S ex name H).body = coshInIR S ex H from rfl, coshInIR_eval]

theorem tanhInFn_run (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) :
    (tanhInFn S ex name H).run x = ((tanhInF S ex x).1, (tanhInF S ex x).2.1) := by
  rw [Fn1I.run, show (tanhInFn S ex name H).body = tanhInIR S ex H from rfl, tanhInIR_eval]

end Mathri.Sinh
