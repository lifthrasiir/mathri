/-
The binary32 interval versions `atanf_in`, `asinf_in` and `acosf_in` as MathriIR programs, and their
Lean models, around the binary64 kernels of `mathri_<f>f_cr` (`Mathri.Atan.F32.Fn`) without their
final rounding:

    ux = bits(x); ax = ux & 0x7fffffff
    atanf_in:  ax = +∞            [RD(±π/2), RU(±π/2)]
               otherwise          the interval shell of `sinf_in` (`F32.absInShell`) on the
                                  kernel's value on |x|, negated for x < 0; tiny path [x⁻, x] for
                                  x > 0 (`tinyBelowF`: arctan x lies within |x|³/2 below x)
    asinf_in:  |x| > 1, NaN       [NaN, NaN]
               otherwise          the same shell; tiny path [x, x⁺] for x > 0 (`tinyAboveF`)
    acosf_in:  |x| > 1, NaN       [NaN, NaN]
               x = 1              [+0, +0]
               otherwise          the ends from the kernel's value (`F32.absTailF`), with the
                                  exceptions keyed by ux (acos is neither odd nor even)
-/
module

public import Mathri.Atan.F32.Fn
public import Mathri.F32.InShell

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (absInShell absInShellIR absInShellIR_eval absTailF absTailIR absTailIR_eval
  tinyAboveF tinyAboveIR tinyAboveIR_eval tinyBelowF tinyBelowIR tinyBelowIR_eval)
open Mathri.F32 (Ends32 endsW endsWIR)
open Mathri.F32 (wordOf)

/-! ## The Lean models -/

/-- A kernel on `ax`, negated for a negative `x`. -/
def signedKerF (ker : BitVec 32 → Binary64) (x : Binary32) : Binary64 :=
  if (wordOf x).toNat < (0x80000000#32).toNat then ker (wordOf x &&& 0x7fffffff#32)
  else -ker (wordOf x &&& 0x7fffffff#32)

/-- The ends at `±∞` of `atanf_in`: `[RD(π/2), RU(π/2)]`, negated and swapped for `-∞`. -/
def atanInfF (ux : BitVec 32) : Ends32 :=
  if ux.toNat < (0x80000000#32).toNat then endsW 0x3fc90fda#32 0x3fc90fdb#32
  else endsW 0xbfc90fdb#32 0xbfc90fda#32

/-- `atanf_in` around a kernel on `ax`. -/
def atanInG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Ends32 :=
  if (wordOf x &&& 0x7fffffff#32) = 0x7f800000#32 then atanInfF (wordOf x)
  else absInShell true tinyBelowF (signedKerF ker) ex x

/-- `asinf_in` around a kernel on `ax`. -/
def asinInG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Ends32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat then
    absInShell true tinyAboveF (signedKerF ker) ex x
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- `acosf_in` around a kernel on `ux`. -/
def acosInG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Ends32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat then
    if wordOf x = 0x3f800000#32 then endsW 0#32 0#32
    else absTailF false ex (wordOf x) (wordOf x) (ker (wordOf x))
  else endsW 0x7fc00000#32 0x7fc00000#32

abbrev atanInF (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Ends32 :=
  atanInG (atanKerF W) ex

abbrev asinInF (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Ends32 :=
  asinInG (asinKerF W) ex

abbrev acosInF (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Ends32 :=
  acosInG (acosKerF W) ex

/-! ## The programs -/

/-- A kernel on `ax` (in the context `[ax, …]`), negated for a negative `x`, in the context
`[ax, ux, x]`. -/
def signedKerIR (ker : Exp [.u32, .u32, .f32] .f64) : Exp [.u32, .u32, .f32] .f64 :=
  .let_ ker (.ite (.ult (v# 2) (.word 0x80000000#32)) (v# 0) (.neg64 (v# 0)))

/-- `atanInfF`, in the context `[x]`. -/
def atanInfIR : Exp [.f32] (.tup [.f32, .f32]) :=
  .ite (.ult (.bits (v# 0)) (.word 0x80000000#32)) (endsWIR 0x3fc90fda#32 0x3fc90fdb#32)
    (endsWIR 0xbfc90fdb#32 0xbfc90fda#32)

/-- `atanf_in`. -/
def atanInIR (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .ite (.eq (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) atanInfIR
    (absInShellIR true tinyBelowIR (signedKerIR (atanKerIR W)) ex H)

/-- `asinf_in`. -/
def asinInIR (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x3f800001#32))
    (absInShellIR true tinyAboveIR (signedKerIR (asinKerIR W)) ex H)
    (endsWIR 0x7fc00000#32 0x7fc00000#32)

/-- `acosf_in`: in the context `[ux, ux, x]`, the first `ux` the key of the exceptions. -/
def acosInIR (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ (.bits (v# 0))
  (.let_ (v# 0)
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3f800001#32))
    (.ite (.eq (v# 0) (.word 0x3f800000#32)) (endsWIR 0#32 0#32)
      (.let_ (.let_ (.and (v# 0) (.word 0x7fffffff#32)) (acosKerIR W)) (absTailIR false H ex)))
    (endsWIR 0x7fc00000#32 0x7fc00000#32)))

/-! ## The programs compute the models -/

theorem signedKerIR_eval {ker : Exp [.u32, .u32, .f32] .f64} {kerF : BitVec 32 → Binary64}
    (hk : ∀ (ax ux : BitVec 32) (x : Binary32), ker.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) = kerF ax) (x : Binary32) :
    (signedKerIR ker).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      signedKerF kerF x := by
  simp only [signedKerIR, signedKerF, Exp.evalP, Env.get, hk, decide_eq_true_eq]

private theorem atanInIR_eval (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (atanInIR W ex H).eval (.cons x .nil) = atanInF W ex x := by
  have hs := absInShellIR_eval true (fun x => tinyBelowIR_eval _ x)
    (signedKerIR_eval (fun ax _ _ => atanKerIR_eval _ W ax _)) ex H x
  unfold Exp.eval at hs ⊢
  unfold atanInIR atanInF atanInG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hs]
  unfold atanInfIR atanInfF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, endsWIR, endsW]

private theorem asinInIR_eval (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (asinInIR W ex H).eval (.cons x .nil) = asinInF W ex x := by
  have hs := absInShellIR_eval true (fun x => tinyAboveIR_eval _ x)
    (signedKerIR_eval (fun ax _ _ => asinKerIR_eval _ W ax _)) ex H x
  unfold Exp.eval at hs ⊢
  unfold asinInIR asinInF asinInG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hs, endsWIR, endsW]

private theorem acosInIR_eval (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (acosInIR W ex H).eval (.cons x .nil) = acosInF W ex x := by
  unfold Exp.eval acosInIR acosInF acosInG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, acosKerIR_eval, absTailIR_eval, endsWIR,
    endsW]

/-- The program of `atanf_in`. -/
def atanInFn (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, atanInIR W ex H⟩

/-- The program of `asinf_in`. -/
def asinInFn (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, asinInIR W ex H⟩

/-- The program of `acosf_in`. -/
def acosInFn (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, acosInIR W ex H⟩

theorem atanInFn_run (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) :
    (atanInFn W ex name H).run x = ((atanInF W ex x).1, (atanInF W ex x).2.1) := by
  rw [Fn1I.run, show (atanInFn W ex name H).body = atanInIR W ex H from rfl, atanInIR_eval]

theorem asinInFn_run (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) :
    (asinInFn W ex name H).run x = ((asinInF W ex x).1, (asinInF W ex x).2.1) := by
  rw [Fn1I.run, show (asinInFn W ex name H).body = asinInIR W ex H from rfl, asinInIR_eval]

theorem acosInFn_run (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) :
    (acosInFn W ex name H).run x = ((acosInF W ex x).1, (acosInF W ex x).2.1) := by
  rw [Fn1I.run, show (acosInFn W ex name H).body = acosInIR W ex H from rfl, acosInIR_eval]

end Mathri.Atan
