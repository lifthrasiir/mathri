/-
The binary32 interval versions of `sinpi`, `cospi` and `tanpi`, around the kernel of their
correctly rounded versions (`Mathri.Pi.F32.Fn`), with both ends:

    ux = bits(x); ax = ux & 0x7fffffff
    x not finite                 [NaN, NaN]
    |x| ≥ 2^24                   x is an even integer: [r, r], r the IEEE value (`pfBig`)
    cospi, |x| < 2^-14           [1⁻, 1] (`[1, 1]` at `±0`, `Mathri.Cos.cosTinyF`)
    exact reduction on an entry of `pfExMask`
                                 2|x| an integer (4|x| for tanpi): [r, r], r the result of the
                                 correctly rounded program without its exceptions (`pfSign` of
                                 `RN(v)`, `pfZeroOK`): the IEEE zeros and poles, and ±1
    otherwise                    the ends from the kernel value `v` on `|x|`, negated for a negative
                                 `x` when the function is odd (`pfSV`), as `F32.absTailF`,
                                 with the exceptions keyed by `ax`

The kernel's value at the exact points of `sinpi` and `cospi` is `±(1 - 2^-53)`, not `±1`, and
`tanpi`'s is `±∞` at the half-integers: hence the path of its own, which `tanpi` also takes at the
quarter-integers (`±1`). The strict axiom leaves these points out.
-/
module

public import Mathri.Pi.F32.Fn
import Mathri.F32.InShell
public import Mathri.Cos.F32.IN.Fn

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.Cos Mathri.F64 FloatLib.Floats
open Mathri.F32 (absTailF absTailIR absTailIR_eval)
open Mathri.F32 (Ends32 endsW endsWIR m63)
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The Lean model -/

/-- The table entries of the exact points, as a mask: `0 mod 64` (`2a` an integer), and for `tanpi`
`0 mod 32` (`4a` an integer, where `tan(πa) = ±1` too). -/
def pfExMask : PiFn → BitVec 32
  | .tan => 31#32
  | _ => 63#32

/-- Whether the reduction of `a` is exact on a table entry of `pfExMask fn`: `t = ±0`. -/
def pfExactF (fn : PiFn) (a : Binary32) : Bool :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (pfRed a).1) &&& m63) |||
    ((pfIdx (pfRed a).2) &&& pfExMask fn).setWidth 64) == 0#64

/-- The kernel value on `a = |x|`, negated for a negative `x` (the word `ux`) when `fn` is odd. -/
def pfSVF (W : CRWords) (fn : PiFn) (ux : BitVec 32) (a : Binary32) : Binary64 :=
  match fn with
  | .cos => pfVal W .cos (pfRed a).1 (pfIdx (pfRed a).2)
  | fn => if ux.toNat < (0x80000000#32).toNat then pfVal W fn (pfRed a).1 (pfIdx (pfRed a).2)
      else -pfVal W fn (pfRed a).1 (pfIdx (pfRed a).2)

theorem pfSVF_odd {fn : PiFn} (hc : fn ≠ .cos) (W : CRWords) (ux : BitVec 32) (a : Binary32) :
    pfSVF W fn ux a = if ux.toNat < (0x80000000#32).toNat then pfVal W fn (pfRed a).1 (pfIdx (pfRed a).2)
      else -pfVal W fn (pfRed a).1 (pfIdx (pfRed a).2) := by
  cases fn
  · simp only [pfSVF]
  · exact absurd rfl hc
  · simp only [pfSVF]

/-- Whether `fn` is odd. -/
def PiFn.odd : PiFn → Bool
  | .cos => false
  | _ => true

/-- The path on `0 ≤ |x| < 2^24` off `cospi`'s tiny path. -/
def pfInMainF (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Ends32 :=
  if pfExactF fn (ExecFloat.Binary.abs x) then
    (pfSign fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (pfPos W fn [] (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
          (ExecFloat.Binary.abs x)),
      pfSign fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (pfPos W fn [] (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
          (ExecFloat.Binary.abs x)), ())
  else absTailF fn.odd ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
    (pfSVF W fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ExecFloat.Binary.abs x))

/-- The path on `|x| < 2^24`: `cospi`'s tiny path below `2^-14`, else `pfInMainF`. -/
def pfInSmallF (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Ends32 :=
  match fn with
  | .cos =>
    if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x38800000#32).toNat then cosTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    else pfInMainF W .cos ex x
  | fn => pfInMainF W fn ex x

/-- The whole interval function, with the exceptions `ex` (`(|x|, RD(f(|x|)))` as words). -/
def pfInF (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) : Ends32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x4b800000 : Binary32) then
      pfInSmallF W fn ex x
    else (pfBig fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)),
      pfBig fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)), ())
  else endsW 0x7fc00000#32 0x7fc00000#32

/-! ## The program -/

/-- `pfExactF` on `|x|`, in the context `[ax, ux, x]`. -/
def pfExactIR (fn : PiFn) : Exp [.u32, .u32, .f32] .bool :=
  .note (.rem "Is the reduction of |x| exact on a table entry (t = 0, index in the mask),") <|
  .note (.rem "that is, is |x| a multiple of 1/2 (1/4 for tanpi)?") <|
  .let_ "y" (.mul64 (.ext (.abs (v# 2))) (.f64 w128))
  (.let_ "kf" (.add64 (v# 0) (.f64 wC))
  (.let_ "t" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wC)))
    (.eq (.or (.and (.bits64 (v# 0)) (.word m63))
      (.zext (.and (.trunc (.bits64 (v# 1))) (.word (pfExMask fn))))) (.word 0#64))))

private theorem pfExactIR_eval (fn : PiFn) (ax ux : BitVec 32) (x : Binary32) :
    (pfExactIR fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      pfExactF fn (ExecFloat.Binary.abs x) := by
  simp only [pfExactIR, Exp.evalP, Env.get]
  unfold pfExactF pfRed pfIdx
  rfl

/-- `pfSVF` on `|x|`, in the context `[ax, ux, x]`. -/
def pfSVIR (W : CRWords) (fn : PiFn) : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem "v = the kernel value at |x|, signed as x for sinpi and tanpi: the reduction") <|
  .note (.rem "t = 128*|x| - K, then the tables and polynomials at K, t.") <|
  .let_ "y" (.mul64 (.ext (.abs (v# 2))) (.f64 w128))
  (.let_ "kf" (.add64 (v# 0) (.f64 wC))
  (.let_ "t" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wC)))
  (.let_ "i" (.trunc (.bits64 (v# 1)))
  (.let_ "v" (pfValIR W fn)
    (match fn with
     | .cos => v# 0
     | _ => .ite (.ult (v# 6) (.word 0x80000000#32)) (v# 0) (.neg64 (v# 0)))))))

private theorem pfSVIR_eval (W : CRWords) (fn : PiFn) (ax ux : BitVec 32) (x : Binary32) :
    (pfSVIR W fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      pfSVF W fn ux (ExecFloat.Binary.abs x) := by
  cases fn <;>
  · simp only [pfSVIR, Exp.evalP, Env.get, pfValIR_eval, decide_eq_true_eq]
    rfl

/-- `pfInMainF`, in the context `[ax, ux, x]`. -/
def pfInMainIR (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  .ite (pfExactIR fn)
    (.note (.rem "Exact point: both ends are the correctly rounded value (an IEEE zero or pole,") <|
      .note (.rem "or +-1).") <|
      .let_ "r" (pfSignIR fn (pfMainIR W fn)) (.tcons (v# 0) (.tcons (v# 0) .tnil)))
    (.note (.rem "\nOtherwise the ends of the cell around the kernel value.") <|
      .let_ "v" (pfSVIR W fn) (absTailIR fn.odd H ex))

/-- The CR path without exceptions, in the context `[ax, ux, x]`, as the model writes it. -/
private theorem pfSignMain_eval (W : CRWords) (fn : PiFn) (ax ux : BitVec 32) (x : Binary32) :
    (pfSignIR fn (pfMainIR W fn)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      pfSign fn ux (pfPos W fn [] ax (ExecFloat.Binary.abs x)) := by
  cases fn <;>
  · simp only [pfSignIR, Exp.evalP, Env.get, pfMainIR_eval]
    rfl

private theorem pfInMainIR_eval (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) :
    (pfInMainIR W fn ex H).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
          (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      pfInMainF W fn ex x := by
  simp only [pfInMainIR, Exp.evalP, Env.get, pfExactIR_eval, pfSignMain_eval, pfSVIR_eval,
    absTailIR_eval]
  rfl

/-- `pfInSmallF`, in the context `[ax, ux, x]`. -/
def pfInSmallIR (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  match fn with
  | .cos => .ite (.ult (v# 0) (.word 0x38800000#32))
      (.note (.rem "|x| < 2^-14: [1 - 2^-24, 1], and [1, 1] at zero.") cosTinyIR)
      (pfInMainIR W .cos ex H)
  | fn => pfInMainIR W fn ex H

private theorem pfInSmallIR_eval (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32))
    (H : ExHash) (x : Binary32) :
    (pfInSmallIR W fn ex H).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
          (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      pfInSmallF W fn ex x := by
  cases fn <;>
  · simp only [pfInSmallIR, pfInSmallF, Exp.evalP, Env.get, pfInMainIR_eval, cosTinyIR_eval,
      decide_eq_true_eq]

/-- The whole program, with the exceptions `ex` (by the hash `H` where it serves). -/
def pfInIR (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x4b800000))
        (pfInSmallIR W fn ex H)
        (.note (.rem "\n|x| >= 2^24, an even integer: both ends are the exact value.") <|
          .let_ "r" (pfBigIR fn) (.tcons (v# 0) (.tcons (v# 0) .tnil))))
      (.note (.rem "x is NaN or infinity: [NaN, NaN].") (endsWIR 0x7fc00000#32 0x7fc00000#32))))

/-- The interval function an instance names. -/
def pfInFn (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, pfInIR W fn ex H⟩

theorem pfInFn_run (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) :
    (pfInFn W fn ex name H).run x = ((pfInF W fn ex x).1, (pfInF W fn ex x).2.1) := by
  have e : (pfInIR W fn ex H).eval (.cons x .nil) = pfInF W fn ex x := by
    unfold Exp.eval pfInIR
    simp only [Exp.evalP, Env.get, pfInSmallIR_eval, decide_eq_true_eq]
    unfold pfInF endsW
    cases fn <;> rfl
  rw [Fn1I.run, show (pfInFn W fn ex name H).body = pfInIR W fn ex H from rfl, e]

end Mathri.Pi
