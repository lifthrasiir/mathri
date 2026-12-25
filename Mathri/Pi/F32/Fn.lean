/-
The binary32 `sinpi`, `cospi` and `tanpi` as MathriIR programs, on the tables and the kernel of
`sinf_cr`:

    ux = bits(x); ax = ux & 0x7fffffff
    x not finite         → NaN
    |x| ≥ 2^24           → x is an even integer: sinpi, tanpi → ±0 (the sign of x); cospi → 1
    otherwise            → on a = |x|: the exact reduction t = 128·a - K (`pfRed`), the kernel at
                           K (sinpi), K + 64 (cospi) or their quotient (tanpi), rounded to binary32;
                           the exceptions on ax; then for sinpi and tanpi the sign bit of x.

At `a = n` the kernel gives `+0` (sinpi) and `±1` (cospi); at `a = n + ½` it gives `±1` (sinpi) and
`+0` (cospi), so tanpi divides `+0` by `±1` or `±1` by `+0`: the IEEE values (`Mathri.Pi.Spec`),
checked on the four table entries `0, 64, 128, 192` by evaluation (`pfZeroOK`).

Without exceptions each program is faithful with no axiom (`pfFn_faithful`); with the hard cases of
`Mathri.TMD.PifTMD` as exceptions it is correctly rounded (`pfFn_cr`).
-/
module

public import Mathri.Pi.F32.Err
public import Mathri.Tan.F32.Fn
public import Mathri.Cos.F32.CR.Fn

@[expose] public section

namespace Mathri.Pi

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.Cos Mathri.TMD Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The Lean model -/

/-- The positive path on `a = |x|`: the reduction, the value, the rounding, the exceptions. -/
def pfPos (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (ax : BitVec 32)
    (a : Binary32) : Binary32 :=
  crCosExF ex ax (rndF (pfVal W fn (pfRed a).1 (pfIdx (pfRed a).2)))

/-- The sign of `x` on the result, for the odd functions. -/
def pfSign : PiFn → BitVec 32 → Binary32 → Binary32
  | .cos, _, d => d
  | .sin, ux, d => ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits d) ^^^ (ux &&& 0x80000000#32)).toNat)
  | .tan, ux, d => ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits d) ^^^ (ux &&& 0x80000000#32)).toNat)

/-- The result on an even integer `|x| ≥ 2^24`. -/
def pfBig : PiFn → BitVec 32 → Binary32
  | .cos, _ => ExecFloat.Binary.ofNatBits 0x3f800000
  | .sin, ux => ExecFloat.Binary.ofNatBits (ux &&& 0x80000000#32).toNat
  | .tan, ux => ExecFloat.Binary.ofNatBits (ux &&& 0x80000000#32).toNat

/-- The whole function, with the exceptions `ex` (`(|x|, RN(f(|x|)))` as words). -/
def pfF (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x4b800000 : Binary32) then
      pfSign fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (pfPos W fn ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
          (ExecFloat.Binary.abs x))
    else pfBig fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The value, with the index at variable 0 and `t` at variable 1. -/
def pfValIR {Γ : List Ty} (W : CRWords) : PiFn → Exp (.u32 :: .f64 :: Γ) .f64
  | .sin => crKerIR W
  | .cos => .note (.rem "cos(pi*a) is the sine a quarter turn on: index + 64.") <|
      .let_ "t" (v# 1) (.let_ "ic" (.iadd (v# 1) (.word 64#32)) (crKerIR W))
  | .tan => tfQIR W

theorem pfValIR_eval {Γ : List Ty} (pool : Nat → Binary32) (W : CRWords) (fn : PiFn)
    (i : BitVec 32) (t : Binary64) (ρ : Env Γ) :
    (pfValIR W fn).evalP pool (.cons i (.cons t ρ)) = pfVal W fn t i := by
  cases fn <;> simp only [pfValIR, pfVal, Exp.evalP, Env.get, crKerIR_eval, tfQIR_eval]

/-- The positive path before the exceptions, in the context `[ax, ux, x]`. -/
def pfMainIR (W : CRWords) (fn : PiFn) : Exp [.u32, .u32, .f32] .f32 :=
  .note (.rem "Exact reduction of a = |x| in binary64: t = 128*a - K with K the nearest integer,") <|
  .note (.rem "|t| <= 1/2. K is in the low bits of kf = 128*a + C.") <|
  .let_ "y" (.mul64 (.ext (.abs (v# 2))) (.f64 w128))
  (.let_ "kf" (.add64 (v# 0) (.f64 wC))
  (.let_ "t" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wC)))
  (.let_ "i" (.trunc (.bits64 (v# 1)))
    (.note (.rem "The value at angle pi*(K + t)/128 from the sine/cosine tables (index K mod 256)") <|
      .note (.rem "and the polynomials in t, rounded once to binary32.") <|
    .rnd (pfValIR W fn)))))

theorem pfMainIR_eval (W : CRWords) (fn : PiFn) (ax ux : BitVec 32) (x : Binary32) :
    (pfMainIR W fn).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      rndF (pfVal W fn (pfRed (ExecFloat.Binary.abs x)).1 (pfIdx (pfRed (ExecFloat.Binary.abs x)).2)) := by
  simp only [pfMainIR, Exp.evalP, Env.get, pfValIR_eval]
  rfl

/-- The sign of `x` on `d`, in the context `[ax, ux, x]`. -/
def pfSignIR : PiFn → Exp [.u32, .u32, .f32] .f32 → Exp [.u32, .u32, .f32] .f32
  | .cos, d => d
  | .sin, d => .note (.rem "sinpi is odd: flip the sign for negative x.") <|
      .ofBits (.xor (.bits d) (.and (v# 1) (.word 0x80000000#32)))
  | .tan, d => .note (.rem "tanpi is odd: flip the sign for negative x.") <|
      .ofBits (.xor (.bits d) (.and (v# 1) (.word 0x80000000#32)))

/-- The result on an even integer, in the context `[ax, ux, x]`. -/
def pfBigIR : PiFn → Exp [.u32, .u32, .f32] .f32
  | .cos => .note (.rem "|x| >= 2^24 is an even integer: cospi(x) = 1.") (.f32 0x3f800000)
  | .sin => .note (.rem "|x| >= 2^24 is an even integer: sinpi(x) = +-0, with the sign of x.") <|
      .ofBits (.and (v# 1) (.word 0x80000000#32))
  | .tan => .note (.rem "|x| >= 2^24 is an even integer: tanpi(x) = +-0, with the sign of x.") <|
      .ofBits (.and (v# 1) (.word 0x80000000#32))

/-- The whole program, with the exceptions `ex` (by the hash `H` where it serves). -/
def pfIR (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x4b800000))
        (pfSignIR fn (crCosExIR ex H (pfMainIR W fn)))
        (pfBigIR fn))
      (.note (.rem "\nx is infinity or NaN: the result is NaN.") <|
        .flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

/-- The function an instance names. -/
def pfFn (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1 :=
  ⟨name, pfIR W fn ex H⟩

theorem pfFn_run (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) : (pfFn W fn ex name H).run x = pfF W fn ex x := by
  cases fn <;>
  · unfold pfFn Fn1.run Exp.eval pfIR
    simp only [pfSignIR, pfBigIR, Exp.evalP, Env.get, crCosExIR_eval, decide_eq_true_eq,
      pfMainIR_eval]
    unfold pfF pfPos pfSign pfBig
    rfl

end Mathri.Pi
