/-
The interval functions of a floating-point argument and a 64-bit integer, `(x, n) ↦ (lo, hi)`: the
shape of `pownf_in` and `pown_in`. As for `Mathri.IR.Fn2N`, the body sees the integer's word as
`v# 0` and `x` as `v# 1`; C passes it as a `long long`.
-/
module

public import Mathri.IR

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

/-- A function of a binary32 and an integer returning a pair of binary32, `(lo, hi)`. -/
structure Fn2NI where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.u64, .f32] (.tup [.f32, .f32])

/-- Run a binary32 interval function of an integer: `(lo, hi)`. -/
def Fn2NI.run (f : Fn2NI) (x : Binary32) (n : BitVec 64) : Binary32 × Binary32 :=
  let r := f.body.eval (.cons n (.cons x .nil))
  (r.1, r.2.1)

/-- A function of a binary64 and an integer returning a pair of binary64, `(lo, hi)`. -/
structure Fn2NDI where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.u64, .f64] (.tup [.f64, .f64])

/-- Run a binary64 interval function of an integer: `(lo, hi)`. -/
def Fn2NDI.run (f : Fn2NDI) (x : Binary64) (n : BitVec 64) : Binary64 × Binary64 :=
  let r := f.body.eval (.cons n (.cons x .nil))
  (r.1, r.2.1)

/-- Whether a run of a binary64 interval function of an integer fails. -/
def Fn2NDI.fails (f : Fn2NDI) (x : Binary64) (n : BitVec 64) : Bool :=
  f.body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))

end Mathri.IR
