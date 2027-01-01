/-
The double-double `q + ql ≈ (1 + a)/(1 - a)` of the binary64 `atanh`, every operation rounding in the caller's
mode `m` (`atmT`): `atanh_p0`'s reduction (`Mathri.Asinh.atanhT`).
-/
module

public import Mathri.Log.F64.AnyMode.Fn
public import Mathri.Asinh.F64.AtanhFn
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-! ## The Lean model -/

/-- `(1 + a)/(1 - a)` as `(q, ql)` in the mode `m`. -/
noncomputable def atmT (m : Mode) (a : Binary64) : Binary64 × Binary64 :=
  let nh := ExecFloat.Binary.add (d64 wOne64) a m
  let nl := ExecFloat.Binary.sub a (ExecFloat.Binary.sub nh (d64 wOne64) m) m
  let dh := ExecFloat.Binary.sub (d64 wOne64) a m
  let dl := ExecFloat.Binary.sub (ExecFloat.Binary.sub (d64 wOne64) dh m) a m
  let q := ExecFloat.Binary.div nh dh m
  let r := ExecFloat.Binary.fma (-q) dh nh m
  (q, ExecFloat.Binary.div (ExecFloat.Binary.fma (-q) dl (ExecFloat.Binary.add r nl m) m) dh m)

end Mathri.Asinh
