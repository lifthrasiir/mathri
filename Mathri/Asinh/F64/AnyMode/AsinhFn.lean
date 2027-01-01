/-
The double-double `th + tl ≈ a + √(1 + a²)` of the binary64 `asinh`, every operation rounding in the caller's
mode `m` (`asmT`): `asinh_p0`'s reduction (`Mathri.Asinh.asinhT`). The programs without FMA compute its values
with exact products (`Mathri.Asinh.F64.AnyMode.NoFma.Args`).
-/
module

public import Mathri.Log.F64.AnyMode.Fn
public import Mathri.Asinh.F64.Red
public import Mathri.Asinh.F64.Kernel
public import Mathri.IR.Mode64
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-! ## The Lean model -/

/-- `1 + p` as `(sh, sl)` in the mode `m`, by Fast2Sum with the larger term first. -/
noncomputable def asmOne (m : Mode) (p : Binary64) : Binary64 × Binary64 :=
  let bg := if p < d64 wOne64 then d64 wOne64 else p
  let sm := if p < d64 wOne64 then p else d64 wOne64
  let sh := ExecFloat.Binary.add bg sm m
  (sh, ExecFloat.Binary.sub sm (ExecFloat.Binary.sub sh bg m) m)

/-- `a + √(1 + a²)` as `(th, tl)` in the mode `m`. -/
noncomputable def asmT (m : Mode) (a : Binary64) : Binary64 × Binary64 :=
  let a2h := ExecFloat.Binary.mul a a m
  let a2l := ExecFloat.Binary.fma a a (-a2h) m
  let s := asmOne m a2h
  let r := ExecFloat.Binary.sqrt s.1 m
  let rl := ExecFloat.Binary.div
    (ExecFloat.Binary.add (ExecFloat.Binary.fma (-r) r s.1 m) (ExecFloat.Binary.add s.2 a2l m) m)
    (ExecFloat.Binary.add r r m) m
  let th := ExecFloat.Binary.add r a m
  (th, ExecFloat.Binary.add (ExecFloat.Binary.sub a (ExecFloat.Binary.sub th r m) m) rl m)

end Mathri.Asinh
