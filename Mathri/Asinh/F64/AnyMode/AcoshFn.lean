/-
The double-double `th + tl ≈ x + √(x² - 1)` of the binary64 `acosh`, every operation rounding in the caller's
mode `m` (`acmT`): `acosh_p0`'s reduction (`Mathri.Asinh.acoshT`). The programs without FMA compute its values
with exact products (`Mathri.Asinh.F64.AnyMode.NoFma.Args`).
-/
module

public import Mathri.Log.F64.AnyMode.Fn
public import Mathri.Asinh.F64.AcoshRed
public import Mathri.Asinh.F64.Fn
public import Mathri.Asinh.F64.Kernel
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-! ## The Lean model -/

/-- `p + v` as `(sh, sl)` in the mode `m`, by Fast2Sum with the larger term first. -/
noncomputable def acmTwo (m : Mode) (p v : Binary64) : Binary64 × Binary64 :=
  let bg := if p < v then v else p
  let sm := if p < v then p else v
  let sh := ExecFloat.Binary.add bg sm m
  (sh, ExecFloat.Binary.sub sm (ExecFloat.Binary.sub sh bg m) m)

/-- `√(x² - 1)` as `(r, rl)` in the mode `m`. -/
noncomputable def acmR (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let u := ExecFloat.Binary.sub x (d64 wOne64) m
  let a2h := ExecFloat.Binary.mul u u m
  let a2l := ExecFloat.Binary.fma u u (-a2h) m
  let s := acmTwo m a2h (ExecFloat.Binary.add u u m)
  let r := ExecFloat.Binary.sqrt s.1 m
  (r, ExecFloat.Binary.div
    (ExecFloat.Binary.add (ExecFloat.Binary.fma (-r) r s.1 m) (ExecFloat.Binary.add s.2 a2l m) m)
    (ExecFloat.Binary.add r r m) m)

/-- `x + √(x² - 1)` as `(th, tl)` in the mode `m`. -/
noncomputable def acmT (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let th := ExecFloat.Binary.add x (acmR m x).1 m
  (th, ExecFloat.Binary.add (ExecFloat.Binary.sub (acmR m x).1 (ExecFloat.Binary.sub th x m) m)
    (acmR m x).2 m)

end Mathri.Asinh
