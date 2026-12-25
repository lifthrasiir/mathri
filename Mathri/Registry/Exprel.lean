/-
The registrations of the binary32 `exprel`, `log1mexp`, `log1pmx` and `sqrt1pm1` (docs/exprelf.md),
within one ulp in round-to-nearest with no axiom. No program has an FMA, so each serves the ladders
of both kinds of targets.
-/
module

public import Mathri.Registry.Base
public import Mathri.Exprel.Promise
public import Mathri.Exprel.F32.P0.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri

/-- The registrations. -/
def exprelEntries : Entries where
  fams := [
    { F := Exprel.exprelf
      ladder := [prog Exprel.ofExprelf Exprel.F32.P0.Inst.exprelf_p0]
      ladderNoFma := [prog Exprel.ofExprelf Exprel.F32.P0.Inst.exprelf_p0] },
    { F := Exprel.log1mexpf
      ladder := [prog Exprel.ofLog1mexpf Exprel.F32.P0.Inst.log1mexpf_p0]
      ladderNoFma := [prog Exprel.ofLog1mexpf Exprel.F32.P0.Inst.log1mexpf_p0] },
    { F := Exprel.log1pmxf
      ladder := [prog Exprel.ofLog1pmxf Exprel.F32.P0.Inst.log1pmxf_p0]
      ladderNoFma := [prog Exprel.ofLog1pmxf Exprel.F32.P0.Inst.log1pmxf_p0] },
    { F := Exprel.sqrt1pm1f
      ladder := [prog Exprel.ofSqrt1pm1f Exprel.F32.P0.Inst.sqrt1pm1f_p0]
      ladderNoFma := [prog Exprel.ofSqrt1pm1f Exprel.F32.P0.Inst.sqrt1pm1f_p0] }]

end Mathri.Registry
