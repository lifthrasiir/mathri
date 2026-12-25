/-
The registrations of `exprel`, `log1mexp`, `log1pmx` and `sqrt1pm1` (docs/exprel.md), in
round-to-nearest with no axiom: the binary32 functions within one ulp, the binary64 `sqrt1pm1` within
`2^2` ulp, `exprel` and `log1mexp` within `2^3`. No program has an FMA, so each serves the ladders
of both kinds of targets.
-/
module

public import Mathri.Registry.Base
public import Mathri.Exprel.Promise
public import Mathri.Exprel.F32.P0.Inst
public import Mathri.Exprel.F64.Promise
public import Mathri.Exprel.F64.Inst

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
      ladderNoFma := [prog Exprel.ofSqrt1pm1f Exprel.F32.P0.Inst.sqrt1pm1f_p0] },
    { F := Exprel.exprel64
      ladder := [prog Exprel.ofExprel Exprel.F64.Inst.exprel_p3]
      ladderNoFma := [prog Exprel.ofExprel Exprel.F64.Inst.exprel_p3]
      minP := 3 },
    { F := Exprel.log1mexp64
      ladder := [prog Exprel.ofLog1mexp Exprel.F64.Inst.log1mexp_p3]
      ladderNoFma := [prog Exprel.ofLog1mexp Exprel.F64.Inst.log1mexp_p3]
      minP := 3 },
    { F := Exprel.sqrt1pm164
      ladder := [prog Exprel.ofSqrt1pm1 Exprel.F64.Inst.sqrt1pm1_p2]
      ladderNoFma := [prog Exprel.ofSqrt1pm1 Exprel.F64.Inst.sqrt1pm1_p2]
      minP := 2 }]

end Mathri.Registry
