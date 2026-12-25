/-
The registrations of `exprel`, `log1mexp`, `log1pmx` and `sqrt1pm1` (docs/exprel.md). In binary32
`log1mexp` is correctly rounded in every mode, the directed ones by its interval version (`dirs32`),
with a `_p0` program below it, and the others are within one ulp; in binary64 `sqrt1pm1` is within
`2^2` ulp, `exprel` and `log1mexp` within `2^3`, and their names start there (`minP`). No program has
an FMA, so each serves the ladders of both kinds of targets.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Exprel.Promise
public import Mathri.Special.Exprel.F32.P0.Inst
public import Mathri.Special.Exprel.F32.CR.Inst
public import Mathri.Special.Exprel.F32.IN.Inst
public import Mathri.Special.Exprel.F64.Promise
public import Mathri.Special.Exprel.F64.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- The registrations. -/
def exprelEntries : Entries where
  fams := [
    { F := Exprel.exprelf
      ladder := [prog Exprel.ofExprelf Exprel.F32.P0.Inst.exprelf_p0]
      ladderNoFma := [prog Exprel.ofExprelf Exprel.F32.P0.Inst.exprelf_p0] },
    { F := Exprel.log1mexpf
      ladder := [prog Exprel.ofLog1mexpf Exprel.F32.P0.Inst.log1mexpf_p0,
        prog Exprel.ofLog1mexpfCR Exprel.F32.CR.Inst.log1mexpf_cr]
      ladderNoFma := [prog Exprel.ofLog1mexpf Exprel.F32.P0.Inst.log1mexpf_p0,
        prog Exprel.ofLog1mexpfCR Exprel.F32.CR.Inst.log1mexpf_cr] },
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
  inFams := [⟨Exprel.log1mexpfIn, Exprel.ofLog1mexpfIn Exprel.F32.IN.Inst.log1mexpf_in⟩]
  dirs32 := [
    ⟨"log1mexpf", .mk Exprel.log1mexp, fun v => v < 0, Exprel.log1mexpfIn,
      Exprel.ofLog1mexpfIn Exprel.F32.IN.Inst.log1mexpf_in,
      fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩]

end Mathri.Registry
