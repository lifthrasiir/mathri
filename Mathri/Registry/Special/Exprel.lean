/-
The registrations of `exprel`, `log1mexp`, `log1pmx` and `sqrt1pm1` (docs/exprel.md). In binary32
`log1mexp` is correctly rounded in every mode, the directed ones by its interval version (`dirs32`),
with a `_p0` program below it, and the others are within one ulp; in binary64 `sqrt1pm1` is within
`2^2` ulp, `exprel` and `log1mexp` within `2^3`, and their names start there (`minP`). Only `exprelf` (on the table of
`expm1f`) and `log1pmxf` have a program with FMA; the others serve the ladders of both kinds of targets.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Exprel.Promise
public import Mathri.Special.Exprel.F32.P0.Inst
public import Mathri.Special.Exprel.F32.P0.Any
public import Mathri.Special.Exprel.F32.P0.SqInst
public import Mathri.Special.Exprel.F32.P0.AnyLp
public import Mathri.Special.Exprel.F32.P0.FmaLp
public import Mathri.Special.Exprel.F32.P0.AnyEx
public import Mathri.Special.Exprel.F32.P0.TabEx
public import Mathri.Special.Exprel.F32.CR.Inst
public import Mathri.Special.Exprel.F32.IN.Inst
public import Mathri.Special.Exprel.F32.IN.AnyMode
public import Mathri.Special.Exprel.F64.Promise
public import Mathri.Special.Exprel.F64.Inst
public import Mathri.Special.Exprel.F64.AnyMode.NoFma
public import Mathri.Special.Exprel.F64.SqFast
public import Mathri.Special.Exprel.F64.AnyMode.Log1mexp

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- The registrations. -/
def exprelEntries : Entries where
  fams := [
    { F := Exprel.exprelf
      ladder := [prog Exprel.ofExprelf Exprel.F32.P0.TabEx.certified]
      ladderNoFma := [prog Exprel.ofExprelf Exprel.F32.P0.Inst.exprelf_p0]
      work := [prog Exprel.ofExprelf Exprel.F32.P0.TabEx.any]
      workNoFma := [prog Exprel.ofExprelf Exprel.F32.P0.AnyEx.certified] },
    { F := Exprel.log1mexpf
      ladder := [prog Exprel.ofLog1mexpf Exprel.F32.P0.Inst.log1mexpf_p0,
        prog Exprel.ofLog1mexpfCR Exprel.F32.CR.Inst.log1mexpf_cr]
      ladderNoFma := [prog Exprel.ofLog1mexpf Exprel.F32.P0.Inst.log1mexpf_p0,
        prog Exprel.ofLog1mexpfCR Exprel.F32.CR.Inst.log1mexpf_cr] },
    { F := Exprel.log1pmxf
      ladder := [prog Exprel.ofLog1pmxf Exprel.F32.P0.FmaLp.certified]
      ladderNoFma := [prog Exprel.ofLog1pmxf Exprel.F32.P0.AnyLp.certified] },
    { F := Exprel.sqrt1pm1f
      ladder := [rungAt (.p 0) (prog Exprel.ofSqrt1pm1f Exprel.F32.P0.SqInst.scalar)
        (prog Exprel.ofSqrt1pm1f Exprel.F32.P0.Inst.sqrt1pm1f_p0)]
      ladderNoFma := [rungAt (.p 0) (prog Exprel.ofSqrt1pm1f Exprel.F32.P0.SqInst.scalar)
        (prog Exprel.ofSqrt1pm1f Exprel.F32.P0.Inst.sqrt1pm1f_p0)]
      work := [prog Exprel.ofSqrt1pm1f Exprel.F32.P0.Any.certified,
        prog Exprel.ofSqrt1pm1f Exprel.F32.P0.SqInst.certified]
      workNoFma := [prog Exprel.ofSqrt1pm1f Exprel.F32.P0.Any.certified,
        prog Exprel.ofSqrt1pm1f Exprel.F32.P0.SqInst.certified] },
    { F := Exprel.exprel64
      ladder := [prog Exprel.ofExprel Exprel.F64.Inst.exprel_p3]
      ladderNoFma := [prog Exprel.ofExprel Exprel.F64.Inst.exprel_p3]
      minP := 3 },
    { F := Exprel.log1mexp64
      ladder := [prog Exprel.ofLog1mexp Exprel.F64.Inst.log1mexp_p3]
      ladderNoFma := [prog Exprel.ofLog1mexp Exprel.F64.Inst.log1mexp_p3]
      minP := 3 },
    { F := Exprel.sqrt1pm164
      ladder := [rungAt (.p 2) (prog Exprel.ofSqrt1pm1 Exprel.F64.SqFast.p2)
        (prog Exprel.ofSqrt1pm1 Exprel.F64.Inst.sqrt1pm1_p2)]
      ladderNoFma := [rungAt (.p 2) (prog Exprel.ofSqrt1pm1 Exprel.F64.SqFast.p2)
        (prog Exprel.ofSqrt1pm1 Exprel.F64.Inst.sqrt1pm1_p2)]
      minP := 2 }]
  -- what `mathri_sqrt1pm1_p2` and `mathri_log1mexp_p3` run outside round-to-nearest
  altModes64 := [Exprel.F64.AnyMode.p2, Exprel.F64.SqFast.alt, Exprel.F64.AnyMode.log1mexp]
  -- `mathri_log1pmxf_p0`, and what `mathri_exprelf_p0` and `mathri_sqrt1pm1f_p0` run outside round-to-nearest
  anyModes32 := [Exprel.F32.P0.TabEx.alt, Exprel.F32.P0.FmaLp.alt, Exprel.F32.P0.Any.alt,
    Exprel.F32.P0.SqInst.alt]
  altModes32 := [Exprel.F32.P0.TabEx.altP0, Exprel.F32.P0.Any.altP0, Exprel.F32.P0.SqInst.altP0]
  anyModes32NoFma := [Exprel.F32.P0.AnyEx.alt, Exprel.F32.P0.AnyLp.alt]
  altModes32NoFma := [Exprel.F32.P0.AnyEx.altP0]
  inFams := [⟨Exprel.log1mexpfIn, Exprel.ofLog1mexpfIn Exprel.F32.IN.Inst.log1mexpf_in⟩]
  -- what the interval versions try in the caller's mode outside round-to-nearest
  tryIns := [Exprel.F32.IN.AnyMode.log1mexpfTryFma]
  tryInsNoFma := [Exprel.F32.IN.AnyMode.log1mexpfTryNoFma]
  dirs32 := [
    ⟨"log1mexpf", .mk Exprel.log1mexp, fun v => v < 0, Exprel.log1mexpfIn,
      Exprel.ofLog1mexpfIn Exprel.F32.IN.Inst.log1mexpf_in,
      fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩]

end Mathri.Registry
