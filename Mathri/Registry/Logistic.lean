/-
The registrations of `logistic`, `log1pexp` (softplus) and `logit` (docs/logistic.md): the binary32
functions are correctly rounded in every mode, the directed ones by the interval versions
(`dirs32`). No program has an FMA, so each serves the ladders of both kinds of targets.

`logistic64Fams` has the binary64 functions, within `2^2` ulp. They are not in `logisticEntries`:
`mathri-emit` asks every family for a `_p0`, which these do not have.
-/
module

public import Mathri.Registry.Base
public import Mathri.Logistic.Promise
public import Mathri.Logistic.F32.CR.Inst
public import Mathri.Logistic.F32.IN.Inst
public import Mathri.Logistic.F64.P2.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri

/-- The registrations. -/
def logisticEntries : Entries where
  fams := [
    { F := Logistic.logisticf
      ladder := [prog Logistic.ofLogisticfCR Logistic.F32.CR.Inst.logisticf_cr]
      ladderNoFma := [prog Logistic.ofLogisticfCR Logistic.F32.CR.Inst.logisticf_cr] },
    { F := Logistic.log1pexpf
      ladder := [prog Logistic.ofLog1pexpfCR Logistic.F32.CR.Inst.log1pexpf_cr]
      ladderNoFma := [prog Logistic.ofLog1pexpfCR Logistic.F32.CR.Inst.log1pexpf_cr] },
    { F := Logistic.logitf
      ladder := [prog Logistic.ofLogitfCR Logistic.F32.CR.Inst.logitf_cr]
      ladderNoFma := [prog Logistic.ofLogitfCR Logistic.F32.CR.Inst.logitf_cr] }]
  inFams := [
    ⟨Logistic.logisticfIn, Logistic.ofLogisticfIn Logistic.F32.IN.Inst.logisticf_in⟩,
    ⟨Logistic.log1pexpfIn, Logistic.ofLog1pexpfIn Logistic.F32.IN.Inst.log1pexpf_in⟩,
    ⟨Logistic.logitfIn, Logistic.ofLogitfIn Logistic.F32.IN.Inst.logitf_in⟩]
  dirs32 := [
    ⟨"logisticf", .mk Logistic.logistic, fun _ => True, Logistic.logisticfIn,
      Logistic.ofLogisticfIn Logistic.F32.IN.Inst.logisticf_in,
      fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx trivial⟩,
    ⟨"log1pexpf", .mk Logistic.log1pexp, fun _ => True, Logistic.log1pexpfIn,
      Logistic.ofLog1pexpfIn Logistic.F32.IN.Inst.log1pexpf_in,
      fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx trivial⟩,
    ⟨"logitf", .mk Logistic.logit, fun v => 0 < v ∧ v < 1, Logistic.logitfIn,
      Logistic.ofLogitfIn Logistic.F32.IN.Inst.logitf_in,
      fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩]

/-- The binary64 families, for a printer that takes a family without a `_p0`. -/
def logistic64Fams : List Fam := [
  { F := Logistic.logistic64
    ladder := [prog Logistic.ofLogistic Logistic.F64.P2.Inst.logistic_p2]
    ladderNoFma := [prog Logistic.ofLogistic Logistic.F64.P2.Inst.logistic_p2] },
  { F := Logistic.log1pexp64
    ladder := [prog Logistic.ofLog1pexp Logistic.F64.P2.Inst.log1pexp_p2]
    ladderNoFma := [prog Logistic.ofLog1pexp Logistic.F64.P2.Inst.log1pexp_p2] },
  { F := Logistic.logit64
    ladder := [prog Logistic.ofLogit Logistic.F64.P2.Inst.logit_p2]
    ladderNoFma := [prog Logistic.ofLogit Logistic.F64.P2.Inst.logit_p2] }]

end Mathri.Registry
