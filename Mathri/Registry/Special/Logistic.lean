/-
The registrations of `logistic`, `log1pexp` (softplus) and `logit` (docs/logistic.md): the binary32
functions are correctly rounded in every mode, the directed ones by the same program (`logisticf`) or by the
interval versions (`dirs32`), each with a program with FMA and one without.
The binary64 functions are within `2^2` ulp, and their names start there (`minP`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Logistic.Promise
public import Mathri.Special.Logistic.F32.CR.Inst
public import Mathri.Special.Logistic.F32.IN.Inst
public import Mathri.Special.Logistic.F32.IN.AnyMode
public import Mathri.Special.Logistic.F64.P2.Inst
public import Mathri.Special.Logistic.F64.P2.TabInst
public import Mathri.Special.Logistic.F64.AnyMode.NoFma
public import Mathri.Special.Logistic.F64.AnyMode.LogitInst
public import Mathri.Special.Logistic.F64.AnyMode.Log1pexp

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_logisticf_cr` in every mode, with FMA. -/
def logisticfModes : CRMode32 :=
  ⟨Logistic.logisticf, .mk Logistic.logistic, fun _ => True,
    Logistic.ofLogisticfCR Logistic.F32.CR.Inst.logisticf_cr, rfl,
    fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact Logistic.F32.CR.Inst.logisticf_isRound true m x hx,
    "Mathri.Special.Logistic.F32.CR.Inst.logisticf_isRound"⟩

/-- The same without FMA. -/
def logisticfModesNoFma : CRMode32 :=
  ⟨Logistic.logisticf, .mk Logistic.logistic, fun _ => True,
    Logistic.ofLogisticfCR Logistic.F32.CR.Inst.logisticf_crNoFma, rfl,
    fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact Logistic.F32.CR.Inst.logisticf_isRound false m x hx,
    "Mathri.Special.Logistic.F32.CR.Inst.logisticf_isRound"⟩

/-- The registrations. -/
def logisticEntries : Entries where
  -- what `mathri_logistic_p2`, `mathri_logit_p2` and `mathri_log1pexp_p2` run outside
  -- round-to-nearest
  altModes64 := [Logistic.F64.P2.TabInst.alt, Logistic.F64.AnyMode.lt2, Logistic.F64.AnyMode.log1pexpFma]
  altModes64NoFma := [Logistic.F64.AnyMode.p2, Logistic.F64.AnyMode.log1pexp]
  fams := [
    { F := Logistic.logisticf
      ladder := [prog Logistic.ofLogisticfCR Logistic.F32.CR.Inst.logisticf_cr]
      ladderNoFma := [prog Logistic.ofLogisticfCR Logistic.F32.CR.Inst.logisticf_crNoFma] },
    { F := Logistic.log1pexpf
      ladder := [prog Logistic.ofLog1pexpfCR Logistic.F32.CR.Inst.log1pexpf_cr]
      ladderNoFma := [prog Logistic.ofLog1pexpfCR Logistic.F32.CR.Inst.log1pexpf_crNoFma] },
    { F := Logistic.logitf
      ladder := [prog Logistic.ofLogitfCR Logistic.F32.CR.Inst.logitf_cr]
      ladderNoFma := [prog Logistic.ofLogitfCR Logistic.F32.CR.Inst.logitf_crNoFma] },
    { F := Logistic.logistic64
      ladder := [prog Logistic.ofLogistic Logistic.F64.P2.TabInst.logistic_p2]
      ladderNoFma := [prog Logistic.ofLogistic Logistic.F64.P2.Inst.logistic_p2]
      minP := 2 },
    { F := Logistic.log1pexp64
      ladder := [prog Logistic.ofLog1pexp Logistic.F64.P2.Inst.log1pexp_p2Fma]
      ladderNoFma := [prog Logistic.ofLog1pexp Logistic.F64.P2.Inst.log1pexp_p2]
      minP := 2 },
    { F := Logistic.logit64
      ladder := [prog Logistic.ofLogit Logistic.F64.P2.Inst.logit_p2]
      ladderNoFma := [prog Logistic.ofLogit Logistic.F64.P2.Inst.logit_p2]
      minP := 2 }]
  inFams := [
    ⟨Logistic.logisticfIn, Logistic.ofLogisticfIn Logistic.F32.IN.Inst.logisticf_in
        Logistic.F32.IN.Inst.logisticf_inNoFma⟩,
    ⟨Logistic.log1pexpfIn, Logistic.ofLog1pexpfIn Logistic.F32.IN.Inst.log1pexpf_in
        Logistic.F32.IN.Inst.log1pexpf_inNoFma⟩,
    ⟨Logistic.logitfIn, Logistic.ofLogitfIn Logistic.F32.IN.Inst.logitf_in
        Logistic.F32.IN.Inst.logitf_inNoFma⟩]
  crModes32 := [logisticfModes]
  crModes32NoFma := [logisticfModesNoFma]
  -- `mathri_logisticf_in` keeps the caller's mode
  anyModesIn := [Logistic.F32.IN.Inst.any, Logistic.F32.IN.Inst.anyNoFma]
  -- what the interval versions try in the caller's mode outside round-to-nearest
  tryIns := [Logistic.F32.IN.AnyMode.log1pexpfTryFma, Logistic.F32.IN.AnyMode.logitfTryFma]
  tryInsNoFma := [Logistic.F32.IN.AnyMode.log1pexpfTryNoFma, Logistic.F32.IN.AnyMode.logitfTryNoFma]
  dirs32 := [
    ⟨"log1pexpf", .mk Logistic.log1pexp, fun _ => True, Logistic.log1pexpfIn,
      Logistic.ofLog1pexpfIn Logistic.F32.IN.Inst.log1pexpf_in
        Logistic.F32.IN.Inst.log1pexpf_inNoFma,
      fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx trivial⟩,
    ⟨"logitf", .mk Logistic.logit, fun v => 0 < v ∧ v < 1, Logistic.logitfIn,
      Logistic.ofLogitfIn Logistic.F32.IN.Inst.logitf_in
        Logistic.F32.IN.Inst.logitf_inNoFma,
      fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩]

end Mathri.Registry
