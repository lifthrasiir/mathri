/-
The core of the interval binary64 powers computes its model: `pcMagInWIR_eval`, the program's word
is `pcMagInW` around the accurate path's word `pcAcInW`, and `pcInCallIR_ok`, so does its call.

The part after `th`, `tl` (`pcBodyInIR`) is checked on any values, so that the terms stay small.
-/
module

public import Mathri.Pow.F64.IN.Fn
public import Mathri.Pow.F64.CR.Shell
import Mathri.F64.Abs
import Mathri.Pow.F64.P0.Spec

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (E64Words absF)
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval wMinN w1076 w1024 w2p52)

variable {nf : Bool}

section
variable (pool : Nat → Binary32)

set_option maxRecDepth 100000 in
private theorem pcBodyInIR_eval (acc : Exp [.u64, .u64, .u64] .u64) (E : E64Words)
    (tl th ln hn l h x' a y : Binary64) (ax : BitVec 64) :
    (pcBodyInIR nf acc E).evalP pool (.cons tl (.cons th (.cons ln (.cons hn (.cons l (.cons h
      (.cons x' (.cons a (.cons y (.cons ax .nil)))))))))) =
      pcBodyInW nf E (pcAccF pool acc
        (word64 x' ||| (if decide (ax.toNat < wMinN.toNat) then 0x8000000000000000#64 else 0#64))
        (word64 y)) th tl := by
  unfold pcBodyInW pcFastInW pcWid pdFl pcAccF absF
  simp only [pcBodyInIR, pcFastInIR, pcAccInIR, pcWIR, Exp.evalP, Env.get,
    Env.pushT, List.reverseAux, pdEKIR_eval, ofBits_abs, pdMAIR_eval]

set_option maxRecDepth 100000 in
private theorem pcCoreInIR_eval (acc : Exp [.u64, .u64, .u64] .u64) (L : L64Words)
    (E : E64Words) (ax : BitVec 64) (y : Binary64) :
    (pcCoreInIR nf acc L E).evalP pool (.cons y (.cons ax .nil)) =
      pcCoreInW nf L E (pcAcInW pool acc) ax y := by
  have hX : (if decide (ax.toNat < wMinN.toNat) = true then
      ExecFloat.Binary.ofNatBits ax.toNat * ExecFloat.Binary.ofNatBits w2p52
      else ExecFloat.Binary.ofNatBits ax.toNat : Binary64) = pcX ax := rfl
  have hA : (if decide (ax.toNat < wMinN.toNat) = true then ExecFloat.Binary.ofNatBits w1076
      else ExecFloat.Binary.ofNatBits w1024 : Binary64) = pcA ax := rfl
  simp only [pcCoreInIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval, pdTPIR_eval]
  rw [pcBodyInIR_eval, hX, hA]
  unfold pcCoreInW pcTiny pdTl pdLn pcAcInW pcWW pcOneInW
  unfold pdTh pdHn
  rw [pdLog_eq]
  simp only [pcOneInIR, Exp.evalP, Env.get]

theorem pcMagInWIR_eval (acc : Exp [.u64, .u64, .u64] .u64) (L : L64Words)
    (E : E64Words) (ax : BitVec 64) (y : Binary64) :
    (pcMagInWIR nf acc L E).evalP pool (.cons y (.cons ax .nil)) =
      pcMagInW nf L E (pcAcInW pool acc) ax y := by
  simp only [pcMagInWIR, Exp.evalP, Env.get, pcCoreInIR_eval]
  rfl

set_option maxRecDepth 100000 in
private theorem pcBodyInIR_nf {acc : Exp [.u64, .u64, .u64] .u64} (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (E : E64Words) (tl th ln hn l h x' a y : Binary64) (ax : BitVec 64) :
    (pcBodyInIR nf acc E).failsP pool (.cons tl (.cons th (.cons ln (.cons hn (.cons l (.cons h
      (.cons x' (.cons a (.cons y (.cons ax .nil)))))))))) = false := by
  simp only [pcBodyInIR, pcFastInIR, pcAccInIR, pcWIR, Exp.failsP, Exp.evalP, Env.get,
    Env.pushT, List.reverseAux, pdEKIR_eval, pdEKIR_nf, hacc, ite_self, Bool.or_false,
    pdMAIR_eval, pdMAIR_fails]

set_option maxRecDepth 100000 in
/-- **The core never fails**, for an accurate path that never does. -/
theorem pcMagInWIR_nf {acc : Exp [.u64, .u64, .u64] .u64} (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (L : L64Words) (E : E64Words) (ax : BitVec 64) (y : Binary64) :
    (pcMagInWIR nf acc L E).failsP pool (.cons y (.cons ax .nil)) = false := by
  simp only [pcMagInWIR, pcCoreInIR, pcOneInIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT,
    List.reverseAux, l64KerNIR_eval, l64KerNIR_nf, Bool.or_false, pdTPIR_eval,
    pdTPIR_fails, pcBodyInIR_nf pool hacc, ite_self]

end

/-- The core's call never fails. -/
theorem pcInCallIR_fok (name : String) {acc : Exp [.u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false) (L : L64Words)
    (E : E64Words) :
    PdMagFOK (fun ax y => pcInCallIR nf name acc L E ax y) (fun _ _ => false) := by
  intro Γ' ax y ρ
  unfold pcInCallIR
  rw [pdCall_fails, pcMagInWIR_nf _ hacc, Bool.or_false]

/-- The core's call computes `pcMagInW`. -/
theorem pcInCallIR_ok (name : String) (acc : Exp [.u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words) :
    PdMagOK (fun ax y => pcInCallIR nf name acc L E ax y)
      (pcMagInW nf L E (pcAcInW (fun w => ExecFloat.Binary.ofNatBits w) acc)) := by
  intro Γ' ax y ρ
  unfold pcInCallIR
  rw [pdCall_eval, pcMagInWIR_eval]

end Mathri.Pow
