/-
The core of the interval binary64 powers computes its model: `pcMagInWIR_eval`, the program's word
is `pcMagInW` around the accurate path's word `pcAcInW`, and `pcInCallIR_ok`, so does its call;
`pcMagInWIR_fails`, `pcInCallIR_fok`: it fails where `pcMagInFails` says (the exact check).

The part after `th`, `tl` (`pcBodyInIR`) is checked on any values, and the exact check on any
program `ex` that computes it (`pxvIR_eval`, `pxvIR_fails`), so that the terms stay small: the
kernel would otherwise walk the exact check's program.
-/
module

public import Mathri.Pow.F64.IN.Fn
public import Mathri.Pow.F64.CR.Shell
import Mathri.Pow.F64.IN.ExactEval
import Mathri.F64.Abs
import Mathri.Pow.F64.P0.Spec

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (E64Words absF)
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval wMinN w1076 w1024 w2p52)

variable {nf : Bool}

section
variable (pool : Nat → Binary32) {ex : Exp [.f64, .u64, .u64] .u64}

/-- The accurate path's function computes `pcAcInM` around `acc`'s word. -/
theorem pcAccInBodyIR_eval (acc : Exp [.u64, .u64, .u64] .u64)
    (hexE : ∀ aw ax y, ex.evalP pool (.cons y (.cons ax (.cons aw .nil))) =
      if pxvOK ax y aw then aw else 0#64)
    (y : Binary64) (ax wy W : BitVec 64) :
    (pcAccInBodyIR nf acc ex).evalP pool (.cons y (.cons ax (.cons wy (.cons W .nil)))) =
      pcAcInM (pcAccF pool acc W wy) ax y := by
  simp only [pcAccInBodyIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, hexE]
  unfold pcAcInM pcAccF
  rfl

/-- The accurate path's function fails where `pcAcInMF` says, for an `acc` that never fails. -/
theorem pcAccInBodyIR_fails {acc : Exp [.u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (hexF : ∀ aw ax y, ex.failsP pool (.cons y (.cons ax (.cons aw .nil))) = !pxvOK ax y aw)
    (y : Binary64) (ax wy W : BitVec 64) :
    (pcAccInBodyIR nf acc ex).failsP pool (.cons y (.cons ax (.cons wy (.cons W .nil)))) =
      pcAcInMF (pcAccF pool acc W wy) ax y := by
  simp only [pcAccInBodyIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, hacc,
    hexF, Bool.false_or, Bool.or_false]
  unfold pcAcInMF pcAccF
  cases decide ((0x7fffffffffffffff#64).toNat < _) <;> rfl

/-- The call of the accurate path computes `pcAcInM` on its arguments' values. -/
private theorem pcAccInIR_eval (acc : Exp [.u64, .u64, .u64] .u64)
    (hexE : ∀ aw ax y, ex.evalP pool (.cons y (.cons ax (.cons aw .nil))) =
      if pxvOK ax y aw then aw else 0#64) {Γ : List Ty}
    (W wy ax : Exp Γ .u64) (y : Exp Γ .f64) (ρ : Env Γ) :
    (pcAccInIR nf acc ex W wy ax y).evalP pool ρ =
      pcAcInM (pcAccF pool acc (W.evalP pool ρ) (wy.evalP pool ρ)) (ax.evalP pool ρ)
        (y.evalP pool ρ) :=
  pcAccInBodyIR_eval pool acc hexE _ _ _ _

/-- The call of the accurate path fails where its arguments or `pcAcInMF` do. -/
private theorem pcAccInIR_fails {acc : Exp [.u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (hexF : ∀ aw ax y, ex.failsP pool (.cons y (.cons ax (.cons aw .nil))) = !pxvOK ax y aw)
    {Γ : List Ty}
    (W wy ax : Exp Γ .u64) (y : Exp Γ .f64) (ρ : Env Γ) :
    (pcAccInIR nf acc ex W wy ax y).failsP pool ρ =
      ((W.failsP pool ρ || (wy.failsP pool ρ || (ax.failsP pool ρ || y.failsP pool ρ))) ||
        pcAcInMF (pcAccF pool acc (W.evalP pool ρ) (wy.evalP pool ρ)) (ax.evalP pool ρ)
          (y.evalP pool ρ)) := by
  simp only [pcAccInIR, Exp.failsP, Exp.evalP, Env.pushT, List.reverseAux,
    pcAccInBodyIR_fails pool hacc hexF, Bool.or_false]

set_option maxRecDepth 100000 in
private theorem pcBodyInIR_eval (acc : Exp [.u64, .u64, .u64] .u64)
    (hexE : ∀ aw ax y, ex.evalP pool (.cons y (.cons ax (.cons aw .nil))) =
      if pxvOK ax y aw then aw else 0#64) (E : E64Words)
    (tl th ln hn l h x' a y : Binary64) (ax : BitVec 64) :
    (pcBodyInIR nf acc ex E).evalP pool (.cons tl (.cons th (.cons ln (.cons hn (.cons l (.cons h
      (.cons x' (.cons a (.cons y (.cons ax .nil)))))))))) =
      pcBodyInW nf E (pcAcInM (pcAccF pool acc
        (word64 x' ||| (if decide (ax.toNat < wMinN.toNat) then 0x8000000000000000#64 else 0#64))
        (word64 y)) ax y) th tl := by
  unfold pcBodyInW pcFastInW pcWid pdFl absF
  simp only [pcBodyInIR, pcFastInIR, pcAccInIR_eval pool acc hexE, pcWIR, Exp.evalP, Env.get,
    Env.pushT, List.reverseAux, pdEKIR_eval, ofBits_abs, pdMAIR_eval]

set_option maxRecDepth 100000 in
private theorem pcCoreInIR_eval (acc : Exp [.u64, .u64, .u64] .u64)
    (hexE : ∀ aw ax y, ex.evalP pool (.cons y (.cons ax (.cons aw .nil))) =
      if pxvOK ax y aw then aw else 0#64) (L : L64Words)
    (E : E64Words) (ax : BitVec 64) (y : Binary64) :
    (pcCoreInIR nf acc ex L E).evalP pool (.cons y (.cons ax .nil)) =
      pcCoreInW nf L E (pcAcInW pool acc) ax y := by
  have hX : (if decide (ax.toNat < wMinN.toNat) = true then
      ExecFloat.Binary.ofNatBits ax.toNat * ExecFloat.Binary.ofNatBits w2p52
      else ExecFloat.Binary.ofNatBits ax.toNat : Binary64) = pcX ax := rfl
  have hA : (if decide (ax.toNat < wMinN.toNat) = true then ExecFloat.Binary.ofNatBits w1076
      else ExecFloat.Binary.ofNatBits w1024 : Binary64) = pcA ax := rfl
  simp only [pcCoreInIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    pdTPIR_eval]
  have hW : (word64 (pcX ax) ||| (if decide (ax.toNat < wMinN.toNat) then 0x8000000000000000#64
      else 0#64)) = pcWW ax := rfl
  rw [pcBodyInIR_eval pool acc hexE, hX, hA, hW]
  unfold pcCoreInW pcTiny pdTl pdLn pcAcInW pcOneInW
  unfold pdTh pdHn
  rw [pdLog_eq]
  simp only [pcOneInIR, Exp.evalP, Env.get]

theorem pcMagInWIR_eval (acc : Exp [.u64, .u64, .u64] .u64)
    (hexE : ∀ aw ax y, ex.evalP pool (.cons y (.cons ax (.cons aw .nil))) =
      if pxvOK ax y aw then aw else 0#64) (L : L64Words)
    (E : E64Words) (ax : BitVec 64) (y : Binary64) :
    (pcMagInWIR nf acc ex L E).evalP pool (.cons y (.cons ax .nil)) =
      pcMagInW nf L E (pcAcInW pool acc) ax y := by
  simp only [pcMagInWIR, Exp.evalP, Env.get, pcCoreInIR_eval pool acc hexE]
  rfl

set_option maxRecDepth 100000 in
private theorem pcBodyInIR_fails {acc : Exp [.u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (hexF : ∀ aw ax y, ex.failsP pool (.cons y (.cons ax (.cons aw .nil))) = !pxvOK ax y aw)
    (E : E64Words) (tl th ln hn l h x' a y : Binary64) (ax : BitVec 64) :
    (pcBodyInIR nf acc ex E).failsP pool (.cons tl (.cons th (.cons ln (.cons hn (.cons l (.cons h
      (.cons x' (.cons a (.cons y (.cons ax .nil)))))))))) =
      pcBodyInFails nf E (pcAcInMF (pcAccF pool acc
        (word64 x' ||| (if decide (ax.toNat < wMinN.toNat) then 0x8000000000000000#64 else 0#64))
        (word64 y)) ax y) th tl := by
  unfold pcBodyInFails pcWid pdFl absF
  simp only [pcBodyInIR, pcFastInIR, pcAccInIR_fails pool hacc hexF, pcWIR,
    Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, pdEKIR_eval, pdEKIR_nf, ite_self,
    Bool.or_false, ofBits_abs, Bool.false_or, pdMAIR_eval, pdMAIR_fails]

set_option maxRecDepth 100000 in
private theorem pcCoreInIR_fails {acc : Exp [.u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (hexF : ∀ aw ax y, ex.failsP pool (.cons y (.cons ax (.cons aw .nil))) = !pxvOK ax y aw)
    (L : L64Words) (E : E64Words) (ax : BitVec 64) (y : Binary64) :
    (pcCoreInIR nf acc ex L E).failsP pool (.cons y (.cons ax .nil)) =
      pcCoreInFails nf L E (pcAcInFails pool acc) ax y := by
  have hX : (if decide (ax.toNat < wMinN.toNat) = true then
      ExecFloat.Binary.ofNatBits ax.toNat * ExecFloat.Binary.ofNatBits w2p52
      else ExecFloat.Binary.ofNatBits ax.toNat : Binary64) = pcX ax := rfl
  have hA : (if decide (ax.toNat < wMinN.toNat) = true then ExecFloat.Binary.ofNatBits w1076
      else ExecFloat.Binary.ofNatBits w1024 : Binary64) = pcA ax := rfl
  simp only [pcCoreInIR, pcOneInIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    l64KerNIR_eval, l64KerNIR_nf, Bool.false_or, Bool.or_false, pdTPIR_eval, pdTPIR_fails,
    ite_self]
  have hW : (word64 (pcX ax) ||| (if decide (ax.toNat < wMinN.toNat) then 0x8000000000000000#64
      else 0#64)) = pcWW ax := rfl
  rw [pcBodyInIR_fails pool hacc hexF, hX, hA, hW]
  unfold pcCoreInFails pcTiny pdTl pdLn pcAcInFails
  unfold pdTh pdHn
  rw [pdLog_eq]

/-- **The core fails where `pcMagInFails` says**, for an accurate path's word program that never
fails. -/
theorem pcMagInWIR_fails {acc : Exp [.u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (hexF : ∀ aw ax y, ex.failsP pool (.cons y (.cons ax (.cons aw .nil))) = !pxvOK ax y aw)
    (L : L64Words) (E : E64Words) (ax : BitVec 64) (y : Binary64) :
    (pcMagInWIR nf acc ex L E).failsP pool (.cons y (.cons ax .nil)) =
      pcMagInFails nf L E (pcAcInFails pool acc) ax y := by
  simp only [pcMagInWIR, Exp.failsP, Exp.evalP, Env.get, pcCoreInIR_fails pool hacc hexF,
    Bool.false_or, Bool.or_false, ite_self]
  rfl

end

/-- The core's call fails where `pcMagInFails` says. -/
theorem pcInCallIR_fok (name : String) {acc : Exp [.u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false) (L : L64Words)
    (E : E64Words) :
    PdMagFOK (fun ax y => pcInCallIR nf name acc L E ax y)
      (pcMagInFails nf L E (pcAcInFails (fun w => ExecFloat.Binary.ofNatBits w) acc)) := by
  intro Γ' ax y ρ
  unfold pcInCallIR
  rw [pdCall_fails, pcMagInWIR_fails _ hacc (fun aw ax y => pxvIR_fails _ ax y aw)]

/-- The core's call computes `pcMagInW`. -/
theorem pcInCallIR_ok (name : String) (acc : Exp [.u64, .u64, .u64] .u64)
    (L : L64Words) (E : E64Words) :
    PdMagOK (fun ax y => pcInCallIR nf name acc L E ax y)
      (pcMagInW nf L E (pcAcInW (fun w => ExecFloat.Binary.ofNatBits w) acc)) := by
  intro Γ' ax y ρ
  unfold pcInCallIR
  rw [pdCall_eval, pcMagInWIR_eval _ _ (fun aw ax y => pxvIR_eval _ ax y aw)]

end Mathri.Pow
