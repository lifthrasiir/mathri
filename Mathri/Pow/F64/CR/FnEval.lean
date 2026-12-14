/-
The core of the correctly rounded binary64 `pow` computes its models (`Mathri.Pow.pcMagW`,
`pcMagFails`):

* `pcMagWIR_eval`: the program's word is `pcMagW`, around the accurate path's word `pcAcW`;
* `pcMagWIR_fails`: it fails exactly where `pcMagFails` says, around `pcAcFails`, for an accurate
  path's word program that never fails.

The part after `th`, `tl` (`pcBodyIR`) is checked on any values, so that the terms stay small.
-/
module

public import Mathri.Pow.F64.CR.Fn
import Mathri.F64.Abs
import Mathri.Pow.F64.P0.Spec

@[expose] public section

namespace Mathri.Pow

open Mathri.Log2 (l64KerN l64KerNIR l64KerNIR_eval l64KerN_main)
open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (E64Words e64Ker e64KerIR e64KerIR_eval)
open Mathri.Log2 (L64Words l64Ker l64KerIR l64KerIR_eval wMinN w1076 w1024 w2p52)

variable {nf : Bool}

/-! ## The program computes the models -/

section
variable (pool : Nat → Binary32)

/-- The accurate path's word program on `W` and the words `Y`, `E` of `wy`. -/
def pcAccF (acc : Exp [.u64, .u64, .u64] .u64) (W wy : BitVec 64) : BitVec 64 :=
  acc.evalP pool (.cons W (.cons ((wy &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
    (.cons (wy >>> 52) .nil)))

/-- The exact path's word on `ax`, `y`. -/
def pcExF (ex : Exp [.f64, .u64] .u64) (ax : BitVec 64) (y : Binary64) : BitVec 64 :=
  ex.evalP pool (.cons y (.cons ax .nil))

/-- The exact path's failures on `ax`, `y`. -/
def pcExFails (ex : Exp [.f64, .u64] .u64) (ax : BitVec 64) (y : Binary64) : Bool :=
  ex.failsP pool (.cons y (.cons ax .nil))

/-- The accurate path's model on `ax`, `y`. -/
def pcAcW (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64) (ax : BitVec 64)
    (y : Binary64) : BitVec 64 :=
  pcAccM (pcAccF pool acc) (pcExF pool ex) (pcWW ax) (word64 y) ax y

/-- The accurate path's failures on `ax`, `y`. -/
def pcAcFails (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64) (ax : BitVec 64)
    (y : Binary64) : Bool :=
  pcAccFails (pcAccF pool acc) (pcExFails pool ex) (pcWW ax) (word64 y) ax y

set_option maxRecDepth 100000 in
/-- `|x|` as the program computes it. -/
theorem ofBits_abs (x : Binary64) :
    (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat : Binary64) = ExecFloat.Binary.abs x := by
  rw [ax_toNatD, ← toNatBits_abs64, ExecFloat.Binary.ofNatBits_toNatBits]

set_option maxRecDepth 100000 in
/-- `log2|x|` from `x'` and `a`. -/
theorem pdLog_eq (L : L64Words) (ax : BitVec 64) : pdLog nf L ax = l64KerN nf L (pcX ax) (pcA ax) := by
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ofW64 ax)) = ax := word64_ofW64 ax
  unfold pdLog Mathri.Log2.l64Pre pcX pcA
  simp only [hw]
  by_cases hc : ax.toNat < wMinN.toNat
  · simp only [hc, ite_true, decide_true]
  · simp only [hc, ite_false, decide_false, Bool.false_eq_true]

set_option maxRecDepth 100000 in
private theorem pcBodyIR_eval (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64) (E : E64Words)
    (tl th ln hn l h x' a y : Binary64) (ax : BitVec 64) :
    (pcBodyIR nf acc ex E).evalP pool (.cons tl (.cons th (.cons ln (.cons hn (.cons l (.cons h
      (.cons x' (.cons a (.cons y (.cons ax .nil)))))))))) =
      pcBodyW nf E (pcAccM (pcAccF pool acc) (pcExF pool ex)
        (word64 x' ||| (if decide (ax.toNat < wMinN.toNat) then 0x8000000000000000#64 else 0#64))
        (word64 y) ax y) th tl := by
  unfold pcBodyW pcAccM pcW pcLo pcHi pcWid pdFl pcAccF pcExF
  simp only [pcBodyIR, pcFastIR, pcAccIR, pcAccBodyIR, pcWIR, Exp.evalP, Env.get,
    Env.pushT, List.reverseAux, pdEKIR_eval, ite_self, ofBits_abs, pdMAIR_eval]

set_option maxRecDepth 100000 in
private theorem pcCoreIR_eval (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64) (L : L64Words)
    (E : E64Words) (ax : BitVec 64) (y : Binary64) :
    (pcCoreIR nf acc ex L E).evalP pool (.cons y (.cons ax .nil)) =
      pcCoreW nf L E (pcAcW pool acc ex) ax y := by
  have hX : (if decide (ax.toNat < wMinN.toNat) = true then
      ExecFloat.Binary.ofNatBits ax.toNat * ExecFloat.Binary.ofNatBits w2p52
      else ExecFloat.Binary.ofNatBits ax.toNat : Binary64) = pcX ax := rfl
  have hA : (if decide (ax.toNat < wMinN.toNat) = true then ExecFloat.Binary.ofNatBits w1076
      else ExecFloat.Binary.ofNatBits w1024 : Binary64) = pcA ax := rfl
  simp only [pcCoreIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval, pdTPIR_eval]
  rw [pcBodyIR_eval, hX, hA]
  unfold pcCoreW pcTiny pdTl pdLn pcAcW pcWW
  unfold pdTh pdHn
  rw [pdLog_eq]

theorem pcMagWIR_eval (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64) (L : L64Words)
    (E : E64Words) (ax : BitVec 64) (y : Binary64) :
    (pcMagWIR nf acc ex L E).evalP pool (.cons y (.cons ax .nil)) =
      pcMagW nf L E (pcAcW pool acc ex) ax y := by
  simp only [pcMagWIR, Exp.evalP, Env.get, pcCoreIR_eval]
  rfl

set_option maxRecDepth 100000 in
private theorem pcBodyIR_fails {acc : Exp [.u64, .u64, .u64] .u64} (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (ex : Exp [.f64, .u64] .u64) (E : E64Words) (tl th ln hn l h x' a y : Binary64) (ax : BitVec 64) :
    (pcBodyIR nf acc ex E).failsP pool (.cons tl (.cons th (.cons ln (.cons hn (.cons l (.cons h
      (.cons x' (.cons a (.cons y (.cons ax .nil)))))))))) =
      pcBodyFails nf E (pcAccFails (pcAccF pool acc) (pcExFails pool ex)
        (word64 x' ||| (if decide (ax.toNat < wMinN.toNat) then 0x8000000000000000#64 else 0#64))
        (word64 y) ax y) th tl := by
  unfold pcBodyFails pcAccFails pcLo pcHi pcWid pdFl pcAccF pcExFails
  simp only [pcBodyIR, pcFastIR, pcAccIR, pcAccBodyIR, pcWIR, Exp.failsP, Exp.evalP, Env.get,
    Env.pushT, List.reverseAux, pdEKIR_eval, pdEKIR_nf, hacc, ite_self, ofBits_abs,
    Bool.false_or, Bool.or_false, pdMAIR_eval, pdMAIR_fails]

set_option maxRecDepth 100000 in
private theorem pcCoreIR_fails {acc : Exp [.u64, .u64, .u64] .u64} (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (ex : Exp [.f64, .u64] .u64) (L : L64Words) (E : E64Words) (ax : BitVec 64) (y : Binary64) :
    (pcCoreIR nf acc ex L E).failsP pool (.cons y (.cons ax .nil)) =
      pcCoreFails nf L E (pcAcFails pool acc ex) ax y := by
  have hX : (if decide (ax.toNat < wMinN.toNat) = true then
      ExecFloat.Binary.ofNatBits ax.toNat * ExecFloat.Binary.ofNatBits w2p52
      else ExecFloat.Binary.ofNatBits ax.toNat : Binary64) = pcX ax := rfl
  have hA : (if decide (ax.toNat < wMinN.toNat) = true then ExecFloat.Binary.ofNatBits w1076
      else ExecFloat.Binary.ofNatBits w1024 : Binary64) = pcA ax := rfl
  simp only [pcCoreIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    l64KerNIR_nf, Bool.false_or, Bool.or_false, pdTPIR_eval, pdTPIR_fails]
  rw [pcBodyIR_fails pool hacc, hX, hA]
  unfold pcCoreFails pcTiny pdTl pdLn pcAcFails pcWW
  unfold pdTh pdHn
  rw [pdLog_eq]
  simp only [ite_self, Bool.false_or]

theorem pcMagWIR_fails {acc : Exp [.u64, .u64, .u64] .u64} (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (ex : Exp [.f64, .u64] .u64) (L : L64Words) (E : E64Words) (ax : BitVec 64) (y : Binary64) :
    (pcMagWIR nf acc ex L E).failsP pool (.cons y (.cons ax .nil)) =
      pcMagFails nf L E (pcAcFails pool acc ex) ax y := by
  simp only [pcMagWIR, Exp.failsP, Exp.evalP, Env.get, pcCoreIR_fails pool hacc, Bool.false_or,
    Bool.or_false, ite_self]
  rfl

end

end Mathri.Pow
