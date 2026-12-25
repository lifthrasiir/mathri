/-
The binary64 `tgamma` as a MathriIR program, round-to-nearest, `tgIR`: the shell, ISO C Annex F
(F.10.5.4) on the special inputs, `RN(1/x)` below `2^-56`, around the paths of `FnMid` and `FnEnds`,
each a C function of its own.
-/
module

public import Mathri.Tgamma.F64.FnEnds

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Pow (pdTP pdTPIR pdTPIR_eval pdMA pdMAIR pdMAIR_eval yNotIntD yNotIntDIR
  yNotIntDIR_eval)
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval w1024)
open Mathri.Exp2 (E64Words)
open Mathri.Erf (erfTab hornerTIR hornerTIR_evalM)

/-! ## The shell -/

/-- `±∞` with the sign of the word `b`. -/
noncomputable def tgInf (b : BitVec 64) : Binary64 :=
  ofW64 (0x7ff0000000000000#64 ||| (b &&& 0x8000000000000000#64))

/-- The quiet NaN. -/
noncomputable def tgNaN : Binary64 := ofW64 0x7ff8000000000000#64

/-- **The binary64 `tgamma`** on the middle path `mid` (`2^-56 ≤ |x| < 8.5`), as its program
(`tgIRm`) computes it. -/
noncomputable def tgWm (mid : Binary64 → Binary64) (nf : Bool) (L : L64Words) (E : E64Words)
    (x : Binary64) : Binary64 :=
  if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c70000000000000#64).toNat) then
    (if decide (word64 x &&& 0x7fffffffffffffff#64 = 0#64) then tgInf (word64 x)
    else if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < (0x0004000000000001#64).toNat)
      then tgInf (word64 x)
    else f64w wOne64 / x)
  else if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat) then
    (if decide (ofW64 (word64 x &&& 0x7fffffffffffffff#64) < f64w w85) then
      (if decide ((word64 x).toNat < (0x8000000000000000#64).toNat) then mid x
      else if yNotIntD (word64 x &&& 0x7fffffffffffffff#64) then mid x
      else tgNaN)
    else if decide ((word64 x).toNat < (0x8000000000000000#64).toNat) then
      (if decide (x < f64w w172) then ofW64 (tgPosW nf L E x)
      else ofW64 0x7ff0000000000000#64)
    else if yNotIntD (word64 x &&& 0x7fffffffffffffff#64) then ofW64 (tgNegW nf L E x)
    else tgNaN)
  else if decide (word64 x = 0xfff0000000000000#64) then tgNaN
  else x + x

/-- **The binary64 `tgamma_p0`**, as its program (`tgIR`) computes it. -/
noncomputable def tgW (nf : Bool) (L : L64Words) (E : E64Words) (x : Binary64) : Binary64 :=
  tgWm (tgMid nf) nf L E x

/-- The program, context `[x]`: the C functions `mname` (the middle path, the program `midIR`),
`ename` (the power of two), `pname` and `qname` (Stirling's series, the reflection), and those of
`out`, if given, for the parts of these two (`tgPosIR`, `tgNegIR`). -/
def tgIRm (midIR : Exp [.f64] .f64) (nf : Bool) (L : L64Words) (E : E64Words)
    (mname ename pname qname : String) (out : String → Option String := fun _ => none) :
    Exp [.f64] .f64 :=
  -- [b, x]; [a, b, x]
  .note (.rem "b = bits of x, a = bits of |x|. |x| < 2^-56: Gamma(x) = 1/x. Then the middle path") <|
  .note (.rem "below 8.5, Stirling above, the reflection for x <= -8.5.") <|
  .let_ "b" (.bits64 (v# 0)) <|
  .let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x3c70000000000000#64))
    (.ite (.eq (v# 0) (.word 0#64))
      (.flag .divByZero (.f64 0)
        (.ofBits64 (.or (.word 0x7ff0000000000000#64) (.and (v# 1) (.word 0x8000000000000000#64)))))
      (.ite (.ult (v# 0) (.word 0x0004000000000001#64))
        (.flag .overflow (.f64 0x7fe0000000000000)
          (.ofBits64 (.or (.word 0x7ff0000000000000#64)
            (.and (v# 1) (.word 0x8000000000000000#64)))))
        (.div64 (.f64 wOne64) (v# 2))))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.lt64 (.ofBits64 (v# 0)) (.f64 w85))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
        (.call (ps := [.f64]) (params := ["x"]) mname .dontCare midIR (.tcons (v# 2) .tnil))
        (.ite (yNotIntDIR (v# 0))
          (.call (ps := [.f64]) (params := ["x"]) mname .dontCare midIR (.tcons (v# 2) .tnil))
          (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))
    (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
      (.ite (.lt64 (v# 2) (.f64 w172))
        (.ofBits64 (.call (ps := [.f64]) (params := ["x"]) pname .dontCare (tgPosIR nf L E ename out)
          (.tcons (v# 2) .tnil)))
        (.flag .overflow (.f64 0x7fe0000000000000) (.ofBits64 (.word 0x7ff0000000000000#64))))
      (.ite (yNotIntDIR (v# 0))
        (.ofBits64 (.call (ps := [.f64]) (params := ["x"]) qname .dontCare (tgNegIR nf L E ename out)
          (.tcons (v# 2) .tnil)))
        (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))
    (.ite (.eq (v# 1) (.word 0xfff0000000000000#64))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))
      (.add64 (v# 2) (v# 2))))

/-- The program on the middle path `tgMidIR` (`tgamma_p0`). -/
def tgIR (nf : Bool) (L : L64Words) (E : E64Words) (mname ename pname qname : String)
    (out : String → Option String := fun _ => none) :
    Exp [.f64] .f64 :=
  tgIRm (tgMidIR nf) nf L E mname ename pname qname out

set_option maxRecDepth 100000 in
theorem tgIRm_evalP (midIR : Exp [.f64] .f64) (mid : Binary64 → Binary64)
    (hm : ∀ (y : Binary64) (ρ : Env []), midIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y ρ) = mid y)
    (nf : Bool) (L : L64Words) (E : E64Words) (mname ename pname qname : String) (x : Binary64)
    (out : String → Option String := fun _ => none) :
    (tgIRm midIR nf L E mname ename pname qname out).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = tgWm mid nf L E x := by
  have hm' : ∀ ρ : Env [.f64], midIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      mid (ρ.get .zero) := by
    intro ρ; cases ρ with | cons y ρ => cases ρ; exact hm y .nil
  have hp : ∀ ρ : Env [.f64], (tgPosIR nf L E ename out).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      tgPosW nf L E (ρ.get .zero) := by
    intro ρ; cases ρ with | cons y ρ => cases ρ; exact tgPosIR_evalP nf L E ename out y
  have hq : ∀ ρ : Env [.f64], (tgNegIR nf L E ename out).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      tgNegW nf L E (ρ.get .zero) := by
    intro ρ; cases ρ with | cons y ρ => cases ρ; exact tgNegIR_evalP nf L E ename out y
  simp only [tgIRm, Exp.evalP, Env.get, Env.pushT, List.reverseAux, hm', hp, hq, yNotIntDIR_eval]
  rfl

set_option maxRecDepth 100000 in
theorem tgIR_evalP (nf : Bool) (L : L64Words) (E : E64Words) (mname ename pname qname : String)
    (x : Binary64) (out : String → Option String := fun _ => none) :
    (tgIR nf L E mname ename pname qname out).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = tgW nf L E x :=
  tgIRm_evalP _ _ (fun y ρ => by cases ρ; exact tgMidIR_evalP nf _ y) nf L E mname ename pname qname x
    out

end Mathri.Tgamma
