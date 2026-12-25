/-
The binary64 `lgamma` as a MathriIR program, round-to-nearest, `lgIR`: the shell, ISO C Annex F
(F.10.5.3) on the special inputs (`lgW`), around the paths of `FnMid` and `FnBig`, each a C function of
its own.
-/
module

public import Mathri.Lgamma.F64.FnMid
public import Mathri.Lgamma.F64.FnBig
import Mathri.Lgamma.F64.CR.FastIRKer

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Tgamma FloatLib.Floats
open Mathri.Pow (pdTP pdTPIR pdTPIR_eval pdMA pdMAIR pdMAIR_eval yNotIntD yNotIntDIR
  yNotIntDIR_eval)
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval l64Pre w1024 w1076 w2p52 wMinN)
open Mathri.Pow.F64.Ln (wLN2H wLN2L)
open Mathri.Erf (erfTab hornerTIR hornerTIR_evalM)

/-- `-17.5`, `2.5`, `2^1015`. -/
def wM175 : Nat := 0xc031800000000000
def w25 : Nat := 0x4004000000000000
def w1015 : Nat := 0x7f60000000000000

/-! ## The shell -/

/-- `+∞`. -/
noncomputable def lgInf : Binary64 := ofW64 0x7ff0000000000000#64

/-- **The binary64 `lgamma`**, as its program (`lgIR`) computes it. -/
noncomputable def lgW (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 :=
  if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c70000000000000#64).toNat) then
    (if decide (word64 x &&& 0x7fffffffffffffff#64 = 0#64) then lgInf else lgTiny nf L x)
  else if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat) then
    (if decide (x < f64w w85) then
      (if decide (f64w wM175 < x) then
        (if yNotIntD (word64 x &&& 0x7fffffffffffffff#64) then lgMid nf L x
        else if decide (f64w w25 < x) then lgMid nf L x
        else if decide (f64w 0 < x) then f64w 0 else lgInf)
      else if yNotIntD (word64 x &&& 0x7fffffffffffffff#64) then lgNegW nf L x else lgInf)
    else if decide (x < f64w w1015) then lgPosW nf L x else lgInf)
  else if decide (word64 x &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64) then lgInf
  else x + x

/-- The program, context `[x]`: the C functions `mname` (the middle path), `pname` (from `8.5`
up), `qname` (from `-17.5` down) and `tname` (below `2^-56`). -/
def lgIR (nf : Bool) (L : L64Words) (mname pname qname tname : String) : Exp [.f64] .f64 :=
  -- [b, x]; [a, b, x]
  .note (.rem "b = the bits of x, a = the bits of |x|") <|
  .let_ "b" (.bits64 (v# 0)) <|
  .let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .note (.rem "\n|x| < 2^-56: +inf at zero (divide-by-zero), else -log|x|") <|
  .ite (.ult (v# 0) (.word 0x3c70000000000000#64))
    (.ite (.eq (v# 0) (.word 0#64))
      (.flag .divByZero (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64)))
      (.call (ps := [.f64]) (params := ["x"]) tname .dontCare
        (lgTinyIR nf L) (.tcons (v# 2) .tnil)))
  (.note (.rem "\nfinite x: middle range, large negative, large positive; poles give +inf") <|
   .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.lt64 (v# 2) (.f64 w85))
      (.ite (.lt64 (.f64 wM175) (v# 2))
        (.ite (yNotIntDIR (v# 0))
          (.call (ps := [.f64]) (params := ["x"]) mname .dontCare
            (lgMidIR nf L) (.tcons (v# 2) .tnil))
          (.note (.rem "integers: from 3 on the middle path, at 1 and 2 exactly 0, else a pole") <|
           .ite (.lt64 (.f64 w25) (v# 2))
            (.call (ps := [.f64]) (params := ["x"]) mname .dontCare
              (lgMidIR nf L) (.tcons (v# 2) .tnil))
            (.ite (.lt64 (.f64 0) (v# 2)) (.f64 0)
              (.flag .divByZero (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64))))))
        (.ite (yNotIntDIR (v# 0))
          (.call (ps := [.f64]) (params := ["x"]) qname .dontCare
            (lgNegWIR nf L) (.tcons (v# 2) .tnil))
          (.flag .divByZero (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64)))))
      (.ite (.lt64 (v# 2) (.f64 w1015))
        (.call (ps := [.f64]) (params := ["x"]) pname .dontCare
          (lgPosWIR nf L) (.tcons (v# 2) .tnil))
        (.flag .overflow (.f64 0x7fe0000000000000) (.ofBits64 (.word 0x7ff0000000000000#64)))))
    (.note (.rem "\ninfinities give +inf; NaN is returned quieted") <|
     .ite (.eq (v# 0) (.word 0x7ff0000000000000#64)) (.ofBits64 (.word 0x7ff0000000000000#64))
      (.add64 (v# 2) (v# 2))))

set_option maxRecDepth 100000 in
theorem lgIR_evalP (nf : Bool) (L : L64Words) (mname pname qname tname : String) (x : Binary64) :
    (lgIR nf L mname pname qname tname).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = lgW nf L x := by
  have hm : ∀ ρ : Env [.f64], (lgMidIR nf L).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      lgMid nf L (ρ.get .zero) := by
    intro ρ; cases ρ with | cons y ρ => cases ρ; exact lgMidIR_evalP nf L _ y
  have hp : ∀ ρ : Env [.f64], (lgPosWIR nf L).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      lgPosW nf L (ρ.get .zero) := by
    intro ρ; cases ρ with | cons y ρ => cases ρ; exact lgPosWIR_evalP nf L _ y
  have hq : ∀ ρ : Env [.f64], (lgNegWIR nf L).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      lgNegW nf L (ρ.get .zero) := by
    intro ρ; cases ρ with | cons y ρ => cases ρ; exact lgNegWIR_evalP nf L y
  have ht : ∀ ρ : Env [.f64], (lgTinyIR nf L).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      lgTiny nf L (ρ.get .zero) := by
    intro ρ; cases ρ with | cons y ρ => cases ρ; exact lgTinyIR_evalP nf L _ y
  have fl : ∀ {Γ : List Ty} {s t : Ty} (k : Flag) (a : Exp Γ s) (b : Exp Γ t) (ρ : Env Γ),
      (Exp.flag k a b).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        b.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ := fun _ _ _ _ => rfl
  unfold lgIR
  simp only [ev_note, ev_let, ev_ite, ev_call1, ev_ult, ev_eq, ev_lt, ev_and, ev_bits, ev_ofBits, ev_word,
    ev_f64, ev_var, ev_add, get0, getS, hm, hp, hq, ht, fl, yNotIntDIR_eval]
  rfl

end Mathri.Lgamma
