/-
The binary64 `lgamma` from `8.5` up, from `-17.5` down and below `2^-56` as MathriIR programs
(`Mathri.Lgamma.F64.Fn`):

* `lgPosWIR`: `ln 2 ×` Stirling's series in base 2 up to `184`, the natural Stirling series above
  (`lgPosW`);
* `lgNegWIR`: `ln 2 ×` the reflection in base 2 from `-184` to `-17.5`, the natural reflection
  below (`lgNegW`);
* `lgTinyIR`: `-log |x|` below `2^-56`.
-/
module

public import Mathri.Lgamma.F64.FnPiece

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Tgamma FloatLib.Floats
open Mathri.Pow (pdTP pdTPIR pdTPIR_eval pdMA pdMAIR pdMAIR_eval yNotIntD yNotIntDIR
  yNotIntDIR_eval)
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval l64Pre w1024 w1076 w2p52 wMinN)
open Mathri.Pow.F64.Ln (wLN2H wLN2L)
open Mathri.Erf (erfTab hornerTIR hornerTIR_evalM)

/-! ## From `8.5` up, from `-17.5` down, below `2^-56` -/

section
variable {Γ : List Ty}

/-- `lgBig nf L neg y E`, context `[E, y, …]`. -/
def lgBigIR (nf : Bool) (L : L64Words) (neg : Bool) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- P: [P, E, y]; s: [s, P, E, y]
  .let_ "P" (.ite (.lt64 (.f64 wP500) (v# 1)) (.f64 wM520) (.f64 F64.wOne64)) <|
  .let_ "L1" (.mul64 (v# 2) (v# 0)) <|
  -- [L2, L1, y', s, P, E, y]; D: [D, L2, L1, y', s, P, E, y]
  .let_ "L2" (v# 3) <| .unpack (lnKIR nf L) <|
  .let_ "D" (.sub64 (v# 1) (.f64 F64.wOne64)) <|
  -- ph: [ph, D, …]; pl: [pl, ph, D, L2, L1, y', s, P, E, y]
  .let_ "ph" (.mul64 (v# 4) (v# 0)) <|
  .let_ "pl" (pdTPIR nf (v# 5) (v# 1) (v# 0)) <|
  -- a: [a, pl, ph, D, L2, L1, y', s, P, E, y]
  .let_ "a" (.add64 (v# 6) (.mul64 (if neg then .f64 Tgamma.wHalf64 else .f64 wMHalf) (v# 7))) <|
  -- q: [q, a, pl, ph, D, L2, L1, y', s, P, E, y]
  .let_ "q" (.div64 (.f64 F64.wOne64) (v# 10)) <|
  -- m: [m, q, a, pl, ph, D, L2, L1, y', s, P, E, y]
  .let_ "m" (.add64 (.add64 (.f64 wBgC0)
      (.mul64 (v# 0) (.sub64 (.f64 wA12) (.mul64 (.mul64 (v# 0) (v# 0)) (.f64 wA360)))))
    (.mul64 (if neg then .f64 Tgamma.wHalf64 else .f64 wMHalf) (v# 6))) <|
  .mul64 (.add64 (v# 4) (.add64 (.add64 (v# 3) (.add64 (.mul64 (v# 2) (v# 6)) (.mul64 (v# 0) (v# 10))))
      (.mul64 (v# 11) (v# 10))))
    (.ite (.lt64 (.f64 wP500) (v# 12)) (.f64 wP520) (.f64 F64.wOne64))

set_option maxRecDepth 100000 in
theorem lgBigIR_evalP (nf : Bool) (L : L64Words) (neg : Bool) (pool : Nat → Binary32)
    (y E : Binary64) (ρ : Env Γ) :
    (lgBigIR (Γ := Γ) nf L neg).evalP pool (.cons E (.cons y ρ)) = lgBig nf L neg y E := by
  simp only [lgBigIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, lnKIR_evalP, pdTPIR_eval]
  unfold lgBig lgBigZ bgP bgQ bgBig bgH bgC
  cases neg <;> rfl

end

/-- `lgPosW`: `lgPos` up to `184`, `lgBig` above; context `[x]`. -/
noncomputable def lgPosW (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 :=
  if decide (f64w w184 < x) then lgBig nf L false x (f64w 0) else lgPos nf L x

def lgPosWIR (nf : Bool) (L : L64Words) : Exp [.f64] .f64 :=
  .ite (.lt64 (.f64 w184) (v# 0)) (.let_ "" (.f64 0) (lgBigIR nf L false))
    (.unpack (tgStirIR nf L) (ln2AddIR nf))

set_option maxRecDepth 100000 in
theorem lgPosWIR_evalP (nf : Bool) (L : L64Words) (pool : Nat → Binary32) (x : Binary64) :
    (lgPosWIR nf L).evalP pool (.cons x .nil) = lgPosW nf L x := by
  simp only [lgPosWIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, lgBigIR_evalP,
    tgStirIR_eval, ln2AddIR_evalP]
  unfold lgPosW lgPos
  rfl

/-- `lgNegW`: `lgNeg` above `-184`, `lgBigN` from there down; context `[x]`. -/
noncomputable def lgNegW (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 :=
  if decide (absX x < f64w w184) then lgNeg nf L x else lgBigN nf L x

def lgNegWIR (nf : Bool) (L : L64Words) : Exp [.f64] .f64 :=
  .ite (.lt64 (absIR (v# 0)) (.f64 w184)) (.unpack (tgXIR nf L) (ln2AddIR nf))
    (-- t: [t, x]
    .let_ "" (.ite (.lt64 (absIR (v# 0)) (.f64 w2p51))
      (.sub64 (v# 0) (.sub64 (.add64 (v# 0) (.f64 wMagic)) (.f64 wMagic))) (.f64 Tgamma.wHalf64)) <|
    -- [g12, g11, t, x]; [g22, g21, mt, g12, g11, t, x]; [Lt2, Lt1, at, g22, g21, mt, g12, g11, t, x]
    .unpack lgCellIR <| .let_ "" (.neg64 (v# 2)) <| .unpack lgCellIR <|
    .let_ "" (absIR (v# 5)) <| .unpack (lnKIR nf L) <|
    -- E: [E, …, x] (x at 10); [E, y, E, …]
    .let_ "E" (.add64 (.sub64 (v# 1) (.add64 (v# 7) (v# 4))) (.sub64 (v# 0) (.add64 (v# 6) (v# 3)))) <|
    .let_ "" (.neg64 (v# 10)) <| .let_ "" (v# 1) <|
    .neg64 (lgBigIR nf L true))

set_option maxRecDepth 100000 in
theorem lgNegWIR_evalP (nf : Bool) (L : L64Words) (x : Binary64) :
    (lgNegWIR nf L).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = lgNegW nf L x := by
  simp only [lgNegWIR, absIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, lgBigIR_evalP,
    tgXIR_evalP, ln2AddIR_evalP, lgCellIR_evalP, lnKIR_evalP]
  unfold lgNegW lgNeg lgBigN lgEN lgEt absX word64 ofW64
  rfl

/-- `-log |x|` below `2^-56`, context `[x]`. -/
def lgTinyIR (nf : Bool) (L : L64Words) : Exp [.f64] .f64 :=
  .let_ "" (absIR (v# 0)) <| .unpack (lnKIR nf L) <| .add64 (.neg64 (v# 1)) (.neg64 (v# 0))

theorem lgTinyIR_evalP (nf : Bool) (L : L64Words) (pool : Nat → Binary32) (x : Binary64) :
    (lgTinyIR nf L).evalP pool (.cons x .nil) = lgTiny nf L x := by
  simp only [lgTinyIR, absIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, lnKIR_evalP]
  unfold lgTiny absX word64 ofW64
  rfl

end Mathri.Lgamma
