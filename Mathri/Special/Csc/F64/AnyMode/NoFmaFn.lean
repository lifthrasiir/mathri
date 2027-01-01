/-
`csc` of every rounding mode without FMA, faithful in the directed modes: `±∞` for `|x| ≤ 2^-1024`,
`1/x` (scaled by `2^650` below `2^-300`) below `2^-27`, else `1/(h + l)` for the double-double of
`sin` (`Mathri.Special.F64.qmF`).
-/
module

public import Mathri.Special.F64.TrigQuotM

@[expose] public section

namespace Mathri.Special.Csc.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Sin FloatLib.Floats

set_option maxRecDepth 20000

/-- The word of `2^-27`. -/
def wLo : BitVec 64 := 0x3e40000000000000#64

/-- The word above that of `2^-1024`. -/
def wOvf : BitVec 64 := 0x0004000000000001#64

/-- The word of `2^-300`. -/
def wMid : BitVec 64 := 0x2d30000000000000#64

/-- The word of `∞`. -/
def wInf : BitVec 64 := 0x7ff0000000000000#64

/-- `1`. -/
def wOne : Nat := 0x3ff0000000000000

/-- `2^650`. -/
def wUp : Nat := 0x6890000000000000

/-- The scale of the tiny arm. -/
noncomputable def cscK (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wMid.toNat then
    ExecFloat.Binary.ofNatBits wUp
  else ExecFloat.Binary.ofNatBits wOne

/-- The tiny arm. -/
noncomputable def cscT (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.mul
    (qmF m (ExecFloat.Binary.ofNatBits wOne) (ExecFloat.Binary.ofNatBits 0)
      (ExecFloat.Binary.mul x (cscK x) m) (ExecFloat.Binary.ofNatBits 0)) (cscK x) m

/-- The function around `M`, what it is from `2^-27` up. -/
noncomputable def ccG (M : Binary64 → Binary64) (m : Mode) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wLo.toNat then
    if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wOvf.toNat then
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
        ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
      else ExecFloat.Binary.ofNatBits (0xfff0000000000000#64).toNat
    else cscT m x
  else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wInf.toNat then
    M x
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- `1/sin x` from `2^-27` up. -/
noncomputable def ccM (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  qmF m (ExecFloat.Binary.ofNatBits wOne) (ExecFloat.Binary.ofNatBits 0)
    (tqN m (anNfHL ws m 0#32 x).1 (anNfHL ws m 0#32 x).2)
    (tqE m (anNfHL ws m 0#32 x).1 (anNfHL ws m 0#32 x).2)

/-- `±∞` with the sign of `x`, on `[ax, ux, x]`. -/
def cscInfIR : Exp [.u64, .u64, .f64] .f64 :=
  .ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.ofBits64 (.word 0x7ff0000000000000#64))
    (.ofBits64 (.word 0xfff0000000000000#64))

/-- The program around `mid`, that of `M`. -/
def ccGFn (mid : Exp [.u64, .u64, .f64] .f64) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (v# 0) (.word wLo)) false)
      (.note (.rem "csc x is 1/x + x/6 + ..., and 1/x rounds faithfully below 2^-27.")
        (.ite (.ult (v# 0) (.word wOvf))
          (.ite (.eq (v# 0) (.word 0#64)) (.flag .divByZero (.ofBits (.word 0#32)) cscInfIR)
            (.flag .overflow (.ofBits (.word 0#32)) cscInfIR))
          (.let_ "k" (.ite (.ult (v# 0) (.word wMid)) (.f64 wUp) (.f64 wOne))
            (.mul64 (.let_ "N" (.f64 wOne) (.let_ "Ne" (.f64 0)
              (.let_ "D" (.mul64 (v# 5) (v# 2)) (.let_ "De" (.f64 0) qmIR)))) (v# 0)))))
      (.ite (.expect (.ult (v# 0) (.word wInf)) true)
        mid
        (.note (.rem "csc of an infinity or a NaN.")
          (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))))⟩

theorem ccGFn_runM {mid : Exp [.u64, .u64, .f64] .f64} {M : Binary64 → Binary64} (m : Mode) (x : Binary64)
    (h : mid.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = M x) (name : String) :
    (ccGFn mid name).runM m x = ccG M m x := by
  unfold env3 at h
  simp only [ccGFn, Fn1D.runM, ccG, cscInfIR, cscT, cscK, Exp.evalM, Env.get, decide_eq_true_eq, qmIR_evalM]
  simp only [h]
  split_ifs <;> rfl

/-- The program of `ccM`. -/
def ccMIR (ws : List (BitVec 64)) : Exp [.u64, .u64, .f64] .f64 :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"]) (anNfHLIR ws 0#32)
    (tqNormIR (.let_ "N" (.f64 wOne) (.let_ "Ne" (.f64 0) (.let_ "D" (v# 3) (.let_ "De" (v# 3) qmIR)))))

theorem ccMIR_evalM (ws : List (BitVec 64)) (m : Mode) (x : Binary64) :
    (ccMIR ws).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = ccM ws m x := by
  have h := anNfHLIR_evalM ws 0#32 m x
  unfold env3 at h
  simp only [ccMIR, ccM, env3, tqNormIR, Exp.evalM, Env.get, Env.pushT, List.reverseAux]
  simp only [h, qmIR_evalM]
  rfl

end Mathri.Special.Csc.F64.AnyMode
