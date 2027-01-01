/-
`sec` of every rounding mode without FMA: `1` below `2^-27`, else `1/(h + l)` for the double-double
of `cos` (`Mathri.Special.F64.qmF`), faithful in the directed modes.
-/
module

public import Mathri.Special.F64.TrigQuotM

@[expose] public section

namespace Mathri.Special.Sec.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Sin FloatLib.Floats

set_option maxRecDepth 20000

/-- The word of `2^-27`. -/
def wLo : BitVec 64 := 0x3e40000000000000#64

/-- The word of `∞`. -/
def wInf : BitVec 64 := 0x7ff0000000000000#64

/-- `1`. -/
def wOne : Nat := 0x3ff0000000000000

/-- The function around `M`, what it is from `2^-27` up. -/
noncomputable def scG (M : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wLo.toNat then
    ExecFloat.Binary.ofNatBits wOne
  else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wInf.toNat then
    M x
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- `1/cos x` from `2^-27` up. -/
noncomputable def scM (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  qmF m (ExecFloat.Binary.ofNatBits wOne) (ExecFloat.Binary.ofNatBits 0)
    (tqN m (anNfHL ws m 64#32 x).1 (anNfHL ws m 64#32 x).2)
    (tqE m (anNfHL ws m 64#32 x).1 (anNfHL ws m 64#32 x).2)

/-- The program around `mid`, that of `M`. -/
def scGFn (mid : Exp [.u64, .u64, .f64] .f64) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (v# 0) (.word wLo)) false)
      (.note (.rem "sec x rounds to 1 or its neighbour below 2^-27.") (.f64 wOne))
      (.ite (.expect (.ult (v# 0) (.word wInf)) true)
        mid
        (.note (.rem "sec of an infinity or a NaN.")
          (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))))⟩

theorem scGFn_runM {mid : Exp [.u64, .u64, .f64] .f64} {M : Binary64 → Binary64} (m : Mode) (x : Binary64)
    (h : mid.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = M x) (name : String) :
    (scGFn mid name).runM m x = scG M x := by
  unfold env3 at h
  simp only [scGFn, Fn1D.runM, scG, Exp.evalM, Env.get, decide_eq_true_eq]
  simp only [h]

/-- The program of `scM`. -/
def scMIR (ws : List (BitVec 64)) : Exp [.u64, .u64, .f64] .f64 :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"]) (anNfHLIR ws 64#32)
    (tqNormIR (.let_ "N" (.f64 wOne) (.let_ "Ne" (.f64 0) (.let_ "D" (v# 3) (.let_ "De" (v# 3) qmIR)))))

theorem scMIR_evalM (ws : List (BitVec 64)) (m : Mode) (x : Binary64) :
    (scMIR ws).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = scM ws m x := by
  have h := anNfHLIR_evalM ws 64#32 m x
  unfold env3 at h
  simp only [scMIR, scM, env3, tqNormIR, Exp.evalM, Env.get, Env.pushT, List.reverseAux]
  simp only [h, qmIR_evalM]
  rfl

end Mathri.Special.Sec.F64.AnyMode
