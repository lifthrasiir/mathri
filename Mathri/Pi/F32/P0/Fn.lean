/-
The binary32 `sinpi`, `cospi` and `tanpi` that keep their promise in every rounding mode
(`mathri_{sin,cos,tan}pif_p0`, `pfFnG`), with the kernel `k` (`Mathri.Sin.KerImpl`: with FMA,
`KerImpl.fma`, or without, `KerImpl.plain`): the program of `Mathri.Pi.pfFnW` with the kernel `k`
and the last rounding `Mathri.F32.rndBIR` (the conversion in round-to-nearest, on the words in the
other modes), and its model in a rounding mode `m` (`pfFnG_runM`). The reduction, `pfClean` and the
shell are those of `Mathri.Pi.F32.AnyMode.Fn`.
-/
module

public import Mathri.Pi.F32.AnyMode.Fn
public import Mathri.Sin.F32.P0.AnyKer
public import Mathri.F32.RndB

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats

/-- The value before the final rounding, with the kernel `K` in the mode `m`. -/
def pfValGM (m : Mode) (K : Ker7) (W : CRWords) : PiFn → Binary64 → BitVec 32 → Binary64
  | .sin, t, i => pfClean (kerAt K W t i)
  | .cos, t, i => pfClean (kerAt K W t (i + 64#32))
  | .tan, t, i => pfDiv64M m (pfClean (kerAt K W t i)) (pfClean (kerAt K W t (i + 64#32)))

/-- The last rounding of `tanpi` in the mode `m`: an infinite quotient (at the poles) keeps its
sign, as the binary32 infinity; every other value rounds by `rndBF`. -/
def pfRndInfB (m : Mode) (q : Binary64) : Binary32 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) &&& 0x7fffffffffffffff#64) =
      0x7ff0000000000000#64 then
    ExecFloat.Binary.ofNatBits
      (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) >>> 32).setWidth 32 &&& 0xff800000#32).toNat)
  else F32.rndBF m q

/-- The last rounding in the mode `m`. -/
def pfRndBF (m : Mode) : PiFn → Binary64 → Binary32
  | .tan, q => pfRndInfB m q
  | _, q => F32.rndBF m q

/-- The positive path on `a = |x|`, with the kernel `K` in the mode `m`. -/
noncomputable def pfPosGM (m : Mode) (K : Ker7) (W : CRWords) (fn : PiFn) (a : Binary32) : Binary32 :=
  pfRndBF m fn (pfValGM m K W fn (pfRedM m a).1 (pfIdx (pfRedM m a).2))

/-! ## The program -/

/-- The value with the kernel `k`, with the index at variable 0 and `t` at variable 1. -/
def pfValIRG {Γ : List Ty} (k : KerImpl) (W : CRWords) : PiFn → Exp (.u32 :: .f64 :: Γ) .f64
  | .sin => pfCleanIR (k.IR W _)
  | .cos => .note (.rem "cos(pi*a) is the sine a quarter turn on: index + 64.") <|
      .let_ "t" (v# 1) (.let_ "ic" (.iadd (v# 1) (.word 64#32)) (pfCleanIR (k.IR W _)))
  | .tan => .note (.rem "tanpi = sine / cosine, the cosine at index + 64.") <|
      .div64 (pfCleanIR (k.IR W _))
        (.let_ "t" (v# 1) (.let_ "ic" (.iadd (v# 1) (.word 64#32)) (pfCleanIR (k.IR W _))))

/-- `pfRndBF` in MathriIR. -/
def pfRndIRB {Γ : List Ty} : PiFn → Exp Γ .f64 → Exp Γ .f32
  | .tan, q => .let_ "q" q
      (.note (.rem "An infinite quotient (a pole) stays the infinity of its sign in every mode.") <|
      .ite (.eq (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
        (.ofBits (.and (.trunc (.shr (.bits64 (v# 0)) 32)) (.word 0xff800000#32)))
        (F32.rndBIR (v# 0)))
  | .sin, q => F32.rndBIR q
  | .cos, q => F32.rndBIR q

private theorem pfRndIRB_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (fn : PiFn)
    (q : Exp Γ .f64) (ρ : Env Γ) :
    (pfRndIRB fn q).evalM m pool ρ = pfRndBF m fn (q.evalM m pool ρ) := by
  cases fn <;> simp only [pfRndIRB, pfRndBF, pfRndInfB, Exp.evalM, Env.get, F32.rndBIR_evalM,
    decide_eq_true_eq]

/-- The positive path, in the context `[ax, ux, x]`. -/
def pfMainIRG (k : KerImpl) (W : CRWords) (fn : PiFn) : Exp [.u32, .u32, .f32] .f32 :=
  -- y, kf, d: context [d, kf, y, ax, ux, x]
  .note (.rem "Reduction of a = |x|: t = 128*a - K, K an integer. In round-to-nearest kf holds K") <|
  .note (.rem "and |t| <= 1/2; in the other modes kf is corrected (kfp) by the size of d.") <|
  .let_ "y" (.mul64 (.ext (.abs (v# 2))) (.f64 w128))
  (.let_ "kf" (.add64 (v# 0) (.f64 wC))
  (.let_ "d" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wC)))
  -- kf'
  (.let_ "kfp" (pfKfIR (v# 1) (v# 0))
  -- t, i
  (.let_ "t" (.sub64 (v# 3) (.sub64 (v# 0) (.f64 wC)))
  (.let_ "i" (.trunc (.bits64 (v# 1)))
    (.note (.rem "The value at the angle from the tables and polynomials, then one rounding in") <|
      .note (.rem "the current mode.") <|
    pfRndIRB fn (pfValIRG k W fn)))))))

/-- The whole program. -/
def pfIRG (k : KerImpl) (W : CRWords) (fn : PiFn) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x4b800000))
        (pfSignIR fn (pfMainIRG k W fn))
        (pfBigIR fn))
      (.note (.rem "\nx is infinity or NaN: the result is NaN.") <|
        .flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

/-- The function an instance names: `mathri_{sin,cos,tan}pif_p0` with the kernel `k`. -/
def pfFnG (k : KerImpl) (W : CRWords) (fn : PiFn) (name : String) : Fn1 := ⟨name, pfIRG k W fn⟩

private theorem pfCleanIRG_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (r : Exp Γ .f64)
    (ρ : Env Γ) : (pfCleanIR r).evalM m pool ρ = pfClean (r.evalM m pool ρ) := by
  simp only [pfCleanIR, Exp.evalM, Env.get, decide_eq_true_eq, pfClean]

private theorem pfValIRG_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (k : KerImpl)
    (W : CRWords) (fn : PiFn) (i : BitVec 32) (t : Binary64) (ρ : Env Γ) :
    (pfValIRG k W fn).evalM m pool (.cons i (.cons t ρ)) = pfValGM m (k.F m) W fn t i := by
  cases fn <;> simp only [pfValIRG, pfValGM, Exp.evalM, Env.get, pfCleanIRG_evalM, k.evalM]

private theorem pfMainIRG_evalM (m : Mode) (k : KerImpl) (W : CRWords) (fn : PiFn)
    (ax ux : BitVec 32) (x : Binary32) :
    (pfMainIRG k W fn).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) = pfPosGM m (k.F m) W fn (ExecFloat.Binary.abs x) := by
  simp only [pfMainIRG, pfKfIR, Exp.evalM, Env.get, pfRndIRB_evalM, pfValIRG_evalM,
    F32.rnTestIR_evalM, decide_eq_true_eq]
  unfold pfPosGM pfRedM
  by_cases hm : m = .nearest
  · subst hm; rfl
  · simp only [hm, decide_false, Bool.not_false, ite_true, ite_false]; rfl

/-- **The program in the mode `m` is the model.** -/
theorem pfFnG_runM (m : Mode) (k : KerImpl) (W : CRWords) (fn : PiFn) (name : String)
    (x : Binary32) : (pfFnG k W fn name).runM m x = pfFG (pfPosGM m (k.F m) W fn) fn x := by
  cases fn <;>
  · unfold pfFnG Fn1.runM pfIRG
    simp only [pfSignIR, pfBigIR, Exp.evalM, Env.get, decide_eq_true_eq, pfMainIRG_evalM]
    unfold pfFG pfSign pfBig
    rfl

end Mathri.Pi
