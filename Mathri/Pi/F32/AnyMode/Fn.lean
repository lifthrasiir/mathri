/-
The binary32 `sinpi`, `cospi` and `tanpi` that keep their promise in every rounding mode
(`mathri_{sin,cos,tan}pif_p0`): the program of `Mathri.Pi.F32.Fn` without exceptions, with three
changes, and its model in a rounding mode `m` (`pfFnW_runM`).

* **The reduction picks the nearest integer in every mode** (`pfRedM`). `kf = y + C` rounds in
  `m`, so `K₁ = kf - C` is `⌊y⌋` or `⌈y⌉` (`|y - K₁| < 1`); outside round-to-nearest
  (`Mathri.F32.rnTestIR`) `d = y - K₁` moves `kf` by one where `|d| > 1/2` (`pfRedSM`):

      y  = (double)a · 128;  kf = y + C;  d = y - (kf - C)
      kf' = kf + ((d > 1/2 ? 1 : 0) - (d < -1/2 ? 1 : 0))      (not round-to-nearest)
      kf' = kf                                                  (round-to-nearest: `pfRed`)
      t  = y - (kf' - C);    i = low word of kf'

  The correction is a sum of two selects of constants, which the compiler keeps as selects: as
  a branch it was taken on about half the inputs in a directed mode, and mispredicted. In
  round-to-nearest `|d| ≤ 1/2`, and the test of the mode, always predicted, skips it.
* **The binary64 values have no `-0`** (`pfClean`): in round-down `+0 + -0 = -0`, so the kernel's
  zeros at the exact points may be `-0`; `-0` becomes `+0` before the sign of `x` goes on (and
  before `tanpi`'s quotient). Values do not change; in round-to-nearest the kernel gives `+0`
  there.
* **The last rounding is on the words** (`Mathri.F32.rndWF`), the same in every mode; `tanpi`'s
  infinite quotients at the poles become the binary32 infinity of their sign (`pfRndInf`).
-/
module

public import Mathri.Pi.F32.Fn
public import Mathri.F64.Mode
public import Mathri.F32.RndW
public import Mathri.F32.RndB
import Mathri.Exp2.F32.AnyMode.Fn

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats

/-- `0.5`, `-0.5` and `1.0`. -/
def wHalfM : Nat := 0x3fe0000000000000
def wMHalfM : Nat := 0xbfe0000000000000
def wOneM : Nat := 0x3ff0000000000000

/-- Binary64 division in the mode `m`. -/
abbrev pfDiv64M (m : Mode) (a b : Binary64) : Binary64 := ExecFloat.Binary.div a b m

section
variable (m : Mode)

/-- The reduction of `a` with the correction, in the mode `m`: `t` and `kf'`, whose word holds the
index. -/
noncomputable def pfRedSM (a : Binary32) : Binary64 × Binary64 :=
  let y := mul64M m (extM m a) (ExecFloat.Binary.ofNatBits w128)
  let kf := add64M m y (ExecFloat.Binary.ofNatBits wC)
  let d := sub64M m y (sub64M m kf (ExecFloat.Binary.ofNatBits wC))
  let kf' := add64M m kf (sub64M m
    (if (ExecFloat.Binary.ofNatBits wHalfM : Binary64) < d then ExecFloat.Binary.ofNatBits wOneM
      else ExecFloat.Binary.ofNatBits 0)
    (if d < (ExecFloat.Binary.ofNatBits wMHalfM : Binary64) then ExecFloat.Binary.ofNatBits wOneM
      else ExecFloat.Binary.ofNatBits 0))
  (sub64M m y (sub64M m kf' (ExecFloat.Binary.ofNatBits wC)), kf')

/-- The reduction of `a` in the mode `m`: that of round-to-nearest (`Mathri.Pi.pfRed`) there, with
the correction (`pfRedSM`) in the other modes. -/
noncomputable def pfRedM (a : Binary32) : Binary64 × Binary64 :=
  if m = .nearest then pfRed a else pfRedSM m a

/-- The kernel of `sinf_cr` (`Mathri.Sin.crKF`) in the mode `m`. -/
def pfKFM (D0 D1 S0 S1 sn cs t : Binary64) : Binary64 :=
  let t2 := mul64M m t t
  let cst := mul64M m cs t
  let c := add64M m D0 (mul64M m D1 t2)
  let s := add64M m S0 (mul64M m S1 t2)
  add64M m (add64M m sn (mul64M m (mul64M m sn t2) c))
    (add64M m cst (mul64M m (mul64M m cst t2) s))

/-- The kernel at the table entry `i`, in the mode `m`. -/
def pfKerM (W : CRWords) (t : Binary64) (i : BitVec 32) : Binary64 :=
  pfKFM m (ExecFloat.Binary.ofNatBits W.wD0) (ExecFloat.Binary.ofNatBits W.wD1)
    (ExecFloat.Binary.ofNatBits W.wS0) (ExecFloat.Binary.ofNatBits W.wS1)
    (ExecFloat.Binary.ofNatBits (W.SN.getD (i.toNat % W.SN.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (W.CS.getD (i.toNat % W.CS.length) 0).toNat) t

end

/-- `-0` becomes `+0`; every other value stays. -/
def pfClean (r : Binary64) : Binary64 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r) = 0x8000000000000000#64 then
    ExecFloat.Binary.ofNatBits 0
  else r

/-- The value before the final rounding, in the mode `m`. -/
def pfValM (m : Mode) (W : CRWords) : PiFn → Binary64 → BitVec 32 → Binary64
  | .sin, t, i => pfClean (pfKerM m W t i)
  | .cos, t, i => pfClean (pfKerM m W t (i + 64#32))
  | .tan, t, i => pfDiv64M m (pfClean (pfKerM m W t i)) (pfClean (pfKerM m W t (i + 64#32)))

/-- The last rounding of `tanpi`: an infinite quotient (at the poles) keeps its sign, as the
binary32 infinity; every other value rounds on the words. -/
def pfRndInf (q : Binary64) : Binary32 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) &&& 0x7fffffffffffffff#64) =
      0x7ff0000000000000#64 then
    ExecFloat.Binary.ofNatBits
      (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) >>> 32).setWidth 32 &&& 0xff800000#32).toNat)
  else F32.rndWF q

/-- The last rounding, mode-independent. -/
def pfRndF : PiFn → Binary64 → Binary32
  | .tan, q => pfRndInf q
  | _, q => F32.rndWF q

/-- The positive path on `a = |x|`, in the mode `m`. -/
noncomputable def pfPosM (m : Mode) (W : CRWords) (fn : PiFn) (a : Binary32) : Binary32 :=
  pfRndF fn (pfValM m W fn (pfRedM m a).1 (pfIdx (pfRedM m a).2))

/-- The shell of the function around a positive path `pos`: `Mathri.Pi.pfF` without exceptions. -/
def pfFG (pos : Binary32 → Binary32) (fn : PiFn) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x4b800000 : Binary32) then
      pfSign fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pos (ExecFloat.Binary.abs x))
    else pfBig fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- `kf'` from `kf` and `d` (`pfRedM`): `kf` in round-to-nearest, `kf` plus the correction, a
difference of two selects, in the other modes. -/
def pfKfIR {Γ : List Ty} (kf d : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "Not round-to-nearest: move kf by 1 if |d| > 1/2, so that K is nearest to y.") <|
  .ite F32.rnTestIR
    (.add64 kf (.sub64 (.ite (.lt64 (.f64 wHalfM) d) (.f64 wOneM) (.f64 0))
      (.ite (.lt64 d (.f64 wMHalfM)) (.f64 wOneM) (.f64 0))))
    kf

/-- `pfClean` in MathriIR. -/
def pfCleanIR {Γ : List Ty} (r : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "-0 becomes +0: in round-down, +0 + -0 is -0.") <|
  .let_ "r" r (.ite (.expect (.eq (.bits64 (v# 0)) (.word 0x8000000000000000#64)) false) (.f64 0) (v# 0))

/-- The value, with the index at variable 0 and `t` at variable 1. -/
def pfValIRW {Γ : List Ty} (W : CRWords) : PiFn → Exp (.u32 :: .f64 :: Γ) .f64
  | .sin => pfCleanIR (crKerIR W)
  | .cos =>
    .note (.rem "cos: the same kernel at the table index i + 64, a quarter period on.") <|
    .let_ "t" (v# 1) (.let_ "ic" (.iadd (v# 1) (.word 64#32)) (pfCleanIR (crKerIR W)))
  | .tan =>
    .note (.rem "tan = sin / cos.") <|
    .div64 (pfCleanIR (crKerIR W))
      (.let_ "t" (v# 1) (.let_ "ic" (.iadd (v# 1) (.word 64#32)) (pfCleanIR (crKerIR W))))

/-- `pfRndF` in MathriIR. -/
def pfRndIR {Γ : List Ty} : PiFn → Exp Γ .f64 → Exp Γ .f32
  | .tan, q =>
    .note (.rem "An infinite quotient (at a pole) becomes the binary32 infinity of its sign.") <|
    .let_ "q" q
      (.ite (.eq (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
        (.ofBits (.and (.trunc (.shr (.bits64 (v# 0)) 32)) (.word 0xff800000#32)))
        (F32.rndWIR (v# 0)))
  | .sin, q => F32.rndWIR q
  | .cos, q => F32.rndWIR q

private theorem pfRndIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (fn : PiFn)
    (q : Exp Γ .f64) (ρ : Env Γ) : (pfRndIR fn q).evalM m pool ρ = pfRndF fn (q.evalM m pool ρ) := by
  cases fn <;> simp only [pfRndIR, pfRndF, pfRndInf, Exp.evalM, Env.get, F32.rndWIR_evalM,
    decide_eq_true_eq]

/-- The positive path, in the context `[ax, ux, x]`. -/
def pfMainIRW (W : CRWords) (fn : PiFn) : Exp [.u32, .u32, .f32] .f32 :=
  -- y, kf, d: context [d, kf, y, ax, ux, x]
  .note (.rem "Reduction: y = 128*|x|, K = nearest integer (kf = y + C), t = y - K;") <|
  .note (.rem "i = low word of kf, the table index.") <|
  .let_ "y" (.mul64 (.ext (.abs (v# 2))) (.f64 w128))
  (.let_ "kf" (.add64 (v# 0) (.f64 wC))
  (.let_ "d" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wC)))
  -- kf'
  (.let_ "kfp" (pfKfIR (v# 1) (v# 0))
  -- t, i
  (.let_ "t" (.sub64 (v# 3) (.sub64 (v# 0) (.f64 wC)))
  (.let_ "i" (.trunc (.bits64 (v# 1)))
    (pfRndIR fn (pfValIRW W fn)))))))

/-- The whole program. -/
def pfIRW (W : CRWords) (fn : PiFn) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.note (.rem "x below 2^24 is reduced; larger x are even integers; inf and NaN give NaN.") <|
     .ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x4b800000))
        (pfSignIR fn (pfMainIRW W fn))
        (pfBigIR fn))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

/-- The function an instance names: `mathri_{sin,cos,tan}pif_p0`. -/
def pfFnW (W : CRWords) (fn : PiFn) (name : String) : Fn1 := ⟨name, pfIRW W fn⟩

private theorem pfKerIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (W : CRWords)
    (i : BitVec 32) (t : Binary64) (ρ : Env Γ) :
    (crKerIR W).evalM m pool (.cons i (.cons t ρ)) = pfKerM m W t i := by
  simp only [crKerIR, Exp.evalM, Env.get, pfKerM, pfKFM]

private theorem pfCleanIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (r : Exp Γ .f64)
    (ρ : Env Γ) : (pfCleanIR r).evalM m pool ρ = pfClean (r.evalM m pool ρ) := by
  simp only [pfCleanIR, Exp.evalM, Env.get, decide_eq_true_eq, pfClean]

private theorem pfValIRW_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (W : CRWords)
    (fn : PiFn) (i : BitVec 32) (t : Binary64) (ρ : Env Γ) :
    (pfValIRW W fn).evalM m pool (.cons i (.cons t ρ)) = pfValM m W fn t i := by
  cases fn <;> simp only [pfValIRW, pfValM, Exp.evalM, Env.get, pfCleanIR_evalM, pfKerIR_evalM]

private theorem pfMainIRW_evalM (m : Mode) (W : CRWords) (fn : PiFn) (ax ux : BitVec 32) (x : Binary32) :
    (pfMainIRW W fn).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) = pfPosM m W fn (ExecFloat.Binary.abs x) := by
  simp only [pfMainIRW, pfKfIR, Exp.evalM, Env.get, pfRndIR_evalM, pfValIRW_evalM,
    F32.rnTestIR_evalM, decide_eq_true_eq]
  unfold pfPosM pfRedM
  by_cases hm : m = .nearest
  · subst hm; rfl
  · simp only [hm, decide_false, Bool.not_false, ite_true, ite_false]; rfl

/-- **The program in the mode `m` is the model.** -/
theorem pfFnW_runM (m : Mode) (W : CRWords) (fn : PiFn) (name : String) (x : Binary32) :
    (pfFnW W fn name).runM m x = pfFG (pfPosM m W fn) fn x := by
  cases fn <;>
  · unfold pfFnW Fn1.runM pfIRW
    simp only [pfSignIR, pfBigIR, Exp.evalM, Env.get, decide_eq_true_eq, pfMainIRW_evalM]
    unfold pfFG pfSign pfBig
    rfl

end Mathri.Pi
