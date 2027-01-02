/-
The program `mathri_{sin,cos,tan}df_p0_any` (`anyFn`, see `Mathri.Special.Deg.F32.P0.Any`) and its model in
the mode `m` (`anyFn_runM`).
-/
module

public import Mathri.Special.Deg.F32.Inst
public import Mathri.Special.Deg.Promise
public import Mathri.Pi.F32.P0.Fn
public import Mathri.Registry.Base
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.Pi.F32.Mod1.Words
import Mathri.Sin.F32.P0.AnyKer
import Mathri.Special.F32.AnyRnd

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Deg.F32.P0.Any

open Mathri.IR Mathri.Pi Mathri.Sin Mathri.Tan Mathri.Cos Mathri.TMD Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Deg Mathri.Special.Deg.F32.Inst Mathri.Sin.F32.CR.Gen

/-- `22.5` and `-22.5`. -/
def wH : Nat := 0x4036800000000000
def wMH : Nat := 0xc036800000000000

/-! ## The program -/

/-- The reduction of the binary32 `a`, then `g` with the index at variable 0 and `t` at variable 1, in
the context `[aw, ux, x]`. -/
def redWith {t : Ty} (g : Exp [.u32, .f64, .f64, .f64, .f64, .f64, .f32, .u32, .u32, .f32] t) :
    Exp [.u32, .u32, .f32] t :=
  .let_ "a" (.ofBits (v# 0))
  (.note (.rem "r = a below 2^30, a - 360n from there on (exact in every mode).") <|
  .let_ "r" dgRIR
  (.note (.rem "kf holds an integer K next to 32r/45 = a*128/180 - 256n: either neighbour, as the") <|
  .note (.rem "rounding mode has it. |32r - 45K| > 22.5 moves K to the nearer one.") <|
  .let_ "kf" (.add64 (.mul64 (v# 0) (.f64 wKD)) (.f64 wC))
  (.let_ "d" (.sub64 (.mul64 (v# 1) (.f64 w32)) (.mul64 (.sub64 (v# 0) (.f64 wC)) (.f64 w45)))
  (.let_ "kfp" (.add64 (v# 1) (.sub64 (.ite (.lt64 (.f64 wH) (v# 0)) (.f64 wOneM) (.f64 0))
    (.ite (.lt64 (v# 0) (.f64 wMH)) (.f64 wOneM) (.f64 0))))
  (.note (.rem "t = (32r - 45K)/45; i = low word of kf, the table index.") <|
  .let_ "t" (.div64 (.sub64 (.mul64 (v# 3) (.f64 w32)) (.mul64 (.sub64 (v# 0) (.f64 wC)) (.f64 w45)))
    (.f64 w45))
  (.let_ "i" (.trunc (.bits64 (v# 1))) g))))))

/-- The reduction and the value of the binary32 `a`, in the context `[aw, ux, x]`. -/
def mainIR (W : CRWords) (fn : PiFn) : Exp [.u32, .u32, .f32] .f32 :=
  redWith (pfRndIR fn (pfValIRG KerImpl.plain W fn))

/-- The whole program, `[x]`. -/
def anyIR (W : CRWords) (fn : PiFn) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.note (.rem "From 2^39 on a smaller binary32 equal to |x| modulo 360.") <|
  .let_ "aw" (.let_ "" (.and (v# 0) (.word 0x7fffffff#32)) dgWIR)
    (.ite (.ult (.and (v# 1) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (pfSignIR fn (mainIR W fn))
      (.note (.rem "inf and NaN give NaN.") <|
      .flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

def anyName : PiFn → String
  | .sin => "mathri_sindf_p0_any"
  | .cos => "mathri_cosdf_p0_any"
  | .tan => "mathri_tandf_p0_any"

def anyFn (fn : PiFn) : Fn1 := ⟨anyName fn, anyIR W fn⟩

/-! ## The model -/

/-- `dgR` in the mode `m`. -/
def rM (m : Mode) (a : Binary32) : Binary64 :=
  let n := sub64M m (add64M m (mul64M m (extM m a) (ExecFloat.Binary.ofNatBits wI360))
    (ExecFloat.Binary.ofNatBits wC)) (ExecFloat.Binary.ofNatBits wC)
  let r := sub64M m (extM m a) (mul64M m n (ExecFloat.Binary.ofNatBits w360))
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)).toNat < (0x4e800000#32).toNat then extM m a
  else r

/-- The numerator `32r - 45K` for the `K` that `kf` holds. -/
def numM (m : Mode) (r kf : Binary64) : Binary64 :=
  sub64M m (mul64M m r (ExecFloat.Binary.ofNatBits w32))
    (mul64M m (sub64M m kf (ExecFloat.Binary.ofNatBits wC)) (ExecFloat.Binary.ofNatBits w45))

/-- `kf` before the correction. -/
def kfM (m : Mode) (r : Binary64) : Binary64 :=
  add64M m (mul64M m r (ExecFloat.Binary.ofNatBits wKD)) (ExecFloat.Binary.ofNatBits wC)

/-- `kf` with the nearer `K`. -/
noncomputable def kfpM (m : Mode) (r : Binary64) : Binary64 :=
  add64M m (kfM m r) (sub64M m
    (if (ExecFloat.Binary.ofNatBits wH : Binary64) < numM m r (kfM m r) then
      ExecFloat.Binary.ofNatBits wOneM else ExecFloat.Binary.ofNatBits 0)
    (if numM m r (kfM m r) < (ExecFloat.Binary.ofNatBits wMH : Binary64) then
      ExecFloat.Binary.ofNatBits wOneM else ExecFloat.Binary.ofNatBits 0))

noncomputable def tM (m : Mode) (r : Binary64) : Binary64 :=
  pfDiv64M m (numM m r (kfpM m r)) (ExecFloat.Binary.ofNatBits w45)

/-- The positive path at `a`. -/
noncomputable def posM (m : Mode) (W : CRWords) (fn : PiFn) (a : Binary32) : Binary32 :=
  pfRndF fn (pfValGM m (KerImpl.plain.F m) W fn (tM m (rM m a)) (pfIdx (kfpM m (rM m a))))

theorem valIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (W : CRWords)
    (fn : PiFn) (i : BitVec 32) (t : Binary64) (ρ : Env Γ) :
    (pfValIRG KerImpl.plain W fn).evalM m pool (.cons i (.cons t ρ)) =
      pfValGM m (KerImpl.plain.F m) W fn t i := by
  cases fn <;> simp only [pfValIRG, pfValGM, pfCleanIR, pfClean, Exp.evalM, Env.get,
    KerImpl.evalM, decide_eq_true_eq]

theorem rndIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (fn : PiFn)
    (q : Exp Γ .f64) (ρ : Env Γ) : (pfRndIR fn q).evalM m pool ρ = pfRndF fn (q.evalM m pool ρ) := by
  cases fn <;> simp only [pfRndIR, pfRndF, pfRndInf, Exp.evalM, Env.get, F32.rndWIR_evalM,
    decide_eq_true_eq]

theorem rIR_evalM {Γ : List Ty} (m : Mode) (a : Binary32) (ρ : Env Γ) :
    dgRIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = rM m a := by
  simp only [dgRIR, Exp.evalM, Env.get, decide_eq_true_eq]; rfl

theorem wIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (ax : BitVec 32)
    (ρ : Env Γ) : dgWIR.evalM m pool (.cons ax ρ) = dgW ax := by
  simp only [dgWIR, Exp.evalM, Env.get, decide_eq_true_eq]; rfl

theorem mainIR_evalM (m : Mode) (W : CRWords) (fn : PiFn) (aw ux : BitVec 32)
    (x : Binary32) :
    (mainIR W fn).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons aw (.cons ux (.cons x .nil))) =
      posM m W fn (ExecFloat.Binary.ofNatBits aw.toNat) := by
  simp only [mainIR, redWith, Exp.evalM, Env.get, rIR_evalM, rndIR_evalM, valIR_evalM,
    decide_eq_true_eq]
  rfl

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (fn : PiFn) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    pfSign fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (posM m W fn (ExecFloat.Binary.ofNatBits
        (dgW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)).toNat))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

theorem anyFn_runM (m : Mode) (fn : PiFn) (x : Binary32) : (anyFn fn).runM m x = anyF m fn x := by
  cases fn <;>
  · unfold anyFn Fn1.runM anyIR anyF
    simp only [pfSignIR, Exp.evalM, Env.get, wIR_evalM, mainIR_evalM, decide_eq_true_eq]
    unfold pfSign
    rfl

end Mathri.Special.Deg.F32.P0.Any
