/-
The core of the binary32 `exp2` programs (`Mathri.Exp2.F32.Fn`) in a rounding mode `m`, as
`Mathri.IR.Exp.evalM` runs it: the binary64 operations round in `m`. And the shell of the programs
that keep their promise in every mode (`e2FGW`, `e2IRGW`): `e2IRG` without exceptions, whose last
rounding is on the words (`Mathri.F32.rndWF`), the same in every mode; `mathri_exp2f_p0` is that
shell around the kernel `e2KerM` (`e2FnW`).
-/
import Mathri.Exp2.F32.Fn
import Mathri.F64.Mode
import Mathri.F32.RndW

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange (FloatFormat Model)

/-- Binary64 addition, subtraction and multiplication in the mode `m`. -/
abbrev add64M (m : Mode) (a b : Binary64) : Binary64 := ExecFloat.Binary.add a b m
abbrev sub64M (m : Mode) (a b : Binary64) : Binary64 := ExecFloat.Binary.sub a b m
abbrev mul64M (m : Mode) (a b : Binary64) : Binary64 := ExecFloat.Binary.mul a b m

section
variable (m : Mode)

/-- `q ≈ 2^r - 1` in the mode `m`. -/
def e2PolyM (W : E2Words) (r : Binary64) : Binary64 :=
  mul64M m r (add64M m (f64w W.wC1) (mul64M m r (add64M m (f64w W.wC2) (mul64M m r
    (add64M m (f64w W.wC3) (mul64M m r (add64M m (f64w W.wC4) (mul64M m r (f64w W.wC5)))))))))

/-- The core of the `exp2` kernel in the mode `m`. -/
def e2CoreM (W : E2Words) (sb : BitVec 64) (r : Binary64) : Binary64 :=
  let te := mul64M m (e2TabF W sb) (e2ScaleF sb)
  add64M m te (mul64M m te (e2PolyM m W r))

end

/-- The shell of the programs whose last rounding is on the words (`Mathri.F32.rndWF`), around the
binary32 result `fin x` of a finite `x` between the thresholds: as `e2FG` without exceptions. -/
def e2FGW (hi lo : Nat) (fin : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if x < (ExecFloat.Binary.ofNatBits hi : Binary32) then
      if x < (ExecFloat.Binary.ofNatBits lo : Binary32) then ExecFloat.Binary.ofNatBits 0
      else fin x
    else ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else
    if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 then
      ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0xff800000#32 then
      ExecFloat.Binary.ofNatBits 0
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The MathriIR of `e2FGW`: `e2IRG` without exceptions, the kernel rounded on the words. -/
def e2IRGW (hi lo : Nat) (ker : Exp [.u32, .f32] .f64) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (v# 1) (.f32 hi))
      (.ite (.lt (v# 1) (.f32 lo)) (.flag .underflow (.f32 1) (.f32 0))
        (F32.rndWIR ker))
      (.flag .overflow (.f32 0x7f000000) (.ofBits (.word 0x7f800000#32))))
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x7f800000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.f32 0)
        (.ofBits (.word 0x7fc00000#32)))))

theorem e2CoreIR_evalM (m : Mode) (W : E2Words) (pool : Nat → Binary32) {Γ : List Ty}
    (sb : BitVec 64) (r : Binary64) (ρ : Env Γ) :
    (e2CoreIR W).evalM m pool (.cons sb (.cons r ρ)) = e2CoreM m W sb r := by
  simp only [e2CoreIR, Exp.evalM, Env.get]
  rfl

theorem e2IRGW_evalM (m : Mode) (hi lo : Nat) {ker : Exp [.u32, .f32] .f64}
    {kerF : Binary32 → Binary64}
    (hk : ∀ (ux : BitVec 32) (x : Binary32),
      ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF x)
    (x : Binary32) :
    (e2IRGW hi lo ker).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      e2FGW hi lo (fun x => F32.rndWF (kerF x)) x := by
  unfold e2IRGW
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.rndWIR_evalM, hk]
  rfl

/-- The binary64 kernel of `exp2` in the mode `m`. -/
def e2KerM (m : Mode) (W : E2Words) (x : Binary32) : Binary64 :=
  let xd := extM m x
  let s := add64M m xd (f64w wSH)
  let r := sub64M m xd (sub64M m s (f64w wSH))
  e2CoreM m W (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) r

theorem e2KerIR_evalM (m : Mode) (W : E2Words) (ux : BitVec 32) (x : Binary32) :
    (e2KerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2KerM m W x := by
  simp only [e2KerIR, Exp.evalM, Env.get, e2CoreIR_evalM]
  rfl

/-- The program with its last rounding on the words, mode-independent: `mathri_exp2f_p0`. -/
def e2FnW (W : E2Words) (name : String) : Fn1 :=
  ⟨name, e2IRGW wHi32 wLo32 (e2KerIR W)⟩

/-- **The program in the mode `m` is the model.** -/
theorem e2FnW_runM (m : Mode) (W : E2Words) (name : String) (x : Binary32) :
    (e2FnW W name).runM m x = e2FGW wHi32 wLo32 (fun x => F32.rndWF (e2KerM m W x)) x :=
  e2IRGW_evalM m wHi32 wLo32 (e2KerIR_evalM m W) x

end Mathri.Exp2
