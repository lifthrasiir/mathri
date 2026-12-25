/-
The short FMA-free binary32 `exp` (`mathri_expf_p0` without FMA), in a rounding mode `m`:
`p0`'s reduction on `x/log 2` (`IH + IL ≈ 1/log 2`, `Mathri.Exp.F32.Fn`) with `SH7 = 1.5·2^45` in
place of `SH`, so that `s - SH7 = k/128`, and the core of the short FMA-free `exp2`
(`Mathri.Exp2.F32.P0.NoFma.Fn`), in the shell and last rounding of the `p0` programs.
-/
module

public import Mathri.Exp2.F32.P0.NoFma.Fn
public import Mathri.Exp.F32.Fn

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The words of the short FMA-free `exp`: `p0`'s reduction words `E` (`IH`, `IL`; its
core words are unused) and the core `W`. -/
structure EfnWords where
  E : EfWords
  W : E2nWords

/-- The binary64 kernel of `exp` in the mode `m`. -/
def efnKerM (m : Mode) (E : EfnWords) (x : Binary32) : Binary64 :=
  let xd := extM m x
  let t := mul64M m xd (f64w E.E.wIH)
  let s := add64M m t (f64w wSH7)
  let r := add64M m (sub64M m t (sub64M m s (f64w wSH7))) (mul64M m xd (f64w E.E.wIL))
  e2nCoreM m E.W (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) r

/-- The kernel of `exp`, in the context `[ux, x]`. -/
def efnKerIR (E : EfnWords) : Exp [.u32, .f32] .f64 :=
  -- xd: [xd, ux, x]
  .note (.rem "\nKernel in binary64: split x/log 2 = k/128 + r.") <|
  .let_ "xd" (.ext (v# 1))
  -- t: [t, xd, ux, x]
  (.let_ "t" (.mul64 (v# 0) (.f64 E.E.wIH))
  -- s: [s, t, xd, ux, x]
  (.note (.rem "Adding 1.5*2^45 rounds t to a multiple k/128; k is in the low bits of s.") <|
    .let_ "s" (.add64 (v# 0) (.f64 wSH7))
  -- r: [r, s, t, xd, ux, x]
  (.note (.rem "r = (t - k/128) + x*IL, where IH + IL is about 1/log 2.") <|
    .let_ "r" (.add64 (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH7)))
      (.mul64 (v# 2) (.f64 E.E.wIL)))
  -- sb: [sb, r, s, t, xd, ux, x]
  (.note (.rem "e^x = 2^(k/128) * 2^r: table for the first, polynomial for 2^r.") <|
    .let_ "sb" (.bits64 (v# 1)) (e2nCoreIR E.W)))))

private theorem efnKerIR_evalM (m : Mode) (E : EfnWords) (ux : BitVec 32) (x : Binary32) :
    (efnKerIR E).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      efnKerM m E x := by
  simp only [efnKerIR, Exp.evalM, Env.get, e2nCoreIR_evalM]
  rfl

/-- The short FMA-free `exp`: `mathri_expf_p0` without FMA. -/
def efnFn (E : EfnWords) (name : String) : Fn1 :=
  ⟨name, e2IRGB wHiE32 wLoE32 (efnKerIR E)⟩

/-- **The program in the mode `m` is the model.** -/
theorem efnFn_runM (m : Mode) (E : EfnWords) (name : String) (x : Binary32) :
    (efnFn E name).runM m x = e2FGW wHiE32 wLoE32 (fun x => F32.rndBF m (efnKerM m E x)) x :=
  e2IRGB_evalM m wHiE32 wLoE32 (efnKerIR_evalM m E) x

end Mathri.Exp
