/-
The binary32 base-2 exponential with one polynomial that is correctly rounded in every rounding
mode (`mathri_exp2f_cr_cp`, after RLIBM; docs/cellpoly.md), as a MathriIR program and its Lean model
in the mode `m`:

    ux = bits(x), ax = ux & 0x7fffffff
    |x| < 2^-26         → rnd(1 + x)
    x not finite        → +∞ for +∞, +0 for -∞, NaN for NaN
    x ≥ 128             → rnd(2^200)      (overflow in the mode)
    x < -150            → rnd(2^-200)     (+0 or the least subnormal in the mode)
    ux listed in E      → rnd(z), z its binary64 (an exception, `e2CPExc`)
    otherwise           → rnd(y), y the kernel of `Mathri.Exp2.e2KerM`

At `x = -150` the kernel runs: `2^-150` is the midpoint between +0 and the least subnormal, and
only itself rounds like it in every mode (to nearest-away, `2^-200` rounds to +0). The kernel's
result is exact there (`r = 0`).

Every operation rounds in the caller's mode, the final conversion included, and so do the
special cases: `rnd` of a constant behind an optimization barrier. The kernel is the one of the
other binary32 `exp2` programs, with coefficients from tools/cellpoly.

The exceptions are inputs where `2^x` lies within half a binary64 ulp of a binary32 midpoint:
there the kernel's `y` rounds to the midpoint itself, and the modes to nearest round it by their
tie rule, not by the side of `2^x`. Their `z` lies inside the cell of `2^x` on the 25-bit grid,
so `rnd(z)` is the rounding of `2^x` in every mode.
-/
module

public import Mathri.Exp2.F32.AnyMode.Fn

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `2^200`, whose rounding overflows in every mode. -/
def wCPBig : Nat := 0x4c70000000000000

/-- `2^-200`, which rounds like any real in `(0, 2^-150]`. -/
def wCPTiny : Nat := 0x3370000000000000

/-- `-150`: below it, the program returns `rnd(2^-200)`. -/
def wM150 : Nat := 0xc3160000

/-- `2^-26`: below it in magnitude, the program returns `rnd(1 + x)`. -/
def wCPNear : Nat := 0x32800000

/-- The exceptions in the mode `m`: `rnd(z)` for the first pair `(w, z)` of `E` with `w = ux`,
`k` when there is none. -/
def e2CPExc (m : Mode) (E : List (Nat × Nat)) (ux : BitVec 32) (k : Binary32) : Binary32 :=
  E.foldr (fun p acc => if ux = BitVec.ofNat 32 p.1 then rndM m (f64w p.2) else acc) k

/-- The MathriIR of the exceptions, with the input's word in `v# 0`. -/
def e2CPExcIR {Γ : List Ty} (E : List (Nat × Nat)) (k : Exp (.u32 :: Γ) .f32) :
    Exp (.u32 :: Γ) .f32 :=
  E.foldr (fun p acc => .ite (.eq (v# 0) (.word (BitVec.ofNat 32 p.1))) (.rnd (.opq64 (.f64 p.2)))
    acc) k

/-- The model of `e2CPIR` in the mode `m`. -/
def e2CPF (m : Mode) (W : E2Words) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wCPNear).toNat then
    rndM m (add64M m (f64w wOne64) (extM m x))
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if x < (ExecFloat.Binary.ofNatBits wHi32 : Binary32) then
      if x < (ExecFloat.Binary.ofNatBits wM150 : Binary32) then rndM m (f64w wCPTiny)
      else e2CPExc m E ux (rndM m (e2KerM m W x))
    else rndM m (f64w wCPBig)
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits 0
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The MathriIR of the program. -/
def e2CPIR (W : E2Words) (E : List (Nat × Nat)) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wCPNear)))
    (.rnd (.add64 (.f64 wOne64) (.ext (v# 1))))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (.ite (.lt (v# 1) (.f32 wHi32))
        (.ite (.lt (v# 1) (.f32 wM150)) (.rnd (.opq64 (.f64 wCPTiny)))
          (e2CPExcIR E (.rnd (e2KerIR W))))
        (.rnd (.opq64 (.f64 wCPBig))))
      (.ite (.eq (v# 0) (.word 0x7f800000#32))
        (.ofBits (.word 0x7f800000#32))
        (.ite (.eq (v# 0) (.word 0xff800000#32)) (.f32 0)
          (.ofBits (.word 0x7fc00000#32))))))

/-- The program. -/
def e2CPFn (W : E2Words) (E : List (Nat × Nat)) (name : String) : Fn1 := ⟨name, e2CPIR W E⟩

private theorem e2KerIR_evalM' (m : Mode) (W : E2Words) (ux : BitVec 32) (x : Binary32) :
    (e2KerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2KerM m W x := by
  simp only [e2KerIR, Exp.evalM, Env.get, e2CoreIR_evalM]
  rfl

private theorem e2CPExcIR_evalM (m : Mode) (E : List (Nat × Nat)) (k : Exp [.u32, .f32] .f32)
    (ux : BitVec 32) (x : Binary32) :
    (e2CPExcIR E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2CPExc m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))) := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    simp only [e2CPExcIR, e2CPExc, List.foldr_cons] at ih ⊢
    simp only [Exp.evalM, Env.get, decide_eq_true_eq, ih]
    rfl

/-- **The program in the mode `m` is the model.** -/
theorem e2CPFn_runM (m : Mode) (W : E2Words) (E : List (Nat × Nat)) (name : String)
    (x : Binary32) : (e2CPFn W E name).runM m x = e2CPF m W E x := by
  unfold e2CPFn Fn1.runM e2CPIR e2CPF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, e2CPExcIR_evalM, e2KerIR_evalM']
  rfl

end Mathri.Exp2
