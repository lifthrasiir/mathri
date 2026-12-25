/-
The core of `siluf` (`Mathri.Special.Silu.F32.Gate`): `S(x) = 1/(1 + e^-x)` on `a = |x| < 109`, in binary64,
every operation rounding in the caller's mode, by one exponential of a nonpositive argument:

    E = e^-a            `exp`'s table and polynomial of every mode (`Mathri.Exp.expE`)
    S = 1/(1 + E)       for x > 0
    S = E/(1 + E)       for x < 0
-/
module

public import Mathri.Special.Silu.F32.Gate
public import Mathri.Exp.F64.AnyMode.Sum

@[expose] public section

namespace Mathri.Special.Silu

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The binary64 `1`. -/
def wOne : Nat := 0x3ff0000000000000

/-- `siluf` runs its core for `-109 < x < 18`. -/
def wB : Nat := 0x41900000
def wE : Nat := 0x42da0000

/-- The core's model: `p` for `x ≥ 0`, `ax` the word of `|x|`. -/
noncomputable def siluC (T : List (BitVec 64)) (m : Mode) (p : Bool) (ax : BitVec 32) : Binary64 :=
  let E := Exp.expE T m (-(extM m (ExecFloat.Binary.ofNatBits ax.toNat)))
  div64M m (if p = true then f64w wOne else E) (add64M m (f64w wOne) E)

/-- The core's program. -/
def siluCIR (T : List (BitVec 64)) : Exp [.bool, .u32, .u32, .f32] .f64 :=
  -- E: [E, p, ax, ux, x]
  .let_ "E" (.let_ "" (.neg64 (.ext (.ofBits (v# 1)))) (Exp.expEIR T)) <|
  .div64 (.ite (v# 1) (.f64 wOne) (v# 0)) (.add64 (.f64 wOne) (v# 0))

theorem siluCIR_ok (T : List (BitVec 64)) : CoreOK (siluCIR T) (siluC T) := by
  intro m p ax ux x
  simp only [siluCIR, Exp.evalM, Env.get, Exp.expEIR_evalM, siluC]
  rfl

end Mathri.Special.Silu
