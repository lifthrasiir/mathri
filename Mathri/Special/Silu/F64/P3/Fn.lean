/-
`mathri_silu_p3`: the binary64 `silu`, by `exp`'s table and polynomial of every mode
(`Mathri.Exp.expE`, within `5·2^-54` relative for `|x| < 690`):

    |x| ≤ 689:          x/(1 + E(-x))
    x > 689, +∞, ±0:    x
    -760 ≤ x < -689:    (x·E(x/2))·E(x/2)     silu x ≈ x·e^x, no underflow before the last product
    x < -760, -∞:       -0
    NaN:                NaN
-/
module

public import Mathri.Exp.F64.AnyMode.Sum
public import Mathri.IR.Mode64
public import Mathri.Special.Silu.F32.Gate

@[expose] public section

namespace Mathri.Special.Silu.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `1`, `1/2`, `689`, `-689` and `-760`. -/
def wOne : Nat := 0x3ff0000000000000
def wHalf : Nat := 0x3fe0000000000000
def w689 : Nat := 0x4085880000000000
def wM689 : Nat := 0xc085880000000000
def wM760 : Nat := 0xc087c00000000000

/-- The model in the mode `m`. -/
noncomputable def siluD (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  let ax := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64
  if (0x7ff0000000000000#64).toNat < ax.toNat then
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else if ax = 0#64 then x
  else if ExecFloat.Binary.ofNatBits w689 < x then x
  else if x < ExecFloat.Binary.ofNatBits wM689 then
    if x < ExecFloat.Binary.ofNatBits wM760 then ExecFloat.Binary.ofNatBits 0x8000000000000000
    else
      mul64M m (mul64M m x (Exp.expE T m (mul64M m x (f64w wHalf))))
        (Exp.expE T m (mul64M m x (f64w wHalf)))
  else div64M m x (add64M m (f64w wOne) (Exp.expE T m (-x)))

/-- The program. -/
def siluIR (T : List (BitVec 64)) : Exp [.f64] .f64 :=
  -- ax: [ax, x]
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (.word 0x7ff0000000000000#64) (v# 0)) (.ofBits64 (.word 0x7ff8000000000000#64)) <|
  .ite (.eq (v# 0) (.word 0#64)) (v# 1) <|
  .ite (.lt64 (.f64 w689) (v# 1)) (v# 1) <|
  .ite (.lt64 (v# 1) (.f64 wM689))
    (.ite (.lt64 (v# 1) (.f64 wM760)) (.f64 0x8000000000000000)
      -- E: [E, ax, x]
      (.let_ "E" (.let_ "" (.mul64 (v# 1) (.f64 wHalf)) (Exp.expEIR T)) <|
        .mul64 (.mul64 (v# 2) (v# 0)) (v# 0)))
    (.div64 (v# 1) (.add64 (.f64 wOne) (.let_ "" (.neg64 (v# 1)) (Exp.expEIR T))))

/-- **The program in the mode `m` is its model.** -/
theorem siluIR_runM (T : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (⟨name, siluIR T⟩ : Fn1D).runM m x = siluD T m x := by
  unfold Fn1D.runM siluIR siluD
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, Exp.expEIR_evalM]

end Mathri.Special.Silu.F64
