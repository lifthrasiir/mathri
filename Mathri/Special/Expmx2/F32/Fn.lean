/-
The binary64 kernel of `expmx2f` as MathriIR and its Lean model, every operation rounding in the
caller's mode `m`, on the word `w` of `a = |x|`:

    a < 2^-13            1 at ±0, else 1 - 2^-40       (the cell below 1)
    a < 0x1.48p3         E ≈ e^(-a²)                   a² is exact
    otherwise            2^-200                        (0 or the least subnormal, in the mode)

`Mathri.Exp.expE` is `exp`'s table and polynomial of every mode. No FMA: the program serves both
ladders.
-/
module

public import Mathri.Special.Ndtr.F32.ExpSq
public import Mathri.Special.Expmx2.Spec

@[expose] public section

namespace Mathri.Special.Expmx2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.Ndtr
open Mathri.Exp (expE expEIR expEIR_evalM)
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- The words of `2^-13` and of the end of the kernel, `0x1.48p3`. -/
def wLo : Nat := 0x39000000
def wHi : Nat := 0x41240000

/-- The kernel on the word `w` of `|x|`. -/
noncomputable def expmx2K (m : Mode) (w : BitVec 32) : Binary64 :=
  if w.toNat < wLo then if w = 0#32 then f64w Erfc.wOne else f64w Erf.wOneM
  else if w.toNat < wHi then expE T512 m (-(sqM m w))
  else f64w Erfc.wTiny64

/-- The kernel, in the context `[w, …]`. -/
def expmx2IR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .ite (.ult (v# 0) (.word (BitVec.ofNat 32 wLo)))
    (.opq64 (.ite (.eq (v# 0) (.word 0#32)) (.f64 Erfc.wOne) (.f64 Erf.wOneM)))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wHi)))
      (.let_ "" (.neg64 sqIR) (expEIR T512)) (.opq64 (.f64 Erfc.wTiny64)))

theorem expmx2IR_evalM : KerIR expmx2K expmx2IR := by
  intro m w x
  simp only [expmx2IR, Exp.evalM, Env.get, expEIR_evalM, sqIR_evalM, decide_eq_true_eq]
  rfl

/-- The shape of `expmx2f`. -/
def shape : Shape where
  even := true
  wp := 0#32
  wm := 0#32
  w0 := some 0x3f800000#32
  ovf := false

end Mathri.Special.Expmx2
