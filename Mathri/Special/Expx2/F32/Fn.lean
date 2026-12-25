/-
The binary64 kernel of `expx2f` as MathriIR and its Lean model, every operation rounding in the
caller's mode `m`, on the word `w` of `a = |x|`:

    a < 2^-13            1 at ±0, else 1 + 2^-40       (the cell above 1)
    a < 0x1.2d6acp3      E ≈ e^(a²)                    a² is exact
    otherwise            2^129                         (past the largest binary32 in every mode)

`Mathri.Exp.expE` is `exp`'s table and polynomial of every mode. No FMA: the program serves both
ladders.
-/
module

public import Mathri.Special.Ndtr.F32.ExpSq
public import Mathri.Special.Expx2.Spec

@[expose] public section

namespace Mathri.Special.Expx2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.Ndtr
open Mathri.Exp (expE expEIR expEIR_evalM)
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- The words of `2^-13` and of the end of the kernel, `0x1.2d6acp3`. -/
def wLo : Nat := 0x39000000
def wHi : Nat := 0x4116b560

/-- The kernel on the word `w` of `|x|`. -/
noncomputable def expx2K (m : Mode) (w : BitVec 32) : Binary64 :=
  if w.toNat < wLo then if w = 0#32 then f64w Erfc.wOne else f64w Erfc.wOneP
  else if w.toNat < wHi then expE T512 m (sqM m w)
  else f64w w129

/-- The kernel, in the context `[w, …]`. -/
def expx2IR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .ite (.ult (v# 0) (.word (BitVec.ofNat 32 wLo)))
    (.opq64 (.ite (.eq (v# 0) (.word 0#32)) (.f64 Erfc.wOne) (.f64 Erfc.wOneP)))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wHi)))
      (.let_ "" sqIR (expEIR T512)) (.opq64 (.f64 w129)))

theorem expx2IR_evalM : KerIR expx2K expx2IR := by
  intro m w x
  simp only [expx2IR, Exp.evalM, Env.get, expEIR_evalM, sqIR_evalM, decide_eq_true_eq]
  rfl

/-- The shape of `expx2f`. -/
def shape : Shape where
  even := true
  wp := 0x7f800000#32
  wm := 0x7f800000#32
  w0 := some 0x3f800000#32
  ovf := true

end Mathri.Special.Expx2
