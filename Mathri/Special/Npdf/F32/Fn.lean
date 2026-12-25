/-
The binary64 kernel of `npdff` as MathriIR and its Lean model, every operation rounding in the
caller's mode `m`, on the word `w` of `a = |x|`:

    a < 2^-13            C ≈ 1/√(2π)                   (in the cell of the exact value)
    a < 0x1.dp3          E·C,  E ≈ e^(-a²/2)           a²/2 is exact
    otherwise            2^-200                        (0 or the least subnormal, in the mode)

`Mathri.Exp.expE` is `exp`'s table and polynomial of every mode. No FMA: the program serves both
ladders.
-/
module

public import Mathri.Special.Ndtr.F32.ExpSq
public import Mathri.Special.Npdf.Spec

@[expose] public section

namespace Mathri.Special.Npdf

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.Ndtr
open Mathri.Exp (expE expEIR expEIR_evalM)
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- The words of `2^-13` and of the end of the kernel, `0x1.dp3`. -/
def wLo : Nat := 0x39000000
def wHi : Nat := 0x41680000

/-- `1/√(2π)` rounded to nearest. -/
def wC : Nat := 0x3fd9884533d43651

/-- The kernel on the word `w` of `|x|`. -/
noncomputable def npdfK (m : Mode) (w : BitVec 32) : Binary64 :=
  if w.toNat < wLo then f64w wC
  else if w.toNat < wHi then mul64M m (expE T512 m (hsqM m w)) (f64w wC)
  else f64w Erfc.wTiny64

/-- The kernel, in the context `[w, …]`. -/
def npdfIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .ite (.ult (v# 0) (.word (BitVec.ofNat 32 wLo)))
    (.opq64 (.f64 wC))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wHi)))
      (.mul64 (.let_ "" hsqIR (expEIR T512)) (.f64 wC)) (.opq64 (.f64 Erfc.wTiny64)))

theorem npdfIR_evalM : KerIR npdfK npdfIR := by
  intro m w x
  simp only [npdfIR, Exp.evalM, Env.get, expEIR_evalM, hsqIR_evalM, decide_eq_true_eq]
  rfl

/-- The shape of `npdff`. -/
def shape : Shape where
  even := true
  wp := 0#32
  wm := 0#32
  w0 := none
  ovf := false

end Mathri.Special.Npdf
