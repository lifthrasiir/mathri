/-
`mathri_erfcxf_in` on the kernel of `mathri_erfcxf_cr` (`Mathri.Special.Erfcx.valM`), in every rounding
mode, as a MathriIR program and its Lean model:

    ux = bits(x); ax = ux & 0x7fffffff
    ax = 0                         [1, 1]
    x ≤ -0x1.2c3cbep+3, finite     [M, +∞]        M the largest finite binary32
    ax < +∞ otherwise              the ends of the binary64 listed for `ux` among the exceptions of
                                   the `_cr` program, or of the kernel value
                                   (`Mathri.Erfc.erfcEnds`)
    +∞                             [+0, +0]
    -∞                             [+∞, +∞]
    NaN                            [NaN, NaN]
-/
module

public import Mathri.Special.Erfcx.F32.Fn
public import Mathri.Erfc.F32.IN.CellFn

@[expose] public section

namespace Mathri.Special.Erfcx

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR)
open Mathri.Erfc (ErfcWords erfcZ erfcEnds erfcTailIR erfcTailIR_evalM)

/-- The model of `mathri_erfcxf_in` in the mode `m`. -/
noncomputable def inF (m : Mode) (WE : Erf.ErfWords) (TE : List (BitVec 64)) (W : ErfcWords)
    (X : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if ux &&& 0x7fffffff#32 = 0#32 then endsW 0x3f800000#32 0x3f800000#32
    else if (0xc1161e5e#32).toNat < ux.toNat then endsW 0x7f7fffff#32 0x7f800000#32
    else erfcEnds m (erfcZ X ux (valM m WE TE W ux))
  else
    if ux = 0x7f800000#32 then endsW 0#32 0#32
    else if ux = 0xff800000#32 then endsW 0x7f800000#32 0x7f800000#32
    else endsW 0x7fc00000#32 0x7fc00000#32

/-- The MathriIR of `mathri_erfcxf_in`. -/
def inIR (WE : Erf.ErfWords) (TE : List (BitVec 64)) (W : ErfcWords) (X : List (Nat × Nat))
    (H : ExHash) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
      (endsWIR 0x3f800000#32 0x3f800000#32)
      (.ite (.ult (.word 0xc1161e5e#32) (v# 0)) (endsWIR 0x7f7fffff#32 0x7f800000#32)
        (erfcTailIR H X (valIR WE TE W))))
    (.ite (.eq (v# 0) (.word 0x7f800000#32)) (endsWIR 0#32 0#32)
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (endsWIR 0x7f800000#32 0x7f800000#32)
        (endsWIR 0x7fc00000#32 0x7fc00000#32))))

/-- The program. -/
def inFn (WE : Erf.ErfWords) (TE : List (BitVec 64)) (W : ErfcWords) (X : List (Nat × Nat))
    (H : ExHash) (name : String) : Fn1I :=
  ⟨name, inIR WE TE W X H⟩

/-- **The program in the mode `m` is the model.** -/
theorem inFn_runM (m : Mode) (WE : Erf.ErfWords) (TE : List (BitVec 64)) (W : ErfcWords)
    {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true) (name : String)
    (x : Binary32) :
    (inFn WE TE W X H name).runM m x = ((inF m WE TE W X x).1, (inF m WE TE W X x).2.1) := by
  unfold inFn Fn1I.runM inIR inF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, erfcTailIR_evalM m hok, valIR_evalM, endsWIR,
    endsW]

end Mathri.Special.Erfcx
