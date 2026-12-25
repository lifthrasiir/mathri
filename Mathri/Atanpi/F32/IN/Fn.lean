/-
`mathri_atanpif_in` (docs/atanpif.md): the strict enclosure of `atanpi x = arctan(x)/π` in every
rounding mode, as a MathriIR program and its Lean model. It runs the kernel of `mathri_atanpif_cr`
(`Mathri.Atanpi.atpKerM`) with its exceptions, and takes the binary32 ends of the result
(`Mathri.F32.cpTail2IR`: one comparison and two selects):

    ux = bits(x), ax = ux & 0x7fffffff
    4 ≤ ax < 2^25 (word 0x4c000000), ax = 1.0   [±1/4, ±1/4]
    4 ≤ ax < 0x4c000000                         the ends of the signed kernel (or listed binary64)
    1 ≤ ax ≤ 3                                  [+0, 2^-149] for x > 0, [-2^-149, -0] for x < 0
    ax = 0                                      [x, x]
    2^25 ≤ ax < ∞                               the ends of ±(1/2 - 2^-28), signed
    x = ±∞                                      [±1/2, ±1/2]
    NaN                                         [NaN, NaN]

`atanpi x` is below `2^-149` for the words `1`, `2`, `3` and at least `2^-149` from word `4` on,
where the cell axiom of `mathri_atanpif_cr` applies; `±1` give `±1/4`, a binary32 that the ends of a
binary64 would not enclose, so the test for them is made first.
-/
module

public import Mathri.Atanpi.F32.CR.Fn
public import Mathri.F32.EndsSel
public import Mathri.F32.EndsEx
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR tail2FM tail2IR wordOf)

/-- The ends for the words `1`, `2`, `3` of `|x|`: `[+0, 2^-149]` or `[-2^-149, -0]`. -/
def atpTinyF (ux : BitVec 32) : Ends32 :=
  if ux.toNat < (0x80000000#32).toNat then endsW 0#32 1#32 else endsW 0x80000001#32 0x80000000#32

/-- `atpTinyF`, in the context `[ux, x]`. -/
def atpTinyIR : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.ult (v# 0) (.word 0x80000000#32)) (endsWIR 0#32 1#32)
    (endsWIR 0x80000001#32 0x80000000#32)

/-- The ends of `±1/4`, `±1/2` for the sign of the word `ux`. -/
def atpPmF (ux a b : BitVec 32) : Ends32 :=
  if ux.toNat < (0x80000000#32).toNat then endsW a a else endsW b b

/-- `atpPmF`, in the context `[ux, x]`. -/
def atpPmIR (a b : BitVec 32) : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.ult (v# 0) (.word 0x80000000#32)) (endsWIR a a) (endsWIR b b)

/-- `mathri_atanpif_in` in the mode `m`. -/
noncomputable def atpInF (m : Mode) (W : ACPWords) (E : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  let ux := wordOf x
  if ((ux &&& 0x7fffffff#32) - 4#32).toNat < (0x4bfffffc#32).toNat then
    if (ux &&& 0x7fffffff#32) = 0x3f800000#32 then atpPmF ux 0x3e800000#32 0xbe800000#32
    else F32.cpTail2FM m E ux (atpKerM m W ux)
  else if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (3#32).toNat then atpTinyF ux
  else if (ux &&& 0x7fffffff#32) = 0#32 then (x, x, ())
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    tail2FM m (acpSgn ux (f64w wAtpHalfLo))
  else if (ux &&& 0x7fffffff#32) = 0x7f800000#32 then atpPmF ux 0x3f000000#32 0xbf000000#32
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- The MathriIR of `mathri_atanpif_in`. -/
def atpInIR (W : ACPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "ux" (.note (.rem "Ends of atan(x)/pi.") (.bits (v# 0)))
  (.note (.rem "From word 4 to 2^25: +-1 give +-1/4; else the ends of the kernel value.") <|
  .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 4#32)) (.word 0x4bfffffc#32))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3f800000#32))
      (atpPmIR 0x3e800000#32 0xbe800000#32)
      (F32.cpTail2IR H E (atpKerIR W)))
    (.note (.rem "Words 1..3: below 2^-149. Zeros give themselves.") <|
      .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 3#32)) atpTinyIR
      (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
        (.tcons (v# 1) (.tcons (v# 1) .tnil))
        (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
          (.note (.rem "From 2^25 on: ends beside +-1/2; +-inf give +-1/2; NaN gives NaN.") <|
          .let_ "y" (acpSgnIR (.opq64 (.f64 wAtpHalfLo))) tail2IR)
          (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
            (atpPmIR 0x3f000000#32 0xbf000000#32)
            (endsWIR 0x7fc00000#32 0x7fc00000#32))))))

/-- The program. -/
def atpInFn (W : ACPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, atpInIR W E H⟩

/-! ## The program runs as its model -/

theorem atpInFn_runM (m : Mode) (W : ACPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (atpInFn W E H name).runM m x = ((atpInF m W E x).1, (atpInF m W E x).2.1) := by
  unfold atpInFn Fn1I.runM atpInIR atpInF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.cpTail2IR_evalM m hok, atpKerIR_evalM,
    acpSgnIR_evalM', atpPmIR, atpPmF, atpTinyIR, atpTinyF, endsWIR, endsW, F32.tail2IR_evalM]

end Mathri.Atanpi
