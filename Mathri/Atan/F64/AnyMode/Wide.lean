/-
**The binary64 `atan` in every rounding mode on every finite input**: the kernel of `Mathri.Atan.amF` and
`amCR` on
`2^-27 ≤ |x| < 2^54`, and elsewhere no kernel and no branch between the two ends, so that inputs of every
magnitude cost no mispredicted branch:
* `amWF`, faithful, with the ending `Mathri.F64.nudgeDD`: `x` below `2^-27`, `±RN(π/2)` from `2^54` on;
* `amWCR`, rounded: the same value `b`, moved by `2^-60·|b|` in the mode, toward zero from `x`, and away
  from it from `±RN(π/2)`, which is below `π/2`.
-/
module

public import Mathri.Atan.F64.AnyMode.Fn
public import Mathri.F64.Nudge

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-! ## The Lean models -/

/-- Whether `2^-27 ≤ |x| < 2^54`, on the word. -/
def amMid (x : Binary64) : Bool :=
  decide (((bits64 x &&& 0x7fffffffffffffff#64) - 0x3e40000000000000#64).toNat <
    (0x0510000000000000#64).toNat)

/-- Whether `|x| < 2^-27`, on the word. -/
def amLow (x : Binary64) : Bool :=
  decide ((bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat)

/-- What `arctan x` is next to outside of `amMid`: `x`, or `±RN(π/2)`. -/
noncomputable def amEnd (x : Binary64) : Binary64 := if amLow x = true then x else a64Sgn (d64 wPI2h) x

/-- The faithful function. -/
noncomputable def amWF (m : Mode) (x : Binary64) : Binary64 :=
  if amMid x = true then
    let hl := amHL m x
    nudgeDD m hl.1 hl.2
  else amEnd x

/-- `-2^-60`. -/
def wAmDn : Nat := 0xbc30000000000000

/-- `2^-60`. -/
def wAmUp : Nat := 0x3c30000000000000

/-- `amEnd`, moved by `2^-60` of itself in the mode, in the direction of `arctan x`. -/
noncomputable def amStep (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (amEnd x) (if amLow x = true then d64 wAmDn else d64 wAmUp) (amEnd x) m

/-- The rounded function, or NaN. -/
noncomputable def amWCR (m : Mode) (x : Binary64) : Binary64 :=
  if amMid x = true then amCR m x else amStep m x

/-! ## The programs, on `[x]` -/

/-- `amMid`. -/
def amMidIR {Γ : List Ty} : Exp (.f64 :: Γ) .bool :=
  .ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3e40000000000000#64))
    (.word 0x0510000000000000#64)

/-- `amLow`. -/
def amLowIR {Γ : List Ty} : Exp (.f64 :: Γ) .bool :=
  .ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3e40000000000000#64)

/-- `amEnd`. -/
def amEndIR : Exp [.f64] .f64 :=
  .note (.rem "Below 2^-27 atan x rounds to x or its neighbour, from 2^54 on to +-pi/2 or its neighbour.") <|
  .let_ "end" (amSgnIR (.f64 wPI2h) (v# 0)) (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
    (.word 0x3e40000000000000#64)) (v# 1) (v# 0))

/-- The faithful program. -/
def amWFn (name : String) : Fn1D := ⟨name,
  .ite (.expect amMidIR true) (amHLCall (v# 0) nudgeDDIR) amEndIR⟩

theorem amWFn_runM (name : String) (m : Mode) (x : Binary64) : (amWFn name).runM m x = amWF m x := by
  unfold amWFn Fn1D.runM amWF amEnd amMid amLow
  simp only [Exp.evalM, Env.get, amMidIR, amEndIR, amSgnIR, amHLCall_evalM, nudgeDDIR_evalM]
  rfl

/-- The rounded program. -/
def amWCRFn (name : String) : Fn1D := ⟨name,
  .ite (.expect amMidIR true) (amHLCall (v# 0) (zivDDIR wAmE))
    (.note (.rem "atan x is next to x below 2^-27, on the side of zero, and to +-RN(pi/2) from 2^54 on, on\n\
        the other side: a move by 2^-60 of it rounds as atan x in the directed modes.") <|
      .let_ "tiny" amLowIR
      (.let_ "end" (amSgnIR (.f64 wPI2h) (v# 1))
      (.let_ "b" (.ite (v# 1) (v# 2) (v# 0))
      (.let_ "c" (.ite (v# 2) (.f64 wAmDn) (.f64 wAmUp))
        (.fma64 (v# 1) (v# 0) (v# 1))))))⟩

theorem amWCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (amWCRFn name).runM m x = amWCR m x := by
  unfold amWCRFn Fn1D.runM amWCR amCR amStep amEnd amMid amLow
  simp only [Exp.evalM, Env.get, amMidIR, amLowIR, amSgnIR, amHLCall_evalM, zivDDIR_evalM]
  rfl

end Mathri.Atan
