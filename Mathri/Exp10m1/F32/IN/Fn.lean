/-
`mathri_exp10m1f_in` (docs/exp10m1f.md): the interval version on the kernel of `mathri_exp10m1f_cr`
(`Mathri.Exp10m1.x1KerIR`) inside the shell of the binary32 `b^x - 1` functions
(`Mathri.F32.m1InFn`): `[-1, -1 + 2^-24]` below `-8`, `[largest finite, +∞]` from `0x1.344136p5`
up, `[x, x]` at `±0`, and otherwise the ends of the listed binary64 (the exceptions of
`mathri_exp10m1f_cr`) or of the kernel's. Every operation rounds in the caller's mode.
-/
module

public import Mathri.Exp10m1.F32.Fn
public import Mathri.F32.InM1

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW)

/-- The ends at `±0`: `[x, x]`. -/
def x1ZeroF (ux : BitVec 32) : Ends32 := endsW ux ux

/-- `x1ZeroF`, in the context `[ux, x]`. -/
def x1ZeroIR : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .tcons (.ofBits (v# 0)) (.tcons (.ofBits (v# 0)) .tnil)

/-- The program: the shell `Mathri.F32.m1InFn` around the kernel of `mathri_exp10m1f_cr`, with
`[x, x]` below the word `1` of `|x|` and the thresholds `-8` and `0x1.344136p5`. -/
def x1InFn (W : X1Words) (Ein : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  F32.m1InFn false (x1KerIR W) Ein H 1 x1ZeroIR wXLO wXHI name

/-- The model of `x1InFn` in the mode `m`. -/
def x1InF (m : Mode) (W : X1Words) (Ein : List (Nat × Nat)) : Binary32 → Ends32 :=
  F32.m1InF false m (x1KerM m W) Ein 1 x1ZeroF wXLO wXHI

/-- **The program in the mode `m` is the model.** -/
theorem x1InFn_runM (m : Mode) (W : X1Words) {Ein : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H Ein = true) (name : String) (x : Binary32) :
    (x1InFn W Ein H name).runM m x = ((x1InF m W Ein x).1, (x1InF m W Ein x).2.1) :=
  F32.m1InFn_runM false m (fun x => x1KerIR_evalM m W _ x rfl) (fun _ _ => rfl) hok 1 wXLO wXHI name x

end Mathri.Exp10m1
