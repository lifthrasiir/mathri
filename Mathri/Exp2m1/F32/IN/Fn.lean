/-
`mathri_exp2m1f_in` (docs/exp2m1f.md): the interval version on the kernel of `mathri_exp2m1f_cr`
(`Mathri.Exp2m1.kerIR`), as a MathriIR program and its Lean model in the mode `m`:

    ux = bits(x), ax = ux & 0x7fffffff
    x not finite         → [+∞, +∞], [-1, -1] for -∞, [NaN, NaN]
    x ≥ 128              → [largest finite, +∞]
    x ≤ -25              → [-1, -1 + 2^-24]          (2^x - 1 in (-1, -1 + 2^-25])
    ax < 2               → [x, x] at ±0, [+0, 2^-149] at 2^-149, [-2^-149, -0] at -2^-149
    otherwise            → the ends (`Mathri.F32.tail3FM`) of ux listed in Ein ? its binary64
                                                                     : the kernel's binary64

Every operation rounds in the caller's mode `m`.
-/
module

public import Mathri.Exp2m1.F32.Fn
public import Mathri.F32.InM1
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW)

/-- `-0x1.8ffffep4`, the least binary32 above `-25`. -/
def wM25p : Nat := 0xc1c7ffff

/-- The ends at `|x| < 2^-148`: `[x, x]` at `±0`, `[+0, 2^-149]` at `2^-149`, `[-2^-149, -0]` at
`-2^-149`, where `|2^x - 1| = log 2·2^-149·(1 + …)` lies below `2^-149`. -/
def e2m1fSubF (ux : BitVec 32) : Ends32 :=
  if ux.toNat < (0x80000000#32).toNat then endsW 0#32 ux else endsW ux 0x80000000#32

/-- `e2m1fSubF`, in the context `[ux, x]`. -/
def e2m1fSubIR : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.ult (v# 0) (.word 0x80000000#32))
    (.tcons (.ofBits (.word 0#32)) (.tcons (.ofBits (v# 0)) .tnil))
    (.tcons (.ofBits (v# 0)) (.tcons (.ofBits (.word 0x80000000#32)) .tnil))

/-- The program: the shell `Mathri.F32.m1InFn` around the kernel of `mathri_exp2m1f_cr`, with the
ends of `e2m1fSubF` below the word `2` of `|x|` and the thresholds `-0x1.8ffffep4` and `128`. -/
def e2m1fInFn (Ein : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  F32.m1InFn true kerIR Ein H 2 e2m1fSubIR wM25p wHi name

/-- The model of `e2m1fInFn` in the mode `m`. -/
noncomputable def e2m1fInF (m : Mode) (Ein : List (Nat × Nat)) : Binary32 → Ends32 :=
  F32.m1InF true m (kerM m) Ein 2 e2m1fSubF wM25p wHi

private theorem kerIR_evalM' (m : Mode) (ux : BitVec 32) (x : Binary32) :
    kerIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wTiny32).toNat then tinyM m (extM m x)
      else mainM m (extM m x) := by
  simp only [kerIR, tinyIR, mainIR, Exp.evalM, Env.get, p2IR_evalM, decide_eq_true_eq]
  rfl

private theorem e2m1fSubIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    e2m1fSubIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2m1fSubF ux := by
  unfold e2m1fSubIR e2m1fSubF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

/-- **The program in the mode `m` is the model.** -/
theorem e2m1fInFn_runM (m : Mode) {Ein : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H Ein = true) (name : String) (x : Binary32) :
    (e2m1fInFn Ein H name).runM m x = ((e2m1fInF m Ein x).1, (e2m1fInF m Ein x).2.1) := by
  refine F32.m1InFn_runM true m (fun x => ?_) (e2m1fSubIR_evalM m) hok 2 wM25p wHi name x
  rw [kerIR_evalM']
  rfl

end Mathri.Exp2m1
