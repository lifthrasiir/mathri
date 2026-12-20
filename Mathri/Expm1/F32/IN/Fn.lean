/-
`mathri_expm1f_in` (docs/expm1f.md): the interval version on the kernel of `mathri_expm1f_cr`
(`Mathri.Expm1.crSmallIR` below `2^-10`, `Mathri.Expm1.crKerIR` above, without the one exception
of `_cr`) inside the shell of the binary32 `b^x - 1` functions (`Mathri.F32.m1InFn`):
`[-1, -1 + 2^-24]` from `-18` down, `[largest finite, +∞]` from `0x1.62e43p6` up, `[x, x]` at `±0`,
`[x, x⁺]` (`x⁺` the neighbour towards zero for a negative `x`) for `0 < |x| < 2^-25`, and
otherwise the ends of the listed binary64 or of the kernel's. Every operation rounds in the
caller's mode.
-/
module

public import Mathri.Expm1.F32.CR.Fn
public import Mathri.F32.InM1

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Sinh Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW)

/-- `-0x1.1ffffep4`, the least binary32 above `-18`. -/
def wLoN : Nat := 0xc18fffff

/-- The kernel's binary64 for `2^-25 ≤ |x|`: the polynomial below `2^-10`, else `crKerM`. -/
def e1KerM (m : Mode) (W : HCPWords) (x : Binary32) : Binary64 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wCSmall).toNat then crSmallM m (extM m x)
  else crKerM m W ux

/-- `e1KerM`, in the context `[ux, x]`. -/
def e1KerIR (W : HCPWords) : Exp [.u32, .f32] .f64 :=
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wCSmall)))
    crSmallIR (crKerIR W)

/-- The ends below `2^-25`: `[x, x]` at `±0`, else `x` and its neighbour towards zero for `x < 0`,
away from zero for `x > 0` (`e^x - 1` lies within `x²` above `x`). -/
def e1TinyF (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32).toNat < (1#32).toNat then endsW ux ux
  else if ux.toNat < (0x80000000#32).toNat then endsW ux (ux + 1#32)
  else endsW ux (ux - 1#32)

/-- `e1TinyF`, in the context `[ux, x]`. -/
def e1TinyIR : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32))
    (.tcons (.ofBits (v# 0)) (.tcons (.ofBits (v# 0)) .tnil))
    (.ite (.ult (v# 0) (.word 0x80000000#32))
      (.tcons (.ofBits (v# 0)) (.tcons (.ofBits (.iadd (v# 0) (.word 1#32))) .tnil))
      (.tcons (.ofBits (v# 0)) (.tcons (.ofBits (.isub (v# 0) (.word 1#32))) .tnil)))

/-- The program: the shell `Mathri.F32.m1InFn` around the kernel of `mathri_expm1f_cr`, with the
ends of `e1TinyF` below `2^-25` and the thresholds `-0x1.1ffffep4` and `0x1.62e43p6`. -/
def e1InFn (W : HCPWords) (Ein : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  F32.m1InFn false (e1KerIR W) Ein H wCTiny e1TinyIR wLoN wCHi name

/-- The model of `e1InFn` in the mode `m`. -/
def e1InF (m : Mode) (W : HCPWords) (Ein : List (Nat × Nat)) : Binary32 → Ends32 :=
  F32.m1InF false m (e1KerM m W) Ein wCTiny e1TinyF wLoN wCHi

private theorem crKerIR_evalM' (m : Mode) (W : HCPWords) (ux : BitVec 32) (x : Binary32) :
    (crKerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      crKerM m W ux := by
  cases hW : W.fma <;>
  · simp only [crKerIR, crCoreIR, hcpPolyIR, crKerM, hcpEmOf, hcpPolyM, hcpPolyFM, hcpPolyNM, hW,
      Bool.false_eq_true, ite_true, ite_false, Exp.evalM, Env.get]
    rfl

private theorem e1KerIR_evalM (m : Mode) (W : HCPWords) (x : Binary32) :
    (e1KerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = e1KerM m W x := by
  unfold e1KerIR e1KerM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, crKerIR_evalM']
  rfl

private theorem e1TinyIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    e1TinyIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e1TinyF ux := by
  unfold e1TinyIR e1TinyF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

/-- **The program in the mode `m` is the model.** -/
theorem e1InFn_runM (m : Mode) (W : HCPWords) {Ein : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H Ein = true) (name : String) (x : Binary32) :
    (e1InFn W Ein H name).runM m x = ((e1InF m W Ein x).1, (e1InF m W Ein x).2.1) :=
  F32.m1InFn_runM false m (e1KerIR_evalM m W) (e1TinyIR_evalM m) hok wCTiny wLoN wCHi name x

end Mathri.Expm1
