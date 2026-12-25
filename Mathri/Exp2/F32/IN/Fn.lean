/-
The shell of the binary32 interval versions `exp2f_in` and `expf_in` around a binary64 kernel, as
`e2FG` is the shell of `exp2f` and `expf`, with both ends:

    x not finite             → [+∞, +∞], [+0, +0] for -∞, [NaN, NaN]
    x ≥ hi                   → [largest finite, +∞]
    x < lo                   → [+0, 2^-149]
    |x| < 2^-24              → [1, 1] for ±0, [1, 1 + 2^-23] for x > 0, [1 - 2^-24, 1] for x < 0
    ux listed in `ex`        → the listed ends
    otherwise                → the ends from the kernel value (`F32.tailF`)

Near 0 the result lies within the kernel's error bound of 1, which the strict
table-maker's-dilemma axioms exclude (`Mathri.TMD.ExpfInTMD`); it lies strictly between 1 and its
neighbour on the side of `x`.
-/
module

import Mathri.Exp2.F32.Fn
public import Mathri.F32.EndsEx

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR inTailF inTailIR inTailIR_eval)

/-- The ends near 0, from the word of `x`. -/
def e2TinyF (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32).toNat < (1#32).toNat then endsW 0x3f800000#32 0x3f800000#32
  else if ux.toNat < (0x80000000#32).toNat then endsW 0x3f800000#32 0x3f800001#32
  else endsW 0x3f7fffff#32 0x3f800000#32

/-- The whole interval function around a kernel `ker`, with the thresholds `hi` and `lo` of `e2FG`
and the exceptions `ex`. -/
def e2InFG (hi lo : Nat) (ker : Binary32 → Binary64)
    (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) : Ends32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if x < (ExecFloat.Binary.ofNatBits hi : Binary32) then
      if x < (ExecFloat.Binary.ofNatBits lo : Binary32) then endsW 0#32 1#32
      else if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x33800000 : Binary32) then
        e2TinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      else inTailF ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ker x)
    else endsW 0x7f7fffff#32 0x7f800000#32
  else
    if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 then
      endsW 0x7f800000#32 0x7f800000#32
    else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0xff800000#32 then endsW 0#32 0#32
    else endsW 0x7fc00000#32 0x7fc00000#32

/-! ## The program -/

/-- The ends near 0, in the context `[ux, x]`. -/
def e2TinyIR : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "Ends of 2^x for |x| < 2^-24: [1, 1] at zero,") <|
  .note (.rem "else 1 and its neighbour on the side of x.") <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (endsWIR 0x3f800000#32 0x3f800000#32)
    (.ite (.ult (v# 0) (.word 0x80000000#32)) (endsWIR 0x3f800000#32 0x3f800001#32)
      (endsWIR 0x3f7fffff#32 0x3f800000#32))

/-- The whole program around a kernel `ker` (in the context `[ux, x]`), as `e2InFG`. -/
def e2InIRG (hi lo : Nat) (ker : Exp [.u32, .f32] .f64)
    (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "ux" (.bits (v# 0))
  (.note (.rem "Interval version of 2^x: special values and thresholds") <|
    .note (.rem "first; else the binary64 kernel y and the two ends from it.") <|
    .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (v# 1) (.f32 hi))
      (.ite (.lt (v# 1) (.f32 lo)) (endsWIR 0#32 1#32)
        (.ite (.lt (.abs (v# 1)) (.f32 0x33800000)) e2TinyIR
          (.let_ "y" ker (inTailIR .zero H ex))))
      (endsWIR 0x7f7fffff#32 0x7f800000#32))
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (endsWIR 0x7f800000#32 0x7f800000#32)
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (endsWIR 0#32 0#32)
        (endsWIR 0x7fc00000#32 0x7fc00000#32))))

private theorem e2TinyIR_eval (ux : BitVec 32) (x : Binary32) :
    e2TinyIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2TinyF ux := by
  simp only [e2TinyIR, e2TinyF, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem e2InIRG_eval (hi lo : Nat) {ker : Exp [.u32, .f32] .f64} {kerF : Binary32 → Binary64}
    (hk : ∀ (ux : BitVec 32) (x : Binary32),
      ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF x)
    (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) (x : Binary32) :
    (e2InIRG hi lo ker ex H).eval (.cons x .nil) = e2InFG hi lo kerF ex x := by
  unfold Exp.eval e2InIRG
  simp only [Exp.evalP, Env.get, inTailIR_eval, e2TinyIR_eval, decide_eq_true_eq, hk]
  rfl

end Mathri.Exp2
