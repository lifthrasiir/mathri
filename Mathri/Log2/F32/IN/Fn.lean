/-
The shell of the binary32 interval versions `log2f_in` and `logf_in` around a binary64 kernel, as
`l2Shell` is the shell of `log2f` and `logf`, with both ends:

    x positive finite        the listed ends for an exception, else the ends from the kernel value
                             (`F32.tailF`)
    x = ±0                   [-∞, -∞]
    x = +∞                   [+∞, +∞]
    otherwise (x < 0, NaN)   [NaN, NaN]

At `x = 1` the kernel's value is `0`, so the ends are `[+0, +0]`: the instances check it by running
the program (`l2InOneOK`).
-/
module

public import Mathri.Log2.F32.Fn
public import Mathri.F32.EndsEx

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR inTailF inTailIR inTailIR_eval)

/-- The whole interval function around a kernel `ker`, with the exceptions `ex`. -/
def l2InShell (ker : Binary32 → Binary64) (ex : List (BitVec 32 × BitVec 32))
    (x : Binary32) : Ends32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat then
    inTailF ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ker x)
  else if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (1#32).toNat then
    endsW 0xff800000#32 0xff800000#32
  else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 then
    endsW 0x7f800000#32 0x7f800000#32
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- The whole program around a kernel `ker` (in the context `[ux, x]`), as `l2InShell`. -/
def l2InShellIR (ker : Exp [.u32, .f32] .f64) (ex : List (BitVec 32 × BitVec 32))
    (H : ExHash := .empty) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ (.bits (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
    (.let_ ker (inTailIR .zero H ex))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32))
      (endsWIR 0xff800000#32 0xff800000#32)
      (.ite (.eq (v# 0) (.word 0x7f800000#32))
        (endsWIR 0x7f800000#32 0x7f800000#32)
        (endsWIR 0x7fc00000#32 0x7fc00000#32))))

theorem l2InShellIR_eval {ker : Exp [.u32, .f32] .f64} {kerF : Binary32 → Binary64}
    (hk : ∀ (ux : BitVec 32) (x : Binary32),
      ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF x)
    (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) (x : Binary32) :
    (l2InShellIR ker ex H).eval (.cons x .nil) = l2InShell kerF ex x := by
  unfold Exp.eval l2InShellIR
  simp only [Exp.evalP, Env.get, inTailIR_eval, decide_eq_true_eq, hk]
  rfl

end Mathri.Log2
