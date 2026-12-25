/-
The path of the `sinh` programs within some ulp for every argument below `1/16`, zeros and subnormals
included, in one arm:

    z = max(|x|, 2^-40)²;  fma(x, z·p(z), x)            p of `mathri_sinh_cr`: 1/6 + z/120 + …

The clamp keeps `z` from underflowing, where `sinh x` is `x` to the last place, and a zero its sign.
`Mathri.Sinh.smallFn` with `tinyFn` takes two arms; in a vector each costs a branch.
-/
module

public import Mathri.Promise.Far
public import Mathri.Sinh.F64.P0.Hyp
public import Mathri.Sinh.F64.SmallFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- `z·p(z)`. -/
def shLowW (b : Binary64) : Binary64 :=
  let z := b * b
  z * (d64 wS3d + z * (d64 wS5d + z * (d64 wS7d + z * d64 wS9d)))

/-- `sinh` below `1/16`. -/
def shLowF (x : Binary64) : Binary64 := ExecFloat.Binary.fma x (shLowW (coshArg x)) x

/-- The test. -/
def lowShellF {α : Type} (low slow : Binary64 → α) (x : Binary64) : α :=
  if (absW x).toNat < wSmallHi.toNat then low x else slow x

/-- `main` on `lo ≤ |x| < hi`, the polynomial below `1/16`, `slow` elsewhere. -/
def smallShFn (lo hi : BitVec 64) (main slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR lo hi main.body
    (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wSmallHi))
      -- b: [b, x]
      (.let_ (.ite (.lt64 (absIR64 (v# 0)) (.f64 wTinyC)) (.f64 wTinyC) (absIR64 (v# 0)))
      -- z: [z, b, x]
      (.let_ (.mul64 (v# 0) (v# 0))
        (.fma64 (v# 2) (.mul64 (v# 0) (.add64 (.f64 wS3d) (.mul64 (v# 0) (.add64 (.f64 wS5d)
          (.mul64 (v# 0) (.add64 (.f64 wS7d) (.mul64 (v# 0) (.f64 wS9d)))))))) (v# 2))))
      (slow.far slowName (v# 0)))⟩

theorem smallShFn_run (lo hi : BitVec 64) (main slow : Fn1D) (slowName name : String) (x : Binary64) :
    (smallShFn lo hi main slow slowName name).run x =
      quickShellF lo hi main.run (lowShellF shLowF slow.run) x := by
  unfold smallShFn quickShellIR lowShellF shLowF shLowW coshArg quickShellF Fn1D.far Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Sinh
