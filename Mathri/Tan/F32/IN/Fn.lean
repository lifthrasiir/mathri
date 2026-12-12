/-
`tanf_in` as a MathriIR program: the binary64 quotient of `mathri_tanf_cr` (`Mathri.Tan.F32.Fn`,
`tfMainQ`) in the interval shell of `Mathri.Sin.F32.IN.Fn`. Its tiny path is `[x, x⁺]` for `x > 0`
and `[x⁻, x]` for `x < 0` (`tan x` lies strictly between `x` and its neighbour away from zero),
`[x, x]` at `±0`.
-/
import Mathri.Tan.F32.Fn
import Mathri.Sin.F32.IN.Fn

namespace Mathri.Tan

open Mathri.Sin Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The tiny path of `tan`: `[x, x]` at `±0`, `[x, x⁺]` for `x > 0`, `[x⁻, x]` for `x < 0`. -/
def tanTinyF (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32).toNat < (1#32).toNat then endsW ux ux
  else if ux.toNat < (0x80000000#32).toNat then endsW ux (ux + 1#32)
  else endsW (ux + 1#32) ux

/-- `tanTinyF`, in the context `[ax, ux, x]`. -/
def tanTinyIR : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.ult (v# 0) (.word 1#32)) (.tcons (.ofBits (v# 1)) (.tcons (.ofBits (v# 1)) .tnil))
    (.ite (.ult (v# 1) (.word 0x80000000#32))
      (.tcons (.ofBits (v# 1)) (.tcons (.ofBits (.iadd (v# 1) (.word 1#32))) .tnil))
      (.tcons (.ofBits (.iadd (v# 1) (.word 1#32))) (.tcons (.ofBits (v# 1)) .tnil)))

theorem tanTinyIR_eval (ux : BitVec 32) (x : Binary32) :
    tanTinyIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ux &&& 0x7fffffff#32) (.cons ux (.cons x .nil))) = tanTinyF ux := by
  simp only [tanTinyIR, tanTinyF, Exp.evalP, Env.get, decide_eq_true_eq, endsW]

/-- The binary64 quotient of `mathri_tanf_cr`, in the context `[ax, ux, x]`. -/
def tfQVIR (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .ite (.lt (.abs (v# 2)) (.f32 0x49800000)) (tfFastIR W) (tfSlowIR W)

theorem tfQVIR_eval (W : CRWords) (x : Binary32) :
    (tfQVIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) := by
  simp only [tfQVIR, Exp.evalP, Env.get, tfFastIR_eval, tfSlowIR_eval, decide_eq_true_eq]
  unfold tfMainQ
  rfl

/-- The program of `tanf_in` around the words `W`. -/
def tanInFn (W : CRWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, trigInShellIR true tanTinyIR (tfQVIR W) ex H⟩

end Mathri.Tan
