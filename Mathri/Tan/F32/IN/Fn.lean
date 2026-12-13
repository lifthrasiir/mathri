/-
`tanf_in` as a MathriIR program: the binary64 quotient of `mathri_tanf_cr` (`Mathri.Tan.F32.Fn`,
`tfMainQ`) in the interval shell of `Mathri.Sin.F32.IN.Fn`. Its tiny path is `[x, x⁺]` for `x > 0`
and `[x⁻, x]` for `x < 0` (`tan x` lies strictly between `x` and its neighbour away from zero),
`[x, x]` at `±0`.
-/
module

public import Mathri.Tan.F32.Fn
public import Mathri.F32.InShell

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (absInShellIR tinyAboveIR)
open Mathri.F32 (Ends32 endsW)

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
  ⟨name, absInShellIR true tinyAboveIR (tfQVIR W) ex H⟩

end Mathri.Tan
