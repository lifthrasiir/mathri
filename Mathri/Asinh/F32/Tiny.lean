/-
What the programs of the binary32 `acoshf` and `atanhf` around the half-angle kernels share: the test on the
tiny inputs (`tinyIR`), where a program gives `x` itself (`TinyId`), and another program called as a cold
function (`coldFn`).
-/
module

public import Mathri.Asinh.F32.HalfOps
public import Mathri.Asinh.Ite
public import Mathri.Asinh.Spec
public import Mathri.F32.Word
public import Mathri.IR.Cold
import Mathri.Asinh.F32.Pn.Wrap

@[expose] public section

namespace Mathri.Asinh.F32

open Mathri.Log2 (d32)
open Mathri.IR Mathri.F32 FloatLib.Floats

/-- `g` as a cold function alone. -/
def coldFn (g : Fn1) (cold : String) : Fn1 := ⟨cold, g.cold cold (v# 0)⟩

theorem coldFn_run (g : Fn1) (cold : String) (x : Binary32) : (coldFn g cold).run x = g.run x := rfl

theorem coldFn_asinh {g : Fn1} {p : ℤ} (hg : AsinhSpec32 g.run p) (cold : String) :
    AsinhSpec32 (coldFn g cold).run p := hg

theorem coldFn_acosh {g : Fn1} {p : ℤ} (hg : AcoshSpec32 g.run p) (cold : String) :
    AcoshSpec32 (coldFn g cold).run p := hg

theorem coldFn_atanh {g : Fn1} {p : ℤ} (hg : AtanhSpec32 g.run p) (cold : String) :
    AtanhSpec32 (coldFn g cold).run p := hg

/-- A program in line. -/
theorem body_eval (g : Fn1) (x : Binary32) :
    g.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = g.run x := rfl

/-! ## The tiny inputs -/

/-- `|x| < w`, by the words. -/
def tinyIR (w : BitVec 32) : Exp [.f32] .bool :=
  .ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word w)

theorem tinyIR_eval (w : BitVec 32) (x : Binary32) :
    (tinyIR w).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      decide (ExecFloat.Binary.toNatBits x % 2 ^ 31 < w.toNat) := by
  rw [← ah_ax_eq]
  simp only [tinyIR, Exp.evalP, Env.get]

/-- `g` gives `x` on the tiny inputs. -/
def TinyId (g : Fn1) : Prop := ∀ x, ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 → g.run x = x

end Mathri.Asinh.F32
