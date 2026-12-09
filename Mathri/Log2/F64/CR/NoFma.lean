/-
The FMA-free variant of the correctly rounded binary64 `log2`: the accurate path alone.

    the shell of `Mathri.Log2.F64.Fn` (`l64Shell`), and on a finite `x > 0`:
      x' = x·2^52 if x is subnormal, else x
      the accurate path on the word of x', its sign bit set when x was scaled

The fast path needs FMA for its exact products (`zl`, `ul`, `tl`); the accurate path works on
integers only, and its promise (`L64AccSpec`) is the whole function's on `x > 0`. Correctly rounded
under the axiom `Mathri.TMD.log2_tmd` (`l64AccOnlyFn_spec`), and slow: every input takes the
accurate path.
-/
import Mathri.Log2.F64.CR.Spec

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The main path: the accurate path on the word of the scaled input. -/
def l64AccOnlyMainF (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)

/-- The main path as a program, on `[ux, x]`. -/
def l64AccOnlyMainIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.u64, .f64] .f64 :=
  .let_ (.ite (.ult (.var .zero) (.word wMinN)) (.mul64 (.var (.succ .zero)) (.f64 w2p52))
    (.var (.succ .zero)))
  -- [x', ux, x]
  (.let_ (.or (.bits64 (.var .zero))
      (.ite (.ult (.var (.succ .zero)) (.word wMinN)) (.word 0x8000000000000000#64) (.word 0#64)))
    (acc _))

theorem l64AccOnlyMainIR_eval {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (x : Binary64) :
    (l64AccOnlyMainIR acc).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      l64AccOnlyMainF accF x := by
  unfold AccIR64 at hacc
  simp only [l64AccOnlyMainIR, l64AccOnlyMainF, l64Pre, Exp.evalP, Env.get, decide_eq_true_eq,
    hacc]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte]

/-- The whole function. -/
def l64AccOnlyFn (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, l64ShellIR (l64AccOnlyMainIR acc)⟩

theorem l64AccOnlyFn_run {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (name : String) (x : Binary64) :
    (l64AccOnlyFn acc name).run x = l64Shell (l64AccOnlyMainF accF) x :=
  l64ShellIR_eval (fun x => l64AccOnlyMainIR_eval hacc x) x

/-- **Correctly rounded**, from the promise of the accurate path. -/
theorem l64AccOnlyFn_spec {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (hA : L64AccSpec accF)
    (name : String) : Log2Spec64CR (l64AccOnlyFn acc name).run := by
  rw [show (l64AccOnlyFn acc name).run = l64Shell (l64AccOnlyMainF accF) from
    funext (l64AccOnlyFn_run hacc name)]
  refine ⟨fun x hx hpos => ?_, l64Shell_ends _⟩
  rw [l64Shell_pos _ hx hpos]
  exact hA x hx hpos

end Mathri.Log2
