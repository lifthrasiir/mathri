/-
The FMA-free variant of the correctly rounded binary64 `exp2`: the accurate path alone.

    the shell of `Mathri.Exp2.F64.Fn` (`e64ShellG`), and on finite `x` in range with |x| ≥ 2^-56:
      the accurate path on the word of x

The fast path needs FMA for `tl`; the accurate path works on integers only, and its promise
(`E64AccSpec`) is the whole function's on the inputs the shell leaves it. Correctly rounded under
the axiom `Mathri.TMD.exp2_tmd` (`e64AccOnlyFn_spec`), and slow: every input takes the accurate
path. `Mathri.Exp.F64.CR.NoFma` runs the same shell with `exp`'s thresholds.
-/
import Mathri.Exp2.F64.CR.Spec

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The main path: the accurate path on the word of `x`. -/
def e64AccOnlyMainF (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))

/-- The main path as a program, on `[x, ax, ux, x]`. -/
def e64AccOnlyMainIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp MainCtx .f64 :=
  .let_ (.var (.succ (.succ .zero))) (acc _)

/-- The whole function, with the thresholds `hi` and `lo` of `e64ShellG`. -/
def e64AccOnlyFn (hi lo : BitVec 64) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (name : String) : Fn1D :=
  ⟨name, e64ShellIRG hi lo (e64AccOnlyMainIR acc)⟩

theorem e64AccOnlyFn_run (hi lo : BitVec 64) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) (name : String) (x : Binary64) :
    (e64AccOnlyFn hi lo acc name).run x = e64ShellG hi lo (e64AccOnlyMainF accF) x :=
  e64ShellIRG_eval hi lo (fun x ax => by
    unfold AccIR at hacc
    simp only [e64AccOnlyMainIR, e64AccOnlyMainF, Exp.evalP, Env.get, hacc]) x

/-- **Correctly rounded**, from the promise of the accurate path. -/
theorem e64AccOnlyFn_spec {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) (hA : E64AccSpec accF)
    (name : String) : Exp2Spec64CR (e64AccOnlyFn wHi64 wLo64 acc name).run := by
  rw [show (e64AccOnlyFn wHi64 wLo64 acc name).run = e64Shell (e64AccOnlyMainF accF) from
    funext (e64AccOnlyFn_run wHi64 wLo64 hacc name)]
  refine ⟨fun x hx hhi => ?_, e64Shell_ends _⟩
  rcases e64Shell_fin (e64AccOnlyMainF accF) hx hhi with ⟨hl, he⟩ | ⟨ht, he⟩ | ⟨hl, ht, he⟩
  · rw [he, roundAt_two_rpow_m1075 hl]; exact zero64_spec
  · rw [he, roundAt_two_rpow_tiny64 ht]; exact one64_spec
  · rw [he]; exact hA x hx hl hhi ht

end Mathri.Exp2
