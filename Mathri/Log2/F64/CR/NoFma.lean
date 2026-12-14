/-
The FMA-free variants of the correctly rounded binary64 `log2`.

* `l64nCRFn`: `cr`'s program around log2's kernel without FMA (`Mathri.Log2.l64dKer`, Dekker's
  products in place of the three FMAs), which keeps the kernel's bound, `37·2^-69`
  (`l64dMain_ok`), so Ziv's test and the accurate path are `cr`'s. Correctly rounded under the
  axiom `Mathri.TMD.log2_tmd` (`l64nCRFn_spec`).
* `l64AccOnlyFn`: the accurate path alone, which works on integers, in the shell of
  `Mathri.Log2.F64.Fn` (`l64Shell`), on the word of `x' = x·2^52` (`x` subnormal) or `x`, its sign
  bit set when `x` was scaled. The FMA-free `log` runs it (`Mathri.Log.F64.CR.NoFma`).
-/
module

public import Mathri.Log2.F64.CR.Spec
public import Mathri.Log2.F64.NoFma.Kernel

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The main path: the accurate path on the word of the scaled input. -/
def l64AccOnlyMainF (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)

/-- The main path as a program, on `[ux, x]`. -/
def l64AccOnlyMainIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.u64, .f64] .f64 :=
  .let_ (.ite (.ult (v# 0) (.word wMinN)) (.mul64 (v# 1) (.f64 w2p52))
    (v# 1))
  -- [x', ux, x]
  (.let_ (.or (.bits64 (v# 0))
      (.ite (.ult (v# 1) (.word wMinN)) (.word 0x8000000000000000#64) (.word 0#64)))
    (acc _))

private theorem l64AccOnlyMainIR_eval {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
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

/-- `cr` without FMA: its program around the kernel without FMA. -/
def l64nCRFn (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  l64CRFnK (l64dKerIR W) acc name

/-- **`cr` without FMA is correctly rounded**, for an accurate path program that computes
`accF`. -/
theorem l64nCRFn_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (hA : L64AccSpec accF) (name : String) :
    Log2Spec64CR (l64nCRFn W acc name).run :=
  l64CRFnK_spec (fun x a ρ => l64dKerIR_eval W _ x a ρ) (l64dMain_ok hI) hacc hA name

end Mathri.Log2
