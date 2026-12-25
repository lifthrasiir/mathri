/-
`mathri_exp2f_cr` with a fast path in front (docs/exp2f.md): where `2^-26 ≤ |x| < 128`, one
unsigned comparison on the word of `x` sends it straight to the exceptions' lookup around a kernel
`K` rounded in the caller's mode; every other input runs the one-polynomial program
`Mathri.Exp2.e2CPIR` as before:

    ux = bits(x)
    (ux & 0x7fffffff) - 0x32800000 < 0x10800000 (unsigned)  → ux listed in E ? rnd(z) : rnd(K(x))
    otherwise                                              → the program of `e2CPIR`

No special case lies in the fast path, so the SPMD versions run the kernel and the lookup alone on
most inputs. The kernel `K` is `Mathri.Exp2.e2KerIR` (the FMA-free program,
`Mathri.Exp2.F32.CR.NoFma`) or `Mathri.Exp2.e2KerCPFmaIR`, with the core of FMA
(`Mathri.Exp2.F32.CR.GenFma`).
-/
module

public import Mathri.Exp2.F32.CR.Fn

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats

/-- The least word of the fast path's magnitudes, `2^-26` (`wCPNear`). -/
def e2FastLoW : Nat := 0x32800000

/-- The number of words in the fast path's magnitudes, up to `128` (`wHi32`) excluded. -/
def e2FastSpanW : Nat := 0x43000000 - 0x32800000

/-- The fast path's test on the word `ux` of `x`. -/
def e2FastT (ux : BitVec 32) : Prop :=
  ((ux &&& 0x7fffffff#32) - BitVec.ofNat 32 e2FastLoW).toNat < (BitVec.ofNat 32 e2FastSpanW).toNat

instance (ux : BitVec 32) : Decidable (e2FastT ux) := by unfold e2FastT; infer_instance

/-- The model: the fast path's test, then the exceptions around the kernel `K` rounded in the mode
`m`, or the program of `e2CPF`. -/
def e2FastF (m : Mode) (K : Binary32 → Binary64) (W : E2Words) (E : List (Nat × Nat))
    (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if e2FastT ux then cpExc m E ux (rndM m (K x)) else e2CPF m W E x

/-- The MathriIR: the exceptions around the kernel `ker` behind the fast path's test, else
`mathri_exp2f_cr`'s program; `ker` in the context `[ux, x]`. -/
def e2FastIR (ker : Exp [.u32, .f32] .f64) (W : E2Words) (E : List (Nat × Nat)) (H : ExHash) :
    Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.note (.rem "Fast path: for |x| in its range, listed exceptions first, else the") <|
    .note (.rem "kernel rounded to binary32. Outside, the program of mathri_exp2f_cr.") <|
    .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 e2FastLoW)))
      (.word (BitVec.ofNat 32 e2FastSpanW)))
    (cpExcIR H E (.rnd ker)) (e2CPBodyIR W E H))

/-- The program. -/
def e2FastFn (ker : Exp [.u32, .f32] .f64) (W : E2Words) (E : List (Nat × Nat)) (H : ExHash)
    (name : String) : Fn1 :=
  ⟨name, e2FastIR ker W E H⟩

/-- **The program in the mode `m` is the model**, for a kernel whose IR runs as `K`. -/
theorem e2FastFn_runM (m : Mode) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      K x)
    (W : E2Words) {E : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H E = true) (name : String)
    (x : Binary32) :
    (e2FastFn ker W E H name).runM m x = e2FastF m K W E x := by
  unfold e2FastFn Fn1.runM e2FastIR e2FastF e2FastT
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hK, cpExcIR_evalM m hok,
    e2CPBodyIR_evalM m W hok]
  rfl

end Mathri.Exp2
