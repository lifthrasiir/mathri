/-
`mathri_exp10f_cr` with a fast path in front (docs/exp10f.md): where `2^-27 ≤ |x| < 0x1.344136p5`,
one unsigned comparison on the word of `x` sends it straight to the exceptions' lookup around a
kernel `K` rounded in the caller's mode; every other input runs the one-polynomial program
`Mathri.Exp10.e10CPIR` as before:

    ux = bits(x)
    (ux & 0x7fffffff) - 0x32000000 < 0x101a209b (unsigned)  → ux listed in X ? rnd(z) : rnd(K(x))
    otherwise                                              → the program of `e10CPIR`

No special case lies in the fast path, so the SPMD versions run the kernel and the lookup alone on
most inputs. The kernel `K` is `Mathri.Exp.efKerIR` (the FMA-free program,
`Mathri.Exp10.F32.CR.NoFma`) or `Mathri.Exp.efKerCPFmaIR`, with the core of FMA
(`Mathri.Exp10.F32.CR.GenFma`).
-/
module

public import Mathri.Exp10.F32.CR.Fn

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.CellPoly FloatLib.Floats

/-- The least word of the fast path's magnitudes, `2^-27` (`wCPNear10`). -/
def e10FastLoW : Nat := 0x32000000

/-- The number of words in the fast path's magnitudes, up to `0x1.344136p5` (`wHiT32`) excluded. -/
def e10FastSpanW : Nat := 0x421a209b - 0x32000000

/-- The fast path's test on the word `ux` of `x`. -/
def e10FastT (ux : BitVec 32) : Prop :=
  ((ux &&& 0x7fffffff#32) - BitVec.ofNat 32 e10FastLoW).toNat < (BitVec.ofNat 32 e10FastSpanW).toNat

instance (ux : BitVec 32) : Decidable (e10FastT ux) := by unfold e10FastT; infer_instance

/-- The model: the fast path's test, then the exceptions around the kernel `K` rounded in the mode
`m`, or the program of `e10CPF`. -/
def e10FastF (m : Mode) (K : Binary32 → Binary64) (E : EfWords) (X : List (Nat × Nat))
    (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if e10FastT ux then cpExc m X ux (rndM m (K x)) else e10CPF m E X x

/-- The MathriIR: the exceptions around the kernel `ker` behind the fast path's test, else
`mathri_exp10f_cr`'s program; `ker` in the context `[ux, x]`. -/
def e10FastIR (ker : Exp [.u32, .f32] .f64) (E : EfWords) (X : List (Nat × Nat)) (H : ExHash) :
    Exp [.f32] .f32 :=
  .note (.rem "exp10f(x), correctly rounded in the caller's mode. One unsigned test sends") <|
  .note (.rem "2^-27 <= |x|, below overflow, straight to the exceptions and the kernel.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 e10FastLoW)))
      (.word (BitVec.ofNat 32 e10FastSpanW)))
    (cpExcIR H X (.rnd ker)) (e10CPBodyIR E X H))

/-- The program. -/
def e10FastFn (ker : Exp [.u32, .f32] .f64) (E : EfWords) (X : List (Nat × Nat)) (H : ExHash)
    (name : String) : Fn1 :=
  ⟨name, e10FastIR ker E X H⟩

/-- **The program in the mode `m` is the model**, for a kernel whose IR runs as `K`. -/
theorem e10FastFn_runM (m : Mode) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      K x)
    (E : EfWords) {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true) (name : String)
    (x : Binary32) :
    (e10FastFn ker E X H name).runM m x = e10FastF m K E X x := by
  unfold e10FastFn Fn1.runM e10FastIR e10FastF e10FastT
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hK, cpExcIR_evalM m hok,
    e10CPBodyIR_evalM m E hok]
  rfl

end Mathri.Exp10
