/-
`mathri_expf_cr` with a fast path in front (docs/expf.md): where `2^-17 ≤ |x| < 0x1.62e43p6`,
one unsigned comparison on the word of `x` sends it straight to a kernel, rounded in the caller's
mode; every other input runs the one-polynomial program `Mathri.Exp.efCPIR` as before:

    ux = bits(x)
    (ux & 0x7fffffff) - 0x37000000 < 0x0bb17218 (unsigned)  → rnd(K(x))
    otherwise                                              → the program of `efCPIR`

No exception of `efCPIR` (all in `[-2^-17, -2^-22]`) and no special case lies in the fast path, so
the SPMD versions run the kernel alone on most inputs. The kernel `K` is `efKerIR` (the FMA-free
program, `Mathri.Exp.F32.CR.NoFma`) or `efKerCPFmaIR`, with the core of FMA
`Mathri.Exp2.e2CoreCPFmaIR` (`Mathri.Exp.F32.CR.GenFma`).
-/
module

public import Mathri.Exp.F32.CR.Fn
public import Mathri.Exp2.F32.CR.CoreFma

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.CellPoly FloatLib.Floats

/-- The least word of the fast path's magnitudes, `2^-17`. -/
def efFastLoW : Nat := 0x37000000

/-- The number of words in the fast path's magnitudes, up to `0x1.62e43p6` (`wHiE32`) excluded. -/
def efFastSpanW : Nat := 0x42b17218 - 0x37000000

/-- The fast path's test on the word `ux` of `x`. -/
def efFastT (ux : BitVec 32) : Prop :=
  ((ux &&& 0x7fffffff#32) - BitVec.ofNat 32 efFastLoW).toNat < (BitVec.ofNat 32 efFastSpanW).toNat

instance (ux : BitVec 32) : Decidable (efFastT ux) := by unfold efFastT; infer_instance

/-- The model: the fast path's test, then the kernel `K` rounded in the mode `m`, or `slow`. -/
def efFastF (m : Mode) (K : Binary32 → Binary64) (slow : Binary32 → Binary32) (x : Binary32) :
    Binary32 :=
  if efFastT (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then rndM m (K x) else slow x

/-- The MathriIR: the kernel `ker` behind the fast path's test, else `slow`, both in the context
`[ux, x]`. -/
def efFastIR (ker : Exp [.u32, .f32] .f64) (slow : Exp [.u32, .f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "expf(x), correctly rounded in the caller's rounding mode. One unsigned test") <|
  .note (.rem "sends most |x| (2^-17 and up, below overflow) straight to the kernel.") <|
  .let_ "ux" (.bits (v# 0))
  (.note (.rem "Fast path: round the binary64 kernel. Else the full program with all cases.") <|
    .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 efFastLoW)))
      (.word (BitVec.ofNat 32 efFastSpanW)))
    (.rnd ker) slow)

/-- The program: the kernel `ker` behind the fast path's test, else `mathri_expf_cr`'s. -/
def efFastFn (ker : Exp [.u32, .f32] .f64) (E : EfWords) (X : List (Nat × Nat)) (H : ExHash)
    (name : String) : Fn1 :=
  ⟨name, efFastIR ker (efCPBodyIR E X H)⟩

/-- **The program in the mode `m` is the model**, for a kernel whose IR runs as `K`. -/
theorem efFastFn_runM (m : Mode) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      K x)
    (E : EfWords) {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true) (name : String)
    (x : Binary32) :
    (efFastFn ker E X H name).runM m x = efFastF m K (efCPF m E X) x := by
  unfold efFastFn Fn1.runM efFastIR efFastF efFastT
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hK, efCPBodyIR_evalM m E hok]
  rfl

/-! ## The kernel with FMA -/

/-- The kernel with the core of FMA, in the context `[ux, x]`: the reduction of `efKerIR`. -/
def efKerCPFmaIR (E : EfWords) : Exp [.u32, .f32] .f64 :=
  -- xd: [xd, ux, x]
  .note (.rem "\nKernel in binary64: split x/log 2 = k/64 + r.") <|
  .let_ "xd" (.ext (v# 1))
  -- t: [t, xd, ux, x]
  (.let_ "t" (.mul64 (v# 0) (.f64 E.wIH))
  -- s: [s, t, xd, ux, x]
  (.note (.rem "Adding 1.5*2^46 rounds t to a multiple k/64 of 1/64; k is in the low bits of s.") <|
    .let_ "s" (.add64 (v# 0) (.f64 wSH))
  -- r: [r, s, t, xd, ux, x]
  (.note (.rem "r = (t - k/64) + x*IL, where IH + IL is about 1/log 2.") <|
    .let_ "r" (.add64 (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH)))
      (.mul64 (v# 2) (.f64 E.wIL)))
  -- sb: [sb, r, s, t, xd, ux, x]
  (.note (.rem "e^x = 2^(k/64) * 2^r: table for 2^(k/64), polynomial for 2^r.") <|
    .let_ "sb" (.bits64 (v# 1)) (e2CoreCPFmaIR E.W)))))

/-- The kernel with the core of FMA in the mode `m`. -/
def efKerCPFmaM (m : Mode) (E : EfWords) (x : Binary32) : Binary64 :=
  let xd := extM m x
  let t := mul64M m xd (f64w E.wIH)
  let s := add64M m t (f64w wSH)
  let r := add64M m (sub64M m t (sub64M m s (f64w wSH))) (mul64M m xd (f64w E.wIL))
  e2CoreCPFmaM m E.W (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) r

theorem efKerCPFmaIR_evalM (m : Mode) (E : EfWords) (ux : BitVec 32) (x : Binary32) :
    (efKerCPFmaIR E).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      efKerCPFmaM m E x := by
  simp only [efKerCPFmaIR, Exp.evalM, Env.get, e2CoreCPFmaIR_evalM]
  rfl

theorem efKerIR_evalM_cp (m : Mode) (E : EfWords) (ux : BitVec 32) (x : Binary32) :
    (efKerIR E).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      efKerM m E x := by
  simp only [efKerIR, Exp.evalM, Env.get, e2CoreIR_evalM]
  rfl

end Mathri.Exp
