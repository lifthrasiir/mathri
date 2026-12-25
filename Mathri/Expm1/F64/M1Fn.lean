/-
The fast paths that the binary64 `b^x - 1` share (`expm1`, `exp2m1`, `exp10m1`), as MathriIR programs
and their Lean models, around a kernel (`M1Ker`) that gives `t` and `q` with `t + t·q ≈ b^x`:

    if lo ≤ |x| < hi                          one comparison of the word; excludes NaN, ±∞
      t, q = kernel(x);  A = t - 1
      cr:  fma(t, q, A), if fma(t, q - D, A) = fma(t, q + D, A), else slow(x)
      pN:  fma(t, q, A)
      in:  w = fma(t, -D, half a unit of A)
           [A + fma(t, q, -w), A + fma(t, q, w)] if they are neighbours, else slow(x)
    else slow(x)

`slow` is a whole program of the same promise: in place outside the range, since a cold call runs lane
by lane in SPMD code and the inputs of a vector often lie on both sides of `lo` or `hi`, and called
cold where a test fails. The error of the kernel is relative to `t`,
not to the result, so that the cancellation of `t - 1` near 0 raises the rate of failures of the
tests, not the risk. Proofs: `Mathri.Expm1.F64.M1End`.
-/
module

public import Mathri.Exp2.F64.CR.QuickFn
public import Mathri.F64.NbrIR
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 wOne64 nbrHalf nbrOKS nbrSelS)

/-- A kernel of `b^x`: a program that binds `t` and `q`, for any continuation, and keeps `x`. -/
structure M1Ker where
  Γ : List Ty
  t : Var Γ .f64
  q : Var Γ .f64
  x : Var Γ .f64
  ir : {τ : Ty} → Exp Γ τ → Exp [.f64] τ
  env : Binary64 → Env Γ
  ir_eval : ∀ {τ : Ty} (k : Exp Γ τ) (x : Binary64),
    (ir k).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      k.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env x)
  x_get : ∀ y : Binary64, (env y).get x = y

/-- The kernel's `t`. -/
def M1Ker.T (K : M1Ker) (x : Binary64) : Binary64 := (K.env x).get K.t
/-- The kernel's `q`. -/
def M1Ker.Q (K : M1Ker) (x : Binary64) : Binary64 := (K.env x).get K.q

/-- `53·2^52 + 1`: `nbrHalf` is then `2^i·(1 - 2^-53)`, half a unit but for its last bit. -/
def wNbrM : BitVec 64 := 0x0350000000000001#64

/-! ## The models -/

/-- `RN(t - 1 + t·q)` when it passes the rounding test, else `z`. -/
def m1CREnd (D : Nat) (t q z : Binary64) : Binary64 :=
  let A := t - d64 wOne64
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma t (q - d64 D) A)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma t (q + d64 D) A))
  then ExecFloat.Binary.fma t q A else z

/-- `w`: half a unit of `A` less `D·t`. -/
def m1W (D : Nat) (t A : Binary64) : Binary64 := ExecFloat.Binary.fma t (-d64 D) (nbrHalf wNbrM A)

/-- The ends of `t - 1 + t·q`. -/
def m1InEnds (D : Nat) (t q : Binary64) : Binary64 × Binary64 :=
  let A := t - d64 wOne64
  (A + ExecFloat.Binary.fma t q (-m1W D t A), A + ExecFloat.Binary.fma t q (m1W D t A))

def m1CRF (K : M1Ker) (lo hi : BitVec 64) (D : Nat) (slow : Binary64 → Binary64) :
    Binary64 → Binary64 :=
  quickShellF lo hi (fun x => m1CREnd D (K.T x) (K.Q x) (slow x)) slow

def m1PF (K : M1Ker) (lo hi : BitVec 64) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  quickShellF lo hi (fun x => ExecFloat.Binary.fma (K.T x) (K.Q x) (K.T x - d64 wOne64)) slow

def m1InF (K : M1Ker) (lo hi : BitVec 64) (D : Nat) (slow : Binary64 → Binary64 × Binary64) :
    Binary64 → Binary64 × Binary64 :=
  quickShellF lo hi (fun x => nbrSelS (m1InEnds D (K.T x) (K.Q x)) (slow x)) slow

/-! ## The programs -/

/-- Correctly rounded, given a correctly rounded `slow`. -/
def m1CRFn (K : M1Ker) (lo hi : BitVec 64) (D : Nat) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR lo hi
    (K.ir
      -- A: [A, …]
      (.let_ (.sub64 (.var K.t) (.f64 wOne64))
        (.ite (.eq (.bits64 (.fma64 (.var K.t.succ) (.sub64 (.var K.q.succ) (.f64 D)) (v# 0)))
            (.bits64 (.fma64 (.var K.t.succ) (.add64 (.var K.q.succ) (.f64 D)) (v# 0))))
          (.fma64 (.var K.t.succ) (.var K.q.succ) (v# 0))
          (slow.cold slowName (.var K.x.succ)))))
    slow.body⟩

/-- The kernel's result, with no test. -/
def m1PFn (K : M1Ker) (lo hi : BitVec 64) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR lo hi
    (K.ir (.fma64 (.var K.t) (.var K.q) (.sub64 (.var K.t) (.f64 wOne64))))
    slow.body⟩

/-- The two ends, with the neighbour test. -/
def m1InFn (K : M1Ker) (lo hi : BitVec 64) (D : Nat) (slow : Fn1DI) (slowName name : String) :
    Fn1DI :=
  ⟨name, quickShellIR lo hi
    (K.ir
      -- A: [A, …]
      (.let_ (.sub64 (.var K.t) (.f64 wOne64))
      -- w: [w, A, …]
      (.let_ (.fma64 (.var K.t.succ) (.neg64 (.f64 D)) (Mathri.F64.nbrHalfIR wNbrM (v# 0)))
      -- lo: [lo, w, A, …]
      (.let_ (.add64 (v# 1) (.fma64 (.var K.t.succ.succ) (.var K.q.succ.succ) (.neg64 (v# 0))))
      -- hi: [hi, lo, w, A, …]
      (.let_ (.add64 (v# 2) (.fma64 (.var K.t.succ.succ.succ) (.var K.q.succ.succ.succ) (v# 1)))
        (Mathri.F64.nbrEndSIR (slow.cold slowName (.var K.x.succ.succ.succ.succ))))))))
    slow.body⟩

section run
variable (K : M1Ker) (lo hi : BitVec 64) (D : Nat) (slowName name : String) (x : Binary64)

theorem m1CRFn_run (slow : Fn1D) :
    (m1CRFn K lo hi D slow slowName name).run x = m1CRF K lo hi D slow.run x := by
  unfold m1CRFn quickShellIR m1CRF quickShellF Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, K.ir_eval, Fn1D.cold_eval, K.x_get]
  rfl

theorem m1PFn_run (slow : Fn1D) :
    (m1PFn K lo hi slow slowName name).run x = m1PF K lo hi slow.run x := by
  unfold m1PFn quickShellIR m1PF quickShellF Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, K.ir_eval]
  rfl

theorem m1InFn_run (slow : Fn1DI) :
    (m1InFn K lo hi D slow slowName name).run x = m1InF K lo hi D slow.run x := by
  unfold m1InFn quickShellIR m1InF quickShellF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, K.ir_eval, Mathri.F64.nbrEndSIR,
    Mathri.F64.nbrHalfIR, Fn1DI.cold_eval, K.x_get]
  unfold nbrSelS m1InEnds nbrOKS m1W nbrHalf M1Ker.T M1Ker.Q
  split_ifs <;> rfl

end run

end Mathri.Expm1
