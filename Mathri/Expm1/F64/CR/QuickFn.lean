/-
The correctly rounded binary64 `expm1` in two stages, as a MathriIR program and its Lean model:

    if 1/16 ≤ |x| < 8                         one comparison of the word; excludes NaN, ±∞
      s, k, r                                 `exp`'s reduction by log 2/512 (`Mathri.Exp.quickERed`)
      t, lam                                  2^(k/512) from the word of s, t with 42 bits
      p = fma(r, fma(r, C4, C3), 1/2);  q = fma(r², p, r + fma(lam, r, lam))
      A = t - 1                               exact
      if fma(t, q - δ, A) = fma(t, q + δ, A)  the rounding test, δ = 0x1.f8p-62
      then fma(t, q, A) else slow(x)
    else slow(x)

`slow` is a whole correctly rounded `expm1`, called cold. The error is `δ·t` at most, so that the
cancellation of `t - 1` near 0 raises the rate of failures, not the risk.
-/
module

public import Mathri.Exp.F64.CR.QuickFn

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.Exp2 Mathri.Exp FloatLib.Floats
open Mathri.F64 (d64 wOne64)

/-- The words of `1/16` and `8`. -/
def wQuickLoM : BitVec 64 := 0x3fb0000000000000#64
def wQuickHiM : BitVec 64 := 0x4020000000000000#64
/-- `0x1.f8p-62`, the half width of the rounding test. -/
def wQuickD : Nat := 0x3c1f800000000000

/-! ## The Lean model -/

/-- `q ≈ e^r - 1 + lam·e^r`. -/
def quickMQF (r lam : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (r * r)
    (ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (d64 wQC4) (d64 wQC3)) (d64 wQC2))
    (r + ExecFloat.Binary.fma lam r lam)

/-- The kernel: `t` and `q` with `t - 1 + t·q ≈ e^x - 1`. -/
def quickMTQ (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  let s := ExecFloat.Binary.fma x (d64 wQInv) (d64 wSH52)
  let k := s - d64 wSH52
  let r := ExecFloat.Binary.fma (-k) (d64 wQL2L) (ExecFloat.Binary.fma (-k) (d64 wQL2H) x)
  let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  (quickTF T v, quickMQF r (quickTrF T v))

/-- `RN(t - 1 + t·q)` when it passes the rounding test, else `z`. -/
def quickMEndF (t q z : Binary64) : Binary64 :=
  let A := t - d64 wOne64
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma t (q - d64 wQuickD) A)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma t (q + d64 wQuickD) A))
  then ExecFloat.Binary.fma t q A else z

/-- The whole function. -/
def quickMF (T : List (BitVec 64)) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  quickShellF wQuickLoM wQuickHiM
    (fun x => quickMEndF (quickMTQ T x).1 (quickMTQ T x).2 (slow x)) slow

/-! ## The program -/

/-- The program. -/
def quickMFn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLoM wQuickHiM
    -- s: [s, x]
    (.note (.rem "expm1, first stage (1/16 <= |x| < 8).") <|
     .note (.rem "Reduction of exp: x = k*log(2)/512 + r, with k = round(x*512/log 2)") <|
     .note (.rem "(k is read from the low bits of s = x*512/log 2 + 2^52).") <|
     .let_ "s" (.fma64 (v# 0) (.f64 wQInv) (.f64 wSH52))
    -- k: [k, s, x]
    (.let_ "k" (.sub64 (v# 0) (.f64 wSH52))
    -- r: [r, k, s, x]
    (.let_ "r" (.fma64 (.neg64 (v# 0)) (.f64 wQL2L) (.fma64 (.neg64 (v# 0)) (.f64 wQL2H) (v# 2)))
    -- v: [v, r, k, s, x]
    (.note (.rem "From the bits of s: t = 2^(k/512) rounded to 42 bits, lam its correction.") <|
     .let_ "v" (.bits64 (v# 2))
      (quickTabIR T
        -- r2: [r2, lam, t, i, v, r, k, s, x]
        (.note (.rem "q = e^r - 1 + lam*e^r, so that e^x - 1 = (t - 1) + t*q.") <|
         .let_ "r2" (.mul64 (v# 4) (v# 4))
        -- q: [q, r2, lam, t, i, v, r, k, s, x]
        (.let_ "q" (.fma64 (v# 0) (.fma64 (v# 5) (.fma64 (v# 5) (.f64 wQC4) (.f64 wQC3)) (.f64 wQC2))
            (.add64 (v# 5) (.fma64 (v# 1) (v# 5) (v# 1))))
        -- A: [A, q, r2, lam, t, i, v, r, k, s, x]
        (.note (.rem "A = t - 1 is exact. Rounding test: fma(t, q, A) if q - delta and") <|
         .note (.rem "q + delta give the same double, else the whole expm1 (cold). Error at") <|
         .note (.rem "most delta*t, delta = 0x1.f8p-62.") <|
         .let_ "A" (.sub64 (v# 3) (.f64 wOne64))
          (.ite (.eq (.bits64 (.fma64 (v# 4) (.sub64 (v# 1) (.f64 wQuickD)) (v# 0)))
              (.bits64 (.fma64 (v# 4) (.add64 (v# 1) (.f64 wQuickD)) (v# 0))))
            (.fma64 (v# 4) (v# 1) (v# 0))
            (slow.cold slowName (v# 10)))))))))))
    (slow.cold slowName (v# 0))⟩

theorem quickMFn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (quickMFn T slow slowName name).run x = quickMF T slow.run x := by
  unfold quickMFn quickShellIR quickTabIR quickMF quickShellF Fn1D.cold Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  rfl

end Mathri.Expm1
