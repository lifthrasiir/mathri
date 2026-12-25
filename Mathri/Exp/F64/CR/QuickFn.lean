/-
The correctly rounded binary64 `exp` in two stages, as a MathriIR program and its Lean model:

    if 2^-54 ≤ |x| < 637                      one comparison of the word; excludes NaN, ±∞
      s = fma(x, INV, SH);  k = s - SH        INV ≈ 512/log 2, SH = 1.5·2^52
      r = fma(-k, L2L, fma(-k, L2H, x))       x - k·log 2/512, |r| ≤ 2^-10.52 (`stepRed`)
      t, tr                                   2^(k/512) from the word of s (`Mathri.Exp2.quickTF`)
      p = fma(r, fma(r, C4, C3), 1/2);  q = fma(r², p, r + tr)
      y = fma(t, q, t)                        the result, if it passes the rounding test
      else slow(x)                            (`Mathri.Exp2.quickEndF`)
    else slow(x)

`slow` is a whole correctly rounded `exp`, called cold, on about 0.8% of the inputs. `C3` is
`1/6 + 0.869·h²/120`, `h = log 2/1024`, which absorbs most of the missing `r⁵/120`.
-/
module

public import Mathri.Exp.F64.Fn
public import Mathri.Exp2.F64.CR.QuickFn

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64)

/-- The word of `637`: below, `t·q` has no bit under `2^-1074`, so that no operation of the first stage
underflows, and with it the exception flags are right. -/
def wQuickHiE : BitVec 64 := 0x4083e80000000000#64
/-- The word of `700`, the limit of the fast paths of `pN`, of `in`, and of `cr` without FMA. -/
def wPnHiE : BitVec 64 := 0x4085e00000000000#64
/-- `RN(512/log 2)`. -/
def wQInv : Nat := 0x40871547652b82fe
/-- `RN(log 2/512)`, and the rest. -/
def wQL2H : Nat := 0x3f562e42fefa39ef
def wQL2L : Nat := 0x3beabc9e3b39803f
/-- The coefficients of `(e^r - 1 - r)/r²`. -/
def wQC2 : Nat := 0x3fe0000000000000
def wQC3 : Nat := 0x3fc555555c757a78
def wQC4 : Nat := 0x3fa5555555555555

/-! ## The Lean model -/

/-- `q ≈ e^r - 1 + tr`. -/
def quickEQF (r tr : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (r * r)
    (ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (d64 wQC4) (d64 wQC3)) (d64 wQC2)) (r + tr)

/-- The kernel: `t` and `q` with `t + t·q ≈ e^x`. -/
def quickETQ (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  let s := ExecFloat.Binary.fma x (d64 wQInv) (d64 wSH52)
  let k := s - d64 wSH52
  let r := ExecFloat.Binary.fma (-k) (d64 wQL2L) (ExecFloat.Binary.fma (-k) (d64 wQL2H) x)
  let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  (quickTF T v, quickEQF r (quickTrF T v))

/-- The whole function. -/
def quickEF (T : List (BitVec 64)) (slow rest : Binary64 → Binary64) : Binary64 → Binary64 :=
  quickShellF wQuickLo wQuickHiE
    (fun x => quickEndF wQuickC (quickETQ T x).1 (quickETQ T x).2 (slow x)) rest

/-! ## The program -/

/-- The kernel's context: `[q, r2, tr, t, i, v, r, k, s, x]`. -/
abbrev QuickECtx : List Ty := [.f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64]

/-- The kernel on `x`, then `k` on `q` (variable 0) and `t` (variable 3); `x` is variable 9. -/
def quickEKerIR (T : List (BitVec 64)) {τ : Ty} (k : Exp QuickECtx τ) : Exp [.f64] τ :=
  -- s: [s, x]
  .note (.rem "Fast stage for e^x: s = 1.5*2^52 + k, k = x*512/log(2) rounded.") <|
  .let_ "s" (.fma64 (v# 0) (.f64 wQInv) (.f64 wSH52))
  -- k: [k, s, x]
  (.let_ "k" (.sub64 (v# 0) (.f64 wSH52))
  -- r: [r, k, s, x]
  (.note (.rem "r = x - k*log(2)/512 by two FMAs.") <|
    .let_ "r" (.fma64 (.neg64 (v# 0)) (.f64 wQL2L) (.fma64 (.neg64 (v# 0)) (.f64 wQL2H) (v# 2)))
  -- v: [v, r, k, s, x]
  (.note (.rem "2^(k/512) from a table by the bits of s, polynomial, rounding test,") <|
    .note (.rem "and the slow path when the test fails.") <|
    .let_ "v" (.bits64 (v# 2))
    (quickTabIR T
      -- r2: [r2, tr, t, i, v, r, k, s, x]
      (.let_ "r2" (.mul64 (v# 4) (v# 4))
      -- q: [q, r2, tr, t, i, v, r, k, s, x]
      (.let_ "q" (.fma64 (v# 0) (.fma64 (v# 5) (.fma64 (v# 5) (.f64 wQC4) (.f64 wQC3)) (.f64 wQC2))
          (.add64 (v# 5) (v# 1))) k))))))

/-- The program. -/
def quickEFn (T : List (BitVec 64)) (slow : Fn1D) (slowName : String) (rest : Fn1D) (name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLo wQuickHiE
    (quickEKerIR T
      (quickEndIR wQuickC (.succ (.succ (.succ .zero))) (slow.cold slowName (v# 11))))
    rest.body⟩

theorem quickEFn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName : String) (rest : Fn1D) (name : String) (x : Binary64) :
    (quickEFn T slow slowName rest name).run x = quickEF T slow.run rest.run x := by
  unfold quickEFn quickShellIR quickEKerIR quickTabIR quickEndIR quickEF quickShellF Fn1D.cold Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  rfl

end Mathri.Exp
