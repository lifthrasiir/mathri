/-
The correctly rounded binary64 `exp10` in two stages, as a MathriIR program and its Lean model:

    if 2^-56 ≤ |x| < 276                      one comparison of the word; excludes NaN, ±∞
      s = fma(x, INV, SH);  k = s - SH        INV ≈ 512·log2 10, SH = 1.5·2^52
      r = fma(-k, L2L, fma(-k, L2H, x))       x - k·log10 2/512, |r| ≤ 2^-11.73 (`Mathri.Exp.stepRed`)
      t, tr                                   2^(k/512) from the word of s (`Mathri.Exp2.quickTF`)
      P = fma(r², fma(r, D4, D3), fma(r, D2, D1));  q = fma(r, P, tr)
      y = fma(t, q, t)                        the result, if it passes the rounding test
      else slow(x)                            (`Mathri.Exp2.quickEndF`)
    else slow(x)

`slow` is a whole correctly rounded `exp10`, called cold, on about 1% of the inputs: the test is a
little wider than `exp`'s, since the roundings of `D1 ≈ log 10` and of `P` (above 2) cost more. The
exact powers `10^n` pass, with `d` far below the test's width.
-/
module

public import Mathri.Exp.F64.Fn
public import Mathri.Exp2.F64.CR.QuickFn

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64)
open Mathri.Exp (wSH52)

/-- The word of `276`: below, `t·q` has no bit under `2^-1074`, so that no operation of the first stage
underflows, and with it the exception flags are right. -/
def wQuickHi10 : BitVec 64 := 0x4071400000000000#64
/-- The word of `304`, the limit of the fast paths of `pN`, of `in`, and of `cr` without FMA. -/
def wPnHi10 : BitVec 64 := 0x4073000000000000#64
/-- `2^-56`, the least `|x|` of the fast paths. -/
def wQuickLo10 : BitVec 64 := 0x3c70000000000000#64
/-- `RN(512·log2 10)`. -/
def wQInv10 : Nat := 0x409a934f0979a371
/-- `RN(log10 2/512)`, and the rest. -/
def wQL2H10 : Nat := 0x3f434413509f79ff
def wQL2L10 : Nat := 0xbbb9dc1da994fd21
/-- The factor `1 + 21/2048` of the rounding test. -/
def wQuickC10 : Nat := 0x3ff02a0000000000

/-- The coefficients of `(10^r - 1)/r`: `RN(log(10)^i/i!)` but the cubic one, `RN(log(10)³·(1/6 +
0.869·h²/120))` for `h = log 2/1024`, which absorbs most of the missing term of degree 5. -/
def quickW10 : QuickWords where
  wC1 := 0x40026bb1bbb55516
  wC2 := 0x40053524c73cea69
  wC3 := 0x40004705974e0156
  wC4 := 0x3ff2bd7609fd98c4

/-! ## The Lean model -/

/-- The kernel: `t` and `q` with `t + t·q ≈ 10^x`. -/
def quick10TQ (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  let s := ExecFloat.Binary.fma x (d64 wQInv10) (d64 wSH52)
  let k := s - d64 wSH52
  let r := ExecFloat.Binary.fma (-k) (d64 wQL2L10) (ExecFloat.Binary.fma (-k) (d64 wQL2H10) x)
  let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  (quickTF T v, ExecFloat.Binary.fma r (quickPF quickW10 r) (quickTrF T v))

/-- The whole function. -/
def quick10F (T : List (BitVec 64)) (slow rest : Binary64 → Binary64) : Binary64 → Binary64 :=
  quickShellF wQuickLo10 wQuickHi10
    (fun x => quickEndF wQuickC10 (quick10TQ T x).1 (quick10TQ T x).2 (slow x)) rest

/-! ## The program -/

/-- The kernel's context: `[q, P, r2, tr, t, i, v, r, k, s, x]`. -/
abbrev Quick10Ctx : List Ty := [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64]

/-- The kernel on `x`, then `k` on `q` (variable 0) and `t` (variable 4); `x` is variable 10. -/
def quick10KerIR (T : List (BitVec 64)) {τ : Ty} (k : Exp Quick10Ctx τ) : Exp [.f64] τ :=
  -- s: [s, x]
  .note (.rem "Fast stage for 10^x: s = 1.5*2^52 + k, k = x*512/log10(2) rounded.") <|
  .let_ "s" (.fma64 (v# 0) (.f64 wQInv10) (.f64 wSH52))
  -- k: [k, s, x]
  (.let_ "k" (.sub64 (v# 0) (.f64 wSH52))
  -- r: [r, k, s, x]
  (.note (.rem "r = x - k*log10(2)/512 by two FMAs.") <|
    .let_ "r" (.fma64 (.neg64 (v# 0)) (.f64 wQL2L10) (.fma64 (.neg64 (v# 0)) (.f64 wQL2H10) (v# 2)))
  -- v: [v, r, k, s, x]
  (.note (.rem "2^(k/512) from a table by the bits of s, polynomial, rounding test,") <|
    .note (.rem "and the slow path when the test fails.") <|
    .let_ "v" (.bits64 (v# 2)) (quickTabIR T (quickQIR quickW10 k)))))

/-- The program. -/
def quick10Fn (T : List (BitVec 64)) (slow : Fn1D) (slowName : String) (rest : Fn1D) (name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLo10 wQuickHi10
    (quick10KerIR T
      (quickEndIR wQuickC10 (.succ (.succ (.succ (.succ .zero)))) (slow.cold slowName (v# 12))))
    rest.body⟩

theorem quick10Fn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName : String) (rest : Fn1D) (name : String) (x : Binary64) :
    (quick10Fn T slow slowName rest name).run x = quick10F T slow.run rest.run x := by
  unfold quick10Fn quickShellIR quick10KerIR quickTabIR quickQIR quickEndIR quick10F quickShellF Fn1D.cold
    Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  rfl

end Mathri.Exp10
