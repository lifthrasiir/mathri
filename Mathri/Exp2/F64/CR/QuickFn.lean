/-
The correctly rounded binary64 `exp2` in two stages, as a MathriIR program and its Lean model:

    if 2^-54 ≤ |x| < 920                      one comparison of the word; excludes NaN, ±∞
      s = x + SH;  r = x - (s - SH)           SH = 1.5·2^43: r = x - n/512 exactly, |r| ≤ 2^-10
      v = bits(s)                             ends in n = 512·k + j
      t  = ofBits(T[2·j] + (v <<< 43))        2^k·RN(2^(j/512)) (`QuickTable`)
      tr = ofBits(T[2·j + 1])                 the relative rest of the table
      P = fma(r², fma(r, C4, C3), fma(r, C2, C1));  q = fma(r, P, tr)
      y = fma(t, q, t)                        the result
      d = fma(t, q, t - y)                    V - y for V = t + t·q, t - y exact
      if fma(d, 1 + 2^-7, y) = y then y       the rounding test (`QuickTest`)
      else slow(x)
    else slow(x)

`slow` is a whole correctly rounded `exp2`, called cold. The test feeds only the branch: `y` is
returned as it is computed. It fails on about 0.8% of the inputs. Below 920, `d` is far enough from
the subnormal numbers to raise no underflow.
-/
module

public import Mathri.Exp2.F64.AnyMode.Fn
public import Mathri.Exp2.F64.CR.QuickTable
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64)

/-- The words of the coefficients of `(b^r - 1)/r`. -/
structure QuickWords where
  wC1 : Nat
  wC2 : Nat
  wC3 : Nat
  wC4 : Nat

/-- The word of `2^-54`. -/
def wQuickLo : BitVec 64 := 0x3c90000000000000#64
/-- The word of `920`: below, `t·q` has no bit under `2^-1074`, so that no operation of the first stage
underflows, and with it the exception flags are right. -/
def wQuickHi : BitVec 64 := 0x408cc00000000000#64
/-- The word of `1012`, the limit of the fast paths of `pN`, of `in`, and of `cr` without FMA. -/
def wPnHi : BitVec 64 := 0x408fa00000000000#64
/-- The word of `1 + 2^-7`, the factor of the rounding test. -/
def wQuickC : Nat := 0x3ff0200000000000

/-! ## The Lean model -/

/-- `P ≈ (2^r - 1)/r`. -/
def quickPF (W : QuickWords) (r : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma r (d64 W.wC4) (d64 W.wC3))
    (ExecFloat.Binary.fma r (d64 W.wC2) (d64 W.wC1))

/-- The kernel: `t` and `q` with `t + t·q ≈ 2^x`. -/
def quickTQ (W : QuickWords) (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  let s := x + d64 wSH43
  let r := x - (s - d64 wSH43)
  let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  (quickTF T v, ExecFloat.Binary.fma r (quickPF W r) (quickTrF T v))

/-- `y = RN(t + t·q)` when it passes the rounding test with the factor `C`, else `z`. -/
def quickEndF (C : Nat) (t q z : Binary64) : Binary64 :=
  let y := ExecFloat.Binary.fma t q t
  let d := ExecFloat.Binary.fma t q (t - y)
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma d (d64 C) y)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) then y else z

/-- `fast x` where the word of `|x|` is in `[lo, hi)`, `slow x` elsewhere. -/
def quickShellF {α : Type} (lo hi : BitVec 64) (fast slow : Binary64 → α) (x : Binary64) : α :=
  if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - lo).toNat <
      (hi - lo).toNat then fast x
  else slow x

/-- The whole function. -/
def quickF (W : QuickWords) (T : List (BitVec 64)) (slow rest : Binary64 → Binary64) :
    Binary64 → Binary64 :=
  quickShellF wQuickLo wQuickHi
    (fun x => quickEndF wQuickC (quickTQ W T x).1 (quickTQ W T x).2 (slow x)) rest

/-! ## The program -/

/-- The end of the first stage on `q` (variable 0) and `t` (variable `it`), then `slow`. -/
def quickEndIR (C : Nat) {Γ : List Ty} (t : Var (.f64 :: Γ) .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64) : Exp (.f64 :: Γ) .f64 :=
  -- y: [y, q, …]
  .note (.rem "Rounding test: y = RN(t + t*q) and d its error; if y") <|
  .note (.rem "+ C*d rounds to y, return y, else the second stage.") <|
  .let_ "y" (.fma64 (.var t) (v# 0) (.var t))
  -- d: [d, y, q, …]
  (.let_ "d" (.fma64 (.var t.succ) (v# 1) (.sub64 (.var t.succ) (v# 0)))
    (.ite (.eq (.bits64 (.fma64 (v# 0) (.f64 C) (v# 1))) (.bits64 (v# 1))) (v# 1) slow))

/-- `fast` where the word of `|x|` is in `[lo, hi)`, `slow` elsewhere. -/
def quickShellIR {τ : Ty} (lo hi : BitVec 64) (fast slow : Exp [.f64] τ) : Exp [.f64] τ :=
  .ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
    (.word (hi - lo))) fast slow

/-- The lookup of `t` and `tr` by the word `v` (variable 0), then `k` on `[tr, t, i, v, …]`. -/
def quickTabIR (T : List (BitVec 64)) {Γ : List Ty} {τ : Ty}
    (k : Exp (.f64 :: .f64 :: .u64 :: .u64 :: Γ) τ) : Exp (.u64 :: Γ) τ :=
  -- i: [i, v, …]
  .note (.rem "t = 2^(k/512) (high word of the table pair, plus the exponent)") <|
  .note (.rem "and tr its relative tail, k being the low bits of v.") <|
  .let_ "i" (.shl (.and (v# 0) (.word 511#64)) 1)
  -- t: [t, i, v, …]
  (.let_ "t" (.ofBits64 (.iadd (.table "" T (.trunc (v# 0))) (.shl (v# 1) 43)))
  -- tr: [tr, t, i, v, …]
  (.let_ "tr" (.ofBits64 (.table "" T (.trunc (.iadd (v# 1) (.word 1#64))))) k))

/-- The end of the kernel on `[tr, t, i, v, r]`: the polynomial and `q`, then `k` on `q` (variable 0)
and `t` (variable 4). -/
def quickQIR (W : QuickWords) {Γ : List Ty} {τ : Ty}
    (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) τ) :
    Exp (.f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) τ :=
  -- r2: [r2, tr, t, i, v, r, …]
  .note (.rem "P = (2^r - 1)/r by Estrin with FMA; q = tr + r*P.") <|
  .let_ "r2" (.mul64 (v# 4) (v# 4))
  -- P: [P, r2, tr, t, i, v, r, …]
  (.let_ "P" (.fma64 (v# 0) (.fma64 (v# 5) (.f64 W.wC4) (.f64 W.wC3))
      (.fma64 (v# 5) (.f64 W.wC2) (.f64 W.wC1)))
  -- q: [q, P, r2, tr, t, i, v, r, …]
  (.let_ "q" (.fma64 (v# 6) (v# 0) (v# 2)) k))

/-- The kernel's context: `[q, P, r2, tr, t, i, v, r, s, x]`. -/
abbrev QuickCtx : List Ty := [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64]

/-- The kernel on `x`, then `k` on `q` (variable 0) and `t` (variable 4); `x` is variable 9. -/
def quickKerIR (W : QuickWords) (T : List (BitVec 64)) {τ : Ty} (k : Exp QuickCtx τ) : Exp [.f64] τ :=
  -- s: [s, x]
  .note (.rem "First stage: s = x + 1.5*2^43 rounds x to k/512; r = x - k/512,") <|
  .note (.rem "v = word of s. Outside [lo, hi) of |x| go to the slow function.") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH43))
  -- r: [r, s, x]
  (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH43)))
  -- v: [v, r, s, x]
  (.let_ "v" (.bits64 (v# 1)) (quickTabIR T (quickQIR W k))))

/-- The program. -/
def quickFn (W : QuickWords) (T : List (BitVec 64)) (slow : Fn1D) (slowName : String) (rest : Fn1D) (name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLo wQuickHi
    (quickKerIR W T
      (quickEndIR wQuickC (.succ (.succ (.succ (.succ .zero)))) (slow.cold slowName (v# 11))))
    rest.body⟩

theorem quickFn_run (W : QuickWords) (T : List (BitVec 64)) (slow : Fn1D) (slowName : String) (rest : Fn1D) (name : String)
    (x : Binary64) : (quickFn W T slow slowName rest name).run x = quickF W T slow.run rest.run x := by
  unfold quickFn quickShellIR quickKerIR quickTabIR quickQIR quickEndIR quickF quickShellF Fn1D.cold
    Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  rfl

end Mathri.Exp2
