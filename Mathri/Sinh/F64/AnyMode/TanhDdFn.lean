/-
`tanh_cr` in the directed modes, with FMA: the quotient of `sinh a` and `cosh a` of `Mathri.Sinh.hdSinh`, `hdCosh`
for `2^-8 ≤ a = |x| < 20`, as `q + t`:

    D = c + cl;  i = 1/D;  q = s·i
    t = ((s - q·c) + (sl - q·cl))·i

`q + t` is within `30·2^-72` of `tanh a` (`Mathri.Sinh.tdQ_spec`), and the rounding test takes the width `2^-67`.
Below `2^-26` and from 20 up the result is `fma(u, -2^-60, u)` in the mode, `u = x` or `±1`; what is left below
`2^-8` goes to a program of the same mode (`Mathri.Sinh.thCR`).
-/
module

public import Mathri.Sinh.F64.AnyMode.HypDdFn
public import Mathri.Sinh.F64.AnyMode.FullCr

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 Mathri.Exp FloatLib.Floats
open Mathri.F64 (d64 rangeE)
open Mathri.Expm1 (zwF)

/-- `1` and `2^-67`, and the word of `20`. -/
def wTd1 : Nat := 0x3ff0000000000000
def wTdW : Nat := 0x3bc0000000000000
def wTd20 : ℕ := 0x4034000000000000
/-- `2^-26`; `-2^-60`. -/
def wTdLo : ℕ := 0x3e50000000000000
def wTdStep : ℕ := 0xbc30000000000000

/-- `(q, t)` for `(s + sl)/(c + cl)`. -/
noncomputable def tdQ (m : Mode) (p d : Binary64 × Binary64) : Binary64 × Binary64 :=
  let D := ExecFloat.Binary.add d.1 d.2 m
  let i := ExecFloat.Binary.div (d64 wTd1) D m
  let q := ExecFloat.Binary.mul p.1 i m
  (q, ExecFloat.Binary.mul (ExecFloat.Binary.add (ExecFloat.Binary.fma (-q) d.1 p.1 m)
    (ExecFloat.Binary.fma (-q) d.2 p.2 m) m) i m)

/-- `tanh x`, or NaN. -/
noncomputable def tdCr (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  let p := tdQ m (hdSinh m T (hyAbs x)) (hdCosh m T (hyAbs x))
  zwF m (hySgn p.1 x) (hySgn p.2 x) (d64 wTdW) id

/-- The quotient and the test, on `[cl, e, c, pe, P, sl, e, s, pe, P, S, …, a, x]`. -/
def tdEnd : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: HdCtx [.f64]) .f64 :=
  .note (.rem "tanh a = Q + R") <|
  .let_ "iD" (.div64 (.f64 wTd1) (.add64 (v# 2) (v# 0)))
  (.let_ "Q" (.mul64 (v# 8) (v# 0))
  (.let_ "R" (.mul64 (.add64 (.fma64 (.neg64 (v# 0)) (v# 4) (v# 9)) (.fma64 (.neg64 (v# 0)) (v# 2) (v# 7))) (v# 1))
  (.let_ "sh" (hySgnIR (v# 1) (v# 34))
  (.let_ "sl" (hySgnIR (v# 1) (v# 35))
  (.let_ "w" (.f64 wTdW) hdTestIR)))))

/-- `cosh a`, then the quotient. -/
def tdCosh : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: HdCtx [.f64]) .f64 :=
  .note (.rem "cosh a = c cosh r + h sinh r, as t + l") <|
  hdSumIR hvCh.succ.succ.succ.succ.succ hvCe.succ.succ.succ.succ.succ hvH.succ.succ.succ.succ.succ
    hvHe.succ.succ.succ.succ.succ hvG.succ.succ.succ.succ.succ hvD.succ.succ.succ.succ.succ
    hvR.succ.succ.succ.succ.succ hvC.succ.succ.succ.succ.succ hvS.succ.succ.succ.succ.succ tdEnd

/-- `tanh` after the kernel. -/
def tdTail : Exp (HdCtx [.f64]) .f64 :=
  .note (.rem "sinh a = h cosh r + c sinh r, as t + l") <|
  hdSumIR hvH hvHe hvCh hvCe hvG hvD hvR hvC hvS tdCosh

/-- `tdCr` on `2^-8 ≤ |x| < 20`, else `slow`. -/
def tdFn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D := ⟨name,
  .ite (.expect (rangeE wHdLo wTd20) true) (.let_ "a" hyAbsIR (hdIR T tdTail)) (slow.cold slowName (v# 0))⟩

theorem tdFn_runM (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (m : Mode) (x : Binary64) :
    (tdFn T slow slowName name).runM m x =
      if wHdLo ≤ aw x ∧ aw x < wTd20 then tdCr m T x else slow.runM m x := by
  refine rangeFn_runM (by decide) (by decide) m x _ ?_
  obtain ⟨q, lm, tm, i', u, lp, tp, i, v, kk, t, e⟩ := hdIR_evalM T tdTail m
    (fun w => ExecFloat.Binary.ofNatBits w) (hyAbs x) (.cons x .nil)
  refine e.trans ?_
  obtain ⟨_, _, _, e2⟩ := hdSumIR_evalM hvH hvHe hvCh hvCe hvG hvD hvR hvC hvS tdCosh m
    (fun w => ExecFloat.Binary.ofNatBits w) _
  refine e2.trans ?_
  obtain ⟨_, _, _, e3⟩ := hdSumIR_evalM hvCh.succ.succ.succ.succ.succ hvCe.succ.succ.succ.succ.succ
    hvH.succ.succ.succ.succ.succ hvHe.succ.succ.succ.succ.succ hvG.succ.succ.succ.succ.succ
    hvD.succ.succ.succ.succ.succ hvR.succ.succ.succ.succ.succ hvC.succ.succ.succ.succ.succ
    hvS.succ.succ.succ.succ.succ tdEnd m (fun w => ExecFloat.Binary.ofNatBits w) _
  refine e3.trans ?_
  unfold tdEnd hdTestIR hySgnIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- `u - 2^-60·u`, `u = x` below `2^-26`, `±1` from 20 up. -/
def tanhValCr : Exp [.f64] .f64 :=
  .let_ "u" (oddVal wTdLo 0x3ff0000000000000#64) (.fma64 (v# 0) (.f64 wTdStep) (v# 0))

end Mathri.Sinh
