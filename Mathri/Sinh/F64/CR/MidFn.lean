/-
The second stages of the correctly rounded binary64 `sinh`, `cosh` and `tanh`, as MathriIR programs and
their Lean models. With `a = |x|`, on the range of the first stage:

    (P, p), (M, m) = the double-double kernel of e^a/2 and of e^-a/2 (`Mathri.Exp.midExp`)
    D = P - M;  d = (-M - (D - P)) + (p - m)         D + d ≈ sinh a (Fast2Sum: M < P)
    C = P + M;  c = (M - (C - P)) + (p + m)          C + c ≈ cosh a
    sinh:  S = D, T = d, g = C·2^-69
    cosh:  S = C, T = c, g = C·2^-69
    tanh:  S = D/C, T = (fma(-S, C, D) + fma(-S, c, d))/(C + c), g = 2^-69
    S + (T - g) with the sign of x (sinh, tanh), if S + (T + g) is the same;  else slow(x)

`slow` is a whole correctly rounded program with an integer path. The first stage calls these where
its test fails.
-/
module

public import Mathri.Exp.F64.CR.MidFn
public import Mathri.F64.Word
public import Mathri.Sinh.F64.CR.HypQuickFn
public import Mathri.Sinh.F64.CR.TanhQuickFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 bits64 a64Sgn absW wSgn64)

/-! ## The Lean model -/

/-- `D`, `d`, `C` and `c`, from the two pairs. -/
def midD (p m : Binary64 × Binary64) : Binary64 := p.1 + -m.1
def midDl (p m : Binary64 × Binary64) : Binary64 := (-m.1 - (midD p m - p.1)) + (p.2 - m.2)
def midC (p m : Binary64 × Binary64) : Binary64 := p.1 + m.1
def midCl (p m : Binary64 × Binary64) : Binary64 := (m.1 - (midC p m - p.1)) + (p.2 + m.2)

/-- The quotient and its correction. -/
def midQ (p m : Binary64 × Binary64) : Binary64 := midD p m / midC p m
def midQl (p m : Binary64 × Binary64) : Binary64 :=
  (ExecFloat.Binary.fma (-midQ p m) (midC p m) (midD p m) +
    ExecFloat.Binary.fma (-midQ p m) (midCl p m) (midDl p m)) / (midC p m + midCl p m)

/-- The kernel at `|x|` and at `-|x|`. -/
def midPos (E : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 := midExp E wMidH (tqAbs x)
def midNeg (E : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 := midExp E wMidH (-tqAbs x)

def midSinhF (E : List (BitVec 64)) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  quickShellF wQuickLoS wQuickHiH (fun x =>
    let p := midPos E x
    let m := midNeg E x
    if midTest (midD p m) (midDl p m) (midC p m * d64 wMidG) then
      a64Sgn (midD p m + (midDl p m - midC p m * d64 wMidG)) x else slow x) slow

def midCoshF (E : List (BitVec 64)) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  quickShellF wQuickLoC wQuickHiH (fun x =>
    let p := midPos E x
    let m := midNeg E x
    if midTest (midC p m) (midCl p m) (midC p m * d64 wMidG) then
      midC p m + (midCl p m - midC p m * d64 wMidG) else slow x) slow

def midTanhF (E : List (BitVec 64)) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  quickShellF wQuickLoT wQuickHiT (fun x =>
    let p := midPos E x
    let m := midNeg E x
    if midTest (midQ p m) (midQl p m) (d64 wMidG) then
      a64Sgn (midQ p m + (midQl p m - d64 wMidG)) x else slow x) slow

/-! ## The programs -/

/-- The kernel at `|x|` and `-|x|` on `[x]`, then `k` on `[m, M, p, P, a, x]`. -/
def midPairIR (E : List (BitVec 64)) (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64] .f64) :
    Exp [.f64] .f64 :=
  .note (.rem "Second stage, a = |x|: double-double kernels (P, p) ~ e^a/2 and (M, m) ~ e^-a/2") <|
  .let_ "a" (tqAbsIR (v# 0))
  (.unpack (names := ["P", "p"]) (midExpIR E wMidH)
  (.unpack (names := ["M", "m"]) (.let_ "na" (.neg64 (v# 2)) (midExpIR E wMidH)) k))

/-- `C` and `c` on `[m, M, p, P, …]`, then `k` on `[c, C, m, M, p, P, …]`. -/
def midCIR {Γ : List Ty} (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "C + c ~ cosh a = P + M (Fast2Sum: M < P)") <|
  .let_ "C" (.add64 (v# 3) (v# 1))
  (.let_ "c" (.add64 (.sub64 (v# 2) (.sub64 (v# 0) (v# 4))) (.add64 (v# 3) (v# 1))) k)

/-- `D` and `d` on `[c, C, m, M, p, P, …]`, then `k` on `[d, D, c, C, m, M, p, P, …]`. -/
def midDIR {Γ : List Ty}
    (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "D + d ~ sinh a = P - M") <|
  .let_ "D" (.add64 (v# 5) (.neg64 (v# 3)))
  (.let_ "d" (.add64 (.sub64 (.neg64 (v# 4)) (.sub64 (v# 0) (v# 6))) (.sub64 (v# 5) (v# 3))) k)

/-- The test on `[g, T, S, …]`: `S + (T - g)`, handed to `out`, or `slow`. -/
def midEndIR {Γ : List Ty} (out : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "rounding test on S + T with error bound g; if the two ends differ, the slow path") <|
  .let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
    (.ite (.eq (.bits64 (v# 0)) (.bits64 (.add64 (v# 3) (.add64 (v# 2) (v# 1))))) out slow)

def midSinhFn (E : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLoS wQuickHiH
    (midPairIR E (midCIR (midDIR
      -- [d, D, c, C, m, M, p, P, a, x]; S: [S, d, D, …]; T: [T, S, d, …]; g
      (.note (.rem "sinh: S = D, T = d, error bound g = C 2^-69; the result takes the sign of x") <|
      .let_ "S" (v# 1) (.let_ "T" (v# 1) (.let_ "g" (.mul64 (v# 5) (.f64 wMidG))
        (midEndIR (tqSgnIR (v# 0) (.and (.bits64 (v# 13)) (.word wSgn64)))
          (slow.cold slowName (v# 13)))))))))
    (slow.cold slowName (v# 0))⟩

def midCoshFn (E : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLoC wQuickHiH
    (midPairIR E (midCIR
      -- [c, C, m, M, p, P, a, x]; S: [S, c, C, …]; T: [T, S, c, C, …]; g
      (.note (.rem "cosh: S = C, T = c, error bound g = C 2^-69") <|
      .let_ "S" (v# 1) (.let_ "T" (v# 1) (.let_ "g" (.mul64 (v# 3) (.f64 wMidG))
        (midEndIR (v# 0) (slow.cold slowName (v# 11))))))))
    (slow.cold slowName (v# 0))⟩

def midTanhFn (E : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLoT wQuickHiT
    (midPairIR E (midCIR (midDIR
      -- [d, D, c, C, m, M, p, P, a, x]; S: [q, d, D, c, C, …]
      (.note (.rem "tanh = sinh / cosh: q = D/C, then ql corrects q using both residuals") <|
      .let_ "q" (.div64 (v# 1) (v# 3))
      -- T: [T, q, d, D, c, C, …]; g
      (.let_ "ql" (.div64 (.add64 (.fma64 (.neg64 (v# 0)) (v# 4) (v# 2)) (.fma64 (.neg64 (v# 0)) (v# 3) (v# 1)))
          (.add64 (v# 4) (v# 3)))
      (.let_ "g" (.f64 wMidG)
        (midEndIR (tqSgnIR (v# 0) (.and (.bits64 (v# 13)) (.word wSgn64)))
          (slow.cold slowName (v# 13)))))))))
    (slow.cold slowName (v# 0))⟩

section run

variable (E : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (x : Binary64)

theorem midSinhFn_run : (midSinhFn E slow slowName name).run x = midSinhF E slow.run x := by
  unfold midSinhFn quickShellIR midSinhF quickShellF midPairIR midCIR midDIR midEndIR Fn1D.cold
    Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, midExpIR_eval, decide_eq_true_eq]
  rfl

theorem midCoshFn_run : (midCoshFn E slow slowName name).run x = midCoshF E slow.run x := by
  unfold midCoshFn quickShellIR midCoshF quickShellF midPairIR midCIR midEndIR Fn1D.cold
    Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, midExpIR_eval, decide_eq_true_eq]
  rfl

theorem midTanhFn_run : (midTanhFn E slow slowName name).run x = midTanhF E slow.run x := by
  unfold midTanhFn quickShellIR midTanhF quickShellF midPairIR midCIR midDIR midEndIR Fn1D.cold
    Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, midExpIR_eval, decide_eq_true_eq]
  rfl

end run

end Mathri.Sinh
