/-
The arms of the binary64 `ctgamma` as MathriIR (`…B`), on the parameters `x` and `y`, each with its
meaning.
-/
module

public import Mathri.Complex.Tgamma.F64.Term

@[expose] public section

namespace Mathri.Complex.Tgamma.F64

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64)
open Mathri.Complex.Log (absE absF)

def smallB (lg ex : Fn2DI) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "right of 1/2, |z| < 12: Gamma(z) = Gamma(z + 12)/(z(z + 1)...(z + 11))") <|
  .let_ "x12" (.add64 (v# 1) (.f64 w12)) <|
  .unpack (names := ["tr", "ti"])
    (expoE lg (.sub64 (v# 2) (.f64 wHalf)) (v# 2) (v# 1) (v# 0) (.f64 0)) <|
  .unpack (names := ["er", "ei"]) (callC ex (v# 1) (v# 0)) <|
  .note (.rem "(z + 12)^12 is taken out of the exponent") <|
  .unpack (names := ["qr", "qi"]) (pow12E (v# 4) (v# 5)) <|
  .unpack (names := ["nr", "ni"]) (cmE (v# 1) (v# 0) (v# 3) (v# 2)) <|
  .unpack (names := ["dr", "di"]) (prodE (v# 10) (v# 9)) <|
  divE (v# 3) (v# 2) (v# 1) (v# 0) (.f64 cW)

theorem smallB_eval (lg ex : Fn2DI) (x y : Binary64) :
    (smallB lg ex).eval (.cons y (.cons x .nil)) = tp (smallF lg.run ex.run x y) := by
  refine (let_ev (v := x + d64 w12) rfl).trans ?_
  refine (unpack_ev (expoE_eval lg _ _ _ _ _ _)).trans ?_
  refine (unpack_ev (callC_eval ex _ _ _)).trans ?_
  refine (unpack_ev (pow12E_eval _ _ _)).trans ?_
  refine (unpack_ev (cmE_eval _ _ _ _ _)).trans ?_
  refine (unpack_ev (prodE_eval _ _ _)).trans ?_
  refine (divE_eval _ _ _ _ _ _).trans ?_
  rfl

def largeB (lg ex : Fn2DI) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "right of 1/2, |z| >= 12: exp of Stirling's formula") <|
  .unpack (names := ["tr", "ti"]) (expoE lg (.sub64 (v# 1) (.f64 wHalf)) (v# 1) (v# 0) (v# 1) (.f64 hlW))
    (callC ex (v# 1) (v# 0))

theorem largeB_eval (lg ex : Fn2DI) (x y : Binary64) :
    (largeB lg ex).eval (.cons y (.cons x .nil)) = tp (largeF lg.run ex.run x y) :=
  (unpack_ev (expoE_eval lg _ _ _ _ _ _)).trans (callC_eval ex _ _ _)

/-- `rhighF`, on the parameters `x`, `y`. -/
def rhighB (lg ex : Fn2DI) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "left of 1/2, |y| >= 12: Gamma(z) = pi/(sin(pi z) Gamma(1 - z))") <|
  .let_ "A" (.sub64 (.f64 wHalf) (v# 1)) <|
  .let_ "u" (.sub64 (.f64 wOne) (v# 2)) <|
  .unpack (names := ["tr", "ti"]) (expoE lg (v# 1) (v# 0) (.neg64 (v# 2)) (v# 0) (.f64 hlW)) <|
  .note (.rem "sin(pi z) is (i/2)exp(-i pi z) or its mirror, all of it in the exponent") <|
  .let_ "p" (.mul64 (.f64 piW) (v# 3)) <|
  callC ex (.sub64 (.sub64 (.f64 l2W) (.mul64 (.f64 piW)
      (absE (.succ (.succ (.succ (.succ (.succ .zero)))))))) (v# 2))
    (.sub64 (.ite (.lt64 (.f64 0) (v# 5)) (.neg64 (v# 0)) (v# 0)) (v# 1))

theorem rhighB_eval (lg ex : Fn2DI) (x y : Binary64) :
    (rhighB lg ex).eval (.cons y (.cons x .nil)) = tp (rhighF lg.run ex.run x y) := by
  refine (let_ev (v := d64 wHalf - x) rfl).trans ?_
  refine (let_ev (v := d64 wOne - x) rfl).trans ?_
  refine (unpack_ev (expoE_eval lg _ _ _ _ _ _)).trans ?_
  refine (let_ev (v := d64 piW * (d64 wHalf - x)) rfl).trans ?_
  exact callC_eval ex _ _ _

/-- `rsmallF`, on the parameters `x`, `y`, `a`, `b`, `M`. -/
def rsmallB (lg ex : Fn2DI) : Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Gamma(z) = pi/(sin(pi z) Gamma(w)), w = 1 - z = u + iv, Gamma(w) as right of 1/2") <|
  .let_ "u" (.sub64 (.f64 wOne) (v# 4)) <|
  .let_ "v" (.neg64 (v# 4)) <|
  .let_ "u12" (.add64 (v# 1) (.f64 w12)) <|
  .unpack (names := ["tr", "ti"]) (expoE lg (.sub64 (.f64 wHalf) (v# 7)) (v# 2) (v# 1) (v# 0) (.f64 0)) <|
  .unpack (names := ["er", "ei"]) (callC ex (.neg64 (v# 1)) (.neg64 (v# 0))) <|
  .unpack (names := ["gr", "gi"]) (prodE (v# 6) (v# 5)) <|
  .unpack (names := ["nr", "ni"]) (cmE (v# 1) (v# 0) (v# 3) (v# 2)) <|
  .unpack (names := ["qr", "qi"]) (pow12E (v# 8) (v# 9)) <|
  .note (.rem "the sine, (a + ib)/M, multiplies the denominator") <|
  .unpack (names := ["dr", "di"]) (cmE (v# 1) (v# 0) (.div64 (v# 15) (v# 13)) (.div64 (v# 14) (v# 13))) <|
  .unpack (names := ["wr", "wi"]) (divE (v# 5) (v# 4) (v# 1) (v# 0) (.f64 kW)) <|
  .note (.rem "undo the scaling of the sine by M and 2^-500") <|
  pairE (.mul64 (.div64 (v# 1) (v# 17)) (.f64 wBig)) (.mul64 (.div64 (v# 0) (v# 17)) (.f64 wBig))

theorem rsmallB_eval (lg ex : Fn2DI) (x y a b M : Binary64) :
    (rsmallB lg ex).eval (.cons M (.cons b (.cons a (.cons y (.cons x .nil))))) =
      tp (rsmallF lg.run ex.run x y a b M) := by
  refine (let_ev (v := d64 wOne - x) rfl).trans ?_
  refine (let_ev (v := -y) rfl).trans ?_
  refine (let_ev (v := (d64 wOne - x) + d64 w12) rfl).trans ?_
  refine (unpack_ev (expoE_eval lg _ _ _ _ _ _)).trans ?_
  refine (unpack_ev (callC_eval ex _ _ _)).trans ?_
  refine (unpack_ev (prodE_eval _ _ _)).trans ?_
  refine (unpack_ev (cmE_eval _ _ _ _ _)).trans ?_
  refine (unpack_ev (pow12E_eval _ _ _)).trans ?_
  refine (unpack_ev (cmE_eval _ _ _ _ _)).trans ?_
  refine (unpack_ev (divE_eval _ _ _ _ _ _)).trans ?_
  rfl

/-- `rpoleF`, on the parameters `x`, `y`, `a`, `b`, `M`. -/
def rpoleB (lg ex : Fn2DI) (ln : Fn1D) : Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "x <= -11: log of the sine goes into the exponent") <|
  .let_ "u" (.sub64 (.f64 wOne) (v# 4)) <|
  .unpack (names := ["tr", "ti"])
    (expoE lg (.sub64 (.f64 wHalf) (v# 5)) (v# 0) (.neg64 (v# 4)) (v# 0) (.f64 hlW)) <|
  .unpack (names := ["lr", "li"]) (callC lg (.div64 (v# 5) (v# 3)) (.div64 (v# 4) (v# 3))) <|
  callC ex (.sub64 (.sub64 (.sub64 (.f64 lsW) (call1 ln (v# 5))) (v# 1)) (v# 3))
    (.sub64 (.neg64 (v# 0)) (v# 2))

theorem rpoleB_eval (lg ex : Fn2DI) (ln : Fn1D) (x y a b M : Binary64) :
    (rpoleB lg ex ln).eval (.cons M (.cons b (.cons a (.cons y (.cons x .nil))))) =
      tp (rpoleF lg.run ex.run ln.run x y a b M) := by
  refine (let_ev (v := d64 wOne - x) rfl).trans ?_
  refine (unpack_ev (expoE_eval lg _ _ _ _ _ _)).trans ?_
  refine (unpack_ev (callC_eval lg _ _ _)).trans ?_
  exact callC_eval ex _ _ _

end Mathri.Complex.Tgamma.F64
