/-
The binary64 `atan2pi_p0` as a Lean model and a MathriIR program: the shell `atan2pG`
(`Mathri.Atanpi.atan2pIR`) around the general case with the tiny branch `a2pTiny` and the tail
`a2pTail`. The tail runs the fast path of the binary64 `atan2_cr` (`Mathri.Atan2.a2Fast`: the
double-double quotient `A/B`, the core `K2` of `atan_cr`, and `K`, `π/2 ∓ K` or `π - K` by one exact
Fast2Sum), multiplies the double-double by `1/π` (`ap64MulS`) and rounds `p + s` once.
-/
module

public import Mathri.Atanpi.F64.Atan2Shell
public import Mathri.Atanpi.F64.Atan2Tiny
public import Mathri.Atan2.F64.CR.Fast
public import Mathri.Atan.F64.CR.Fn
import Mathri.Atan.F64.CR.FnEval
import Mathri.Atan.F64.CR.FnK2
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (A64CRWords a64DivS a64K2 a64Comb2Sub a64Comb2Add a64Sum wPI2h wPI2l wPIh wPIl
  a64DivSIR a64K2IR a64Comb2SubIR a64Comb2AddIR a64PairIR a64SumIR)
open Mathri.Atan2 (a2Fast a2Quad a2GenK Tail64Ctx Tiny64Ctx Tail64OK Tiny64OK)

/-- The tail: `RN(p + s)` for `(p, s)` the fast path's double-double times `1/π`. -/
def a2pTail (fm : Bool) (W : A64CRWords) (A B : Binary64) (xpos inv : Bool) : Binary64 :=
  a64Sum (ap64MulS fm (a2Fast fm W A B xpos inv))

/-- The fast path's double-double (`Mathri.Atan2.a2Fast`), on `[A, B, xpos, inv, …]`. -/
def a2pFastIR (fm : Bool) (W : A64CRWords) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .bool :: .bool :: Γ) (.tup [.f64, .f64]) :=
  .unpack (names := ["qh", "ql"]) (a64DivSIR fm (v# 0) (.f64 wZero64) (v# 1))
  (.unpack (names := ["H", "L"]) (a64K2IR W (v# 1) (v# 0))
  (.note (.rem "atan(A/B) = H + L; keep it, pi/2 -+ it or pi - it, by xpos and inv.") <|
  .ite (v# 6)
    (.ite (v# 7) (a64Comb2SubIR wPI2h wPI2l (a64PairIR (v# 1) (v# 0))) (a64PairIR (v# 1) (v# 0)))
    (.ite (v# 7) (a64Comb2AddIR wPI2h wPI2l (a64PairIR (v# 1) (v# 0)))
      (a64Comb2SubIR wPIh wPIl (a64PairIR (v# 1) (v# 0))))))

/-- The tail, in the context `[A, B, xpos, inv, |y|, x, …]`. -/
def a2pTailIR (fm : Bool) (W : A64CRWords) {Γ : List Ty} : Exp (Tail64Ctx Γ) .f64 :=
  .note (.rem "The double-double times 1/pi, rounded once.") <|
  a64SumIR (ap64MulSIR fm (a2pFastIR fm W))

section
variable (pool : Nat → Binary32)

private theorem a2pFastIR_eval (fm : Bool) (W : A64CRWords) {Γ : List Ty} (A B : Binary64)
    (xp iv : Bool) (ρ : Env Γ) :
    (a2pFastIR fm W).evalP pool (.cons A (.cons B (.cons xp (.cons iv ρ)))) =
      ((a2Fast fm W A B xp iv).1, (a2Fast fm W A B xp iv).2, ()) := by
  unfold a2pFastIR a2Fast a2Quad
  rw [Mathri.Atan.a64unpack_eval, Mathri.Atan.a64DivSIR_eval, Mathri.Atan.a64unpack_eval,
    Mathri.Atan.a64K2IR_eval]
  cases xp <;> cases iv
  · exact Mathri.Atan.a64Comb2SubIR_eval _ _ _ _ _ rfl
  · exact Mathri.Atan.a64Comb2AddIR_eval _ _ _ _ _ rfl
  · rfl
  · exact Mathri.Atan.a64Comb2SubIR_eval _ _ _ _ _ rfl

theorem a2pTailIR_ok (fm : Bool) (W : A64CRWords) : Tail64OK pool (a2pTailIR fm W) (a2pTail fm W) := by
  intro Γ' A B xp iv yv xv ρ
  exact Mathri.Atan.a64SumIR_eval pool _ _ (ap64MulSIR_eval pool fm _ _ (a2pFastIR_eval pool fm W A B xp iv _))

end

/-- `mathri_atan2pi_p0`. -/
def atan2piP0Fn (fm : Bool) (W : A64CRWords) (name : String) : Fn2D :=
  atan2pFn (a2pTinyIR fm) (a2pTailIR fm W) name

theorem atan2piP0Fn_run (fm : Bool) (W : A64CRWords) (name : String) (y x : Binary64) :
    (atan2piP0Fn fm W name).run y x = atan2pG (a2GenK a2pK (a2pTiny fm) (a2pTail fm W)) y x :=
  atan2pFn_run (a2pTinyIR_ok fm) (a2pTailIR_ok _ fm W) name y x

end Mathri.Atanpi
