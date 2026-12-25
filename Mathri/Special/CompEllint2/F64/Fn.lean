/-
The binary64 `comp_ellint_2` as a MathriIR program, for `|x| < 1`:

    E(x) = K(x)·(1 - (x²/2 + 2v))        v = Σ 2^j·(aⱼ - bⱼ)²/8

over the pairs of the arithmetic-geometric iteration from `(1, √((1 - x)(1 + x)))` (`itW`, innermost
term last), on the `K` of `Mathri.Special.CompEllint1`. No FMA.
-/
module

public import Mathri.Special.CompEllint1.F64.Fn

@[expose] public section

namespace Mathri.Special.CompEllint2

open Mathri.IR Mathri.F64 Mathri.Special.Agm Mathri.Special.CompEllint1 FloatLib.Floats

/-- `(a - b)²/8`. -/
def dqV (a b : Binary64) : Binary64 := (a - b) * (a - b) * d64 0x3fc0000000000000

/-- `Σ 2^j·(aⱼ - bⱼ)²/8` over `(a, b)` and the `n` pairs after it. -/
def itW : ℕ → Binary64 → Binary64 → Binary64
  | 0, a, b => dqV a b
  | n + 1, a, b => dqV a b + (itW n (amV a b) (gmV false a b) + itW n (amV a b) (gmV false a b))

/-- `x²/2 + 2v`. -/
def defV (x : Binary64) : Binary64 :=
  x * x * d64 0x3fe0000000000000 +
    (itW 6 (d64 0x3ff0000000000000) (compV x) + itW 6 (d64 0x3ff0000000000000) (compV x))

/-- `E(x)` for `|x| < 1`. -/
def eV (x : Binary64) : Binary64 := kV x * (d64 0x3ff0000000000000 - defV x)

/-- `comp_ellint_2`. -/
def eF (x : Binary64) : Binary64 :=
  if d64 (absW x).toNat < d64 0x3ff0000000000000 then eV x
  else if d64 (absW x).toNat < d64 0x3ff0000000000001 then d64 0x3ff0000000000000
  else d64 0x7ff8000000000000

/-- `dqV` on `[b, a, …]`. -/
def dqIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "" (.sub64 (v# 1) (v# 0)) (.mul64 (.mul64 (v# 0) (v# 0)) (.f64 0x3fc0000000000000))

/-- `itW` on `[b, a, …]`. -/
def itWIR : ℕ → {Γ : List Ty} → Exp (.f64 :: .f64 :: Γ) .f64
  | 0, _ => dqIR
  | n + 1, _ => .add64 dqIR
      (.let_ "" (.let_ "" (amIR (v# 1) (v# 0)) (.let_ "" (gmIR false (v# 2) (v# 1)) (itWIR n)))
        (.add64 (v# 0) (v# 0)))

private theorem dqIR_eval (pool : Nat → Binary32) {Γ : List Ty} (a b : Binary64) (ρ : Env Γ) :
    dqIR.evalP pool (.cons b (.cons a ρ)) = dqV a b := rfl

theorem itWIR_eval (pool : Nat → Binary32) (n : ℕ) :
    ∀ {Γ : List Ty} (a b : Binary64) (ρ : Env Γ),
      (itWIR n).evalP pool (.cons b (.cons a ρ)) = itW n a b := by
  induction n with
  | zero => intro Γ a b ρ; exact dqIR_eval pool a b ρ
  | succ n ih =>
    intro Γ a b ρ
    simp only [itWIR, Exp.evalP, Env.get, dqIR_eval, ih, itW]
    rfl

/-- `eV` on `[x, …]`. -/
def eIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .mul64 kIR (.sub64 (.f64 0x3ff0000000000000)
    (.add64 (.mul64 (.mul64 (v# 0) (v# 0)) (.f64 0x3fe0000000000000))
      (.let_ "" (.let_ "" (.f64 0x3ff0000000000000) (.let_ "" (compIR (v# 1)) (itWIR 6)))
        (.add64 (v# 0) (v# 0)))))

theorem eIR_eval (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    eIR.evalP pool (.cons x ρ) = eV x := by
  unfold eIR eV defV compIR compV
  simp only [Exp.evalP, Env.get, itWIR_eval, kIR_eval]

/-- `comp_ellint_2`. -/
def eFnIR : Exp [.f64] .f64 :=
  .ite (.lt64 (abs64 (v# 0)) (.f64 0x3ff0000000000000)) eIR
    (.ite (.lt64 (abs64 (v# 0)) (.f64 0x3ff0000000000001)) (.f64 0x3ff0000000000000)
      (nan64 (v# 0)))

/-- The program. -/
def eFn (name : String) : Fn1D := ⟨name, eFnIR⟩

theorem eFn_run (name : String) (x : Binary64) : (eFn name).run x = eF x := by
  unfold Fn1D.run eFn Exp.eval eFnIR abs64 eF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, eIR_eval]
  rfl

end Mathri.Special.CompEllint2
