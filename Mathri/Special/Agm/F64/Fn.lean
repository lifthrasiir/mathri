/-
The binary64 `agm` as a MathriIR program: the arguments scaled by `S = 2^580` where both are below
`2^-500`, else by `2^-20`, with a first step on them that cannot leave the format,

    a = S/2·x + S/2·y        b = (√x·S)·√y

then twelve steps of `Mathri.Special.Agm.itV` with `√a·√b` and a last arithmetic mean, clamped to
`S·max(x, y)` and scaled back.
-/
module

public import Mathri.Special.Agm.Loop
public import Mathri.Special.Agm.Shell

@[expose] public section

namespace Mathri.Special.Agm

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The kernel with the scale `S`, `H = S/2` and `D = 1/S`. -/
def ker64W (S H D x y : Binary64) : Binary64 :=
  minV (itV true 12 (x * H + y * H) (ExecFloat.Binary.sqrt x * S * ExecFloat.Binary.sqrt y))
    (maxV x y * S) * D

/-- Whether both arguments are below `2^-500`. -/
def small64 (x y : Binary64) : Bool :=
  if x < d64 0x20b0000000000000 then decide (y < d64 0x20b0000000000000) else false

/-- The kernel: positive finite arguments. -/
def ker64 (x y : Binary64) : Binary64 :=
  if small64 x y = true then
    ker64W (d64 0x6430000000000000) (d64 0x6420000000000000) (d64 0x1bb0000000000000) x y
  else ker64W (d64 0x3eb0000000000000) (d64 0x3ea0000000000000) (d64 0x4130000000000000) x y

/-- `agm`. -/
def agmF : Binary64 → Binary64 → Binary64 := shellV ker64

/-- The kernel on `[D, H, S, y, x, …]`. -/
def kerWIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .mul64
    -- [a, D, H, S, y, x, …], [b, a, …], [r, D, …], [m, r, D, H, S, …]
    (.let_ "a" (.let_ "" (.add64 (.mul64 (v# 4) (v# 1)) (.mul64 (v# 3) (v# 1)))
        (.let_ "" (.mul64 (.mul64 (.sqrt64 (v# 5)) (v# 3)) (.sqrt64 (v# 4))) (itIR true 12)))
      (.let_ "" (.mul64 (.ite (.lt64 (v# 5) (v# 4)) (v# 4) (v# 5)) (v# 3))
        (.ite (.lt64 (v# 1) (v# 0)) (v# 1) (v# 0))))
    (v# 0)

theorem kerWIR_eval (pool : Nat → Binary32) {Γ : List Ty} (D H S y x : Binary64) (ρ : Env Γ) :
    kerWIR.evalP pool (.cons D (.cons H (.cons S (.cons y (.cons x ρ))))) = ker64W S H D x y := by
  unfold kerWIR ker64W minV maxV
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, itIR_eval]

/-- The kernel on `[y, x, …]`. -/
def ker64IR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [s, y, x], [S, s, y, x], [H, S, s, y, x], and `kerWIR` on copies in its order
  .let_ "s" (.ite (.lt64 (v# 1) (.f64 0x20b0000000000000)) (.lt64 (v# 0) (.f64 0x20b0000000000000))
    (.bconst false))
  (.let_ "" (v# 2) (.let_ "" (v# 2)
    (.let_ "" (.ite (v# 2) (.f64 0x6430000000000000) (.f64 0x3eb0000000000000))
    (.let_ "" (.ite (v# 3) (.f64 0x6420000000000000) (.f64 0x3ea0000000000000))
    (.let_ "" (.ite (v# 4) (.f64 0x1bb0000000000000) (.f64 0x4130000000000000)) kerWIR)))))

theorem ker64IR_eval (pool : Nat → Binary32) {Γ : List Ty} (x y : Binary64) (ρ : Env Γ) :
    ker64IR.evalP pool (.cons y (.cons x ρ)) = ker64 x y := by
  unfold ker64IR ker64
  simp only [Exp.evalP, Env.get, kerWIR_eval]
  rw [show (if decide (x < d64 0x20b0000000000000) = true then decide (y < d64 0x20b0000000000000)
    else false) = small64 x y by unfold small64; simp only [decide_eq_true_eq]]
  cases small64 x y <;> rfl

/-- The program. -/
def agmFn (name : String) : Fn2D := ⟨name, shellIR ker64IR⟩

theorem agmFn_run (name : String) (x y : Binary64) : (agmFn name).run x y = agmF x y :=
  shellIR_eval _ _ x y _ ker64 (ker64IR_eval _ _ _ _)

end Mathri.Special.Agm
