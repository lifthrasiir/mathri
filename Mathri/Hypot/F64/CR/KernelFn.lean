/-
The kernel of the correctly rounded binary64 `hypot` as a program (`hkIR`), with FMA or without
(`nf`), and its run (`hkCall_eval`): the steps of `Mathri.Hypot.F64.CR.Root`, Dekker's square
(`dkIR`) inline where there is no FMA, and the midpoint test `hypot_hard`
(`Mathri.Hypot.F64.CR.HardFn`) as a cold function.
-/
import Mathri.Hypot.F64.CR.HardFn

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats

/-- Dekker's square of `a`, given `p = a·a`, in a context `[p, a, …]`: `dkE a`. -/
def dkIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- ah: [ah, p, a]
  .let_ (.ofBits64 (.shl (.shr (.iadd (.bits64 (.var (.succ .zero))) (.word 0x4000000#64)) 27) 27))
  -- al: [al, ah, p, a]
  (.let_ (.sub64 (.var (.succ (.succ .zero))) (.var .zero))
    (.add64 (.add64 (.sub64 (.mul64 (.var (.succ .zero)) (.var (.succ .zero))) (.var (.succ (.succ .zero))))
        (.mul64 (.add64 (.var (.succ .zero)) (.var (.succ .zero))) (.var .zero)))
      (.mul64 (.var .zero) (.var .zero))))

/-- `dkIR` at `a`, `p`, inline. -/
def dkCall {Γ : List Ty} (a p : Exp Γ .f64) : Exp Γ .f64 :=
  .unpack (ts := [.f64, .f64]) (.tcons a (.tcons p .tnil)) dkIR

/-- `a² - a·a`, given `p = a·a` (`sqErr`). -/
def sqErrIR {Γ : List Ty} : Bool → Exp Γ .f64 → Exp Γ .f64 → Exp Γ .f64
  | false, a, p => .fma64 a a (.neg64 p)
  | true, a, p => dkCall a p

/-- `RN(a² - r)` (`rhoF`). -/
def rhoIR {Γ : List Ty} : Bool → Exp Γ .f64 → Exp Γ .f64 → Exp Γ .f64
  | false, a, r => .fma64 a a (.neg64 r)
  | true, a, r => .add64 (.sub64 (.mul64 a a) r) (dkCall a (.mul64 a a))

/-- The kernel, in a context `[Y, X, …]`. -/
def hkIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [Y, X]; P: [P, Y, X]
  .let_ (.mul64 (.var (.succ .zero)) (.var (.succ .zero)))
  -- Q: [Q, P, Y, X]
  (.let_ (.mul64 (.var (.succ .zero)) (.var (.succ .zero)))
  -- r: [r, Q, P, Y, X]
  (.let_ (.add64 (.var (.succ .zero)) (.var .zero))
  -- e: [e, r, Q, P, Y, X]
  (.let_ (.add64 (.sub64 (.var (.succ .zero)) (.sub64 (.var .zero) (.var (.succ (.succ .zero)))))
      (.add64 (sqErrIR nf (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ (.succ .zero))))
        (sqErrIR nf (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))))
  -- th: [th, e, r, Q, P, Y, X]
  (.let_ (.sqrt64 (.var (.succ .zero)))
  -- tl: [tl, th, e, r, Q, P, Y, X]
  (.let_ (.div64 (.sub64 (.var (.succ .zero))
        (rhoIR nf (.var .zero) (.var (.succ (.succ .zero)))))
      (.add64 (.var .zero) (.var .zero)))
  -- eps: [eps, tl, th, e, r, Q, P, Y, X]
  (.let_ (.mul64 (.var (.succ .zero)) (.f64 wEps))
  -- lo: [lo, eps, tl, th, e, r, Q, P, Y, X]
  (.let_ (.add64 (.var (.succ (.succ .zero))) (.sub64 (.var (.succ .zero)) (.var .zero)))
  -- hi: [hi, lo, eps, tl, th, e, r, Q, P, Y, X]
  (.let_ (.add64 (.var (.succ (.succ (.succ .zero))))
      (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero))))
    (.ite (.lt64 (.var (.succ .zero)) (.var .zero))
      (.call (ps := [.f64, .f64, .f64, .f64]) "hypot_hard" .cold hardIR
        (.tcons (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
          (.tcons (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
            (.tcons (.var (.succ .zero)) (.tcons (.var .zero) .tnil)))))
      (.var (.succ .zero)))))))))))

/-- The kernel at `X`, `Y`, inline: its FMAs belong to the program that uses it. -/
def hkCall (nf : Bool) {Γ : List Ty} (X Y : Exp Γ .f64) : Exp Γ .f64 :=
  .unpack (ts := [.f64, .f64]) (.tcons X (.tcons Y .tnil)) (hkIR nf)

theorem dkCall_eval {Γ : List Ty} (a p : Exp Γ .f64) (ρ : Env Γ)
    (hp : p.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ * a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) :
    (dkCall a p).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      dkE (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [dkCall, dkIR, Exp.evalP, Env.pushT, hp]
  rfl

set_option maxRecDepth 100000 in
theorem hkIR_eval_fma {Γ : List Ty} (X Y : Binary64) (ρ : Env Γ) :
    (hkIR false).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons Y (.cons X ρ)) =
      hkF false X Y := by
  simp only [hkIR, hkF, rLo, rHi, rTh, rTl, rEps, sqR, sqE, sqEW, sqErrIR, sqErr, rhoIR, rhoF,
    Exp.evalP, Env.get, Env.pushT]
  split <;> split
  · exact hardIR_eval _ _ _ _
  · next h1 h2 => exact absurd h1 h2
  · next h1 h2 => exact absurd h2 h1
  · rfl

set_option maxRecDepth 100000 in
theorem hkIR_eval_nofma {Γ : List Ty} (X Y : Binary64) (ρ : Env Γ) :
    (hkIR true).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons Y (.cons X ρ)) =
      hkF true X Y := by
  simp only [hkIR, hkF, rLo, rHi, rTh, rTl, rEps, sqR, sqE, sqEW, sqErrIR, sqErr, rhoIR, rhoF,
    dkCall_eval, Exp.evalP, Env.get, Env.pushT]
  split <;> split
  · exact hardIR_eval _ _ _ _
  · next h1 h2 => exact absurd h1 h2
  · next h1 h2 => exact absurd h2 h1
  · rfl

theorem hkIR_eval (nf : Bool) {Γ : List Ty} (X Y : Binary64) (ρ : Env Γ) :
    (hkIR nf).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons Y (.cons X ρ)) = hkF nf X Y := by
  cases nf
  · exact hkIR_eval_fma X Y ρ
  · exact hkIR_eval_nofma X Y ρ

theorem hkCall_eval (nf : Bool) {Γ : List Ty} (X Y : Exp Γ .f64) (ρ : Env Γ) :
    (hkCall nf X Y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      hkF nf (X.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (Y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [hkCall, Exp.evalP, Env.pushT]
  exact hkIR_eval nf _ _ _

end Mathri.Hypot.F64
